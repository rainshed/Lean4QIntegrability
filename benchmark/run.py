"""Run a prover on problems of the benchmark, time it, and judge what it wrote (Python 3.11+).

    run.py --prover ./my_agent.sh --network model-api --smoke \\
        --environment OUT/environment --output runs/my-run

The prover is a command.  It is started once for each trial of each problem, in
a fresh workspace that holds the statements and a file `Submission.lean` with the
problem.  It proves `submission` there, adding modules under `Submission/` if it
likes, and exits.  Its exit status is not read.

    BENCHMARK_PROBLEM       the id of the problem
    BENCHMARK_TRIAL         the number of the trial, from 1
    BENCHMARK_TIME_LIMIT    the seconds it has; it is killed when they are over

The prover may write `usage.json` in the workspace, with any of `model`,
`input_tokens`, `output_tokens`, `cache_read_tokens`, `cache_write_tokens`,
`reasoning_tokens` and `cost_usd`, and it may leave files under `logs/`.  Both
are kept with the run.

A prover works without network access.  `--network none` runs it in a sandbox
that has none.  `--network model-api` is for a harness that must reach the API
of its model: nothing else may be reached, and this script cannot check that.
"""

import argparse
import json
import os
import shlex
import shutil
import signal
import subprocess
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import build
import judge as judging
import records
import sandbox
import score
import selection

# The judge builds in the environment and in the repository, one solution at a time.
JUDGING = threading.Lock()
# What must be the same for a run to be continued in its directory.
SAME = (
    ("benchmark", "commit"), ("selection", "problems"), ("limits",), ("network",), ("prover", "command"),
)


def prover_command(command, network):
    argv = shlex.split(command)
    if not argv:
        raise SystemExit("--prover is empty")
    # Named from where this script was started; the prover starts in a workspace.
    if Path(argv[0]).exists():
        argv[0] = str(Path(argv[0]).resolve())
    if network == "none":
        if not sandbox.works():
            raise SystemExit(
                "--network none runs the prover in a sandbox without network access, and this "
                "system has none that works: macOS needs sandbox-exec, Linux needs bwrap"
            )
        argv = sandbox.wrap(argv, writable=None, network=False)
    return argv


def run_prover(argv, workspace, log, *, problem, trial, time_limit):
    """Start the prover and wait for it.  Returns its record fields, or the reason it did not start."""
    env = dict(
        os.environ,
        BENCHMARK_PROBLEM=problem["id"],
        BENCHMARK_TRIAL=str(trial),
        BENCHMARK_TIME_LIMIT=str(time_limit),
    )
    started_at, started = records.now(), time.monotonic()
    timed_out = False
    with log.open("w") as stream:
        try:
            process = subprocess.Popen(
                argv, cwd=workspace, env=env, stdout=stream, stderr=subprocess.STDOUT,
                stdin=subprocess.DEVNULL, start_new_session=True,
            )
        except OSError as fault:
            return None, f"the prover did not start: {fault}"
        try:
            process.wait(timeout=time_limit)
        except subprocess.TimeoutExpired:
            timed_out = True
        finally:
            # Whatever the prover left running goes with it.
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()
    seconds = round(time.monotonic() - started, 2)
    phase = {"started_at": started_at, "finished_at": records.now(), "exit_status": process.returncode}
    return {"seconds": seconds, "timed_out": timed_out, "prover": phase}, None


def collect(workspace, solution, logs):
    """Keep the solution, the usage report and the prover's logs of a workspace."""
    files = judging.solution_files(workspace)
    for inside, path in files.items():
        (solution / inside).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, solution / inside)
    if (workspace / "usage.json").is_file():
        shutil.copyfile(workspace / "usage.json", logs / "usage.json")
    if (workspace / "logs").is_dir() and not (workspace / "logs").is_symlink():
        shutil.copytree(workspace / "logs", logs / "prover", symlinks=True, dirs_exist_ok=True)
    return files


def run_trial(problem, trial, config, judge=None):
    """One trial of one problem: prove, collect, judge, record."""
    run, environment = config["run"], config["environment"]
    solution = records.trial_directory(run, "solutions", problem["id"], trial)
    logs = records.trial_directory(run, "logs", problem["id"], trial)
    workspace = records.trial_directory(run, "workspaces", problem["id"], trial)
    for directory in (solution, logs, workspace):
        shutil.rmtree(directory, ignore_errors=True)
    solution.mkdir(parents=True)
    logs.mkdir(parents=True)
    build.write_workspace(workspace, environment, problem)
    template = (workspace / f"{build.SOLUTION}.lean").read_text()
    measured, fault = run_prover(
        config["argv"], workspace, logs / "prover.log",
        problem=problem, trial=trial, time_limit=config["time_limit"],
    )
    if fault:
        fields = {"outcome": records.ERROR, "stage": "prover", "reason": fault}
        measured = {"seconds": None, "timed_out": False, "prover": None}
    else:
        files = collect(workspace, solution, logs)
        main = files.get(Path(f"{build.SOLUTION}.lean"))
        if main is None or main.read_text() == template:
            # Nothing to judge: the file is missing or still states the problem with `sorry`.
            stage = "timeout" if measured["timed_out"] else "no_submission"
            fields = {"outcome": records.UNSOLVED, "stage": stage, "reason": None}
        else:
            with JUDGING:
                fields, verdict = records.judged(
                    problem, solution, environment,
                    sandboxed=config["sandboxed"], timeout=config["compile_timeout"], judge=judge,
                )
            records.write_json(logs / "verdict.json", verdict)
    if not config["keep_workspaces"]:
        shutil.rmtree(workspace, ignore_errors=True)
        for emptied in (workspace.parent, workspace.parent.parent):
            try:
                emptied.rmdir()
            except OSError:
                break
    entry = records.record(problem, trial, fields, records.read_usage(logs / "usage.json"), **measured)
    records.append(run, entry)
    print(
        f"{problem['id']} trial {trial}: {entry['outcome']}"
        + (f" ({entry['stage']})" if entry["stage"] else "")
        + (f", {entry['seconds']} s" if entry["seconds"] is not None else ""),
        flush=True,
    )
    return entry


def pick(info, path):
    for key in path:
        info = info[key]
    return info


def main():
    cli = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    cli.add_argument("--prover", required=True, help="the command that proves one problem")
    cli.add_argument(
        "--environment", type=Path, required=True,
        help="the environment written by benchmark/build.py, with the mathlib cache fetched",
    )
    cli.add_argument("--output", type=Path, required=True, help="the directory of the run")
    selection.add_arguments(cli)
    records.add_declarations(cli)
    cli.add_argument(
        "--time-limit", type=int, default=records.STANDARD_TIME_LIMIT,
        help=f"seconds a prover gets for one problem (standard: {records.STANDARD_TIME_LIMIT})",
    )
    cli.add_argument("--trials", type=int, default=1, help="how often each problem is tried")
    cli.add_argument("--jobs", type=int, default=1, help="how many provers run at once")
    cli.add_argument("--compile-timeout", type=float, help="seconds the judge lets a solution compile")
    cli.add_argument(
        "--no-sandbox", action="store_true",
        help="have the judge compile solutions without a sandbox: only for a prover you trust",
    )
    cli.add_argument("--keep-workspaces", action="store_true", help="keep each prover's workspace")
    options = cli.parse_args()
    environment, run = options.environment.resolve(), options.output.resolve()
    listing = records.load_listing(environment)
    try:
        chosen = selection.criteria(options)
        problems = selection.select(listing["problems"], chosen)
    except ValueError as fault:
        cli.error(str(fault))
    if not problems:
        cli.error("no problem is chosen")
    argv = prover_command(options.prover, options.network)
    if not options.no_sandbox and not sandbox.works():
        cli.error(
            "the judge compiles solutions in a sandbox, and this system has none that works. "
            "--no-sandbox compiles without one"
        )
    info = {
        "schema_version": records.SCHEMA_VERSION,
        "benchmark": records.benchmark_info(listing),
        "selection": {**chosen, "problems": [problem["id"] for problem in problems]},
        "limits": {
            "time_limit_seconds": options.time_limit,
            "standard_time_limit": options.time_limit == records.STANDARD_TIME_LIMIT,
            "trials": options.trials,
        },
        "prover": {"command": options.prover, **records.declarations(options)},
        "network": options.network,
        # `none` is enforced by the sandbox; `model-api` is the word of whoever runs this.
        "network_enforced": options.network == "none",
        "judge_sandboxed": not options.no_sandbox,
        "seconds_measured": True,
        "machine": records.machine(),
        "started_at": records.now(),
        "finished_at": None,
    }
    earlier = run / "run.json"
    if earlier.exists():
        before = json.loads(earlier.read_text())
        differing = [".".join(path) for path in SAME if pick(before, path) != pick(info, path)]
        if differing:
            raise SystemExit(
                f"{run} holds a run that differs in {', '.join(differing)}: "
                "continue it with the same arguments or choose another directory"
            )
        info["started_at"] = before["started_at"]
    records.write_json(earlier, info)
    records.write_json(run / "problems.json", listing)
    built = subprocess.run(
        [shutil.which("lake") or str(Path.home() / ".elan/bin/lake"), "build"],
        cwd=environment, check=False, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if built.returncode:
        raise SystemExit(f"the environment does not build:\n{built.stdout[-2000:]}")
    done = {key for key, entry in records.latest(records.load(run)).items() if entry["outcome"] in score.COUNTED}
    todo = [
        (problem, trial)
        for trial in range(1, options.trials + 1)
        for problem in problems
        if (problem["id"], trial) not in done
    ]
    print(f"{len(problems)} problems, {options.trials} trials each, {len(todo)} trials to run", flush=True)
    config = {
        "run": run,
        "environment": environment,
        "argv": argv,
        "time_limit": options.time_limit,
        "sandboxed": not options.no_sandbox,
        "compile_timeout": options.compile_timeout,
        "keep_workspaces": options.keep_workspaces,
    }
    with ThreadPoolExecutor(max_workers=max(1, options.jobs)) as pool:
        for finished in [pool.submit(run_trial, problem, trial, config) for problem, trial in todo]:
            finished.result()
    info["finished_at"] = records.now()
    records.write_json(earlier, info)
    chosen_ids = {problem["id"]: problem for problem in problems}
    summary = score.summarize(records.load(run), chosen_ids)
    records.write_json(run / "summary.json", summary)
    print(score.report(summary, info))


if __name__ == "__main__":
    main()
