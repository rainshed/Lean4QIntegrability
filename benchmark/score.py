"""Summarize a run of the benchmark, judge solutions made elsewhere, or check a run again (Python 3.11+).

    score.py RUN                          print the totals of RUN and write RUN/summary.json
    score.py RUN --judge ...              judge the solutions under RUN/solutions that have no record yet
    score.py RUN --rejudge ...            judge every solution of RUN again and compare with its records

A problem counts 1 if the verifier accepted its solution and 0 otherwise.  Time
and tokens are reported beside the share of solved problems, never folded into it.
A trial that failed for a reason outside the prover, `error`, counts neither way.
"""

import argparse
import json
import statistics
import sys
from pathlib import Path

import records
import selection

COUNTED = (records.SOLVED, records.UNSOLVED)


def total_tokens(entry):
    """Input, output and both cache counts of a record, or None if it reports no input or no output.

    Reasoning tokens are a part of the output and are not added again.
    """
    tokens = entry["tokens"]
    if tokens["input"] is None or tokens["output"] is None:
        return None
    return sum(tokens[field] or 0 for field in ("input", "output", "cache_read", "cache_write"))


def median(values):
    return statistics.median(values) if values else None


def summarize(entries, problems, since=None):
    """The totals of a run.

    `entries` are its records, `problems` {id: problem}.  With `since`, only the
    problems first verified on or after that day count: a model may have seen
    the reference proof of an older one.
    """
    kept = [
        entry
        for entry in records.latest(entries).values()
        if entry["id"] in problems
        and (since is None or (problems[entry["id"]].get("first_verified") or "") >= since)
    ]
    counted = [entry for entry in kept if entry["outcome"] in COUNTED]
    solved = [entry for entry in counted if entry["outcome"] == records.SOLVED]
    trials = sorted({entry["trial"] for entry in counted})
    rates = []
    for trial in trials:
        of_trial = [entry for entry in counted if entry["trial"] == trial]
        rates.append(sum(entry["outcome"] == records.SOLVED for entry in of_trial) / len(of_trial))
    by_type = {}
    for entry in counted:
        of_type = by_type.setdefault(
            selection.kind_of(problems[entry["id"]]), {"trials": 0, "solved": 0}
        )
        of_type["trials"] += 1
        of_type["solved"] += entry["outcome"] == records.SOLVED
    reporting = [entry for entry in counted if total_tokens(entry) is not None]
    costs = [entry["cost_usd"] for entry in counted if entry["cost_usd"] is not None]
    return {
        "schema_version": records.SCHEMA_VERSION,
        "since": since,
        "problems": len({entry["id"] for entry in counted}),
        "trials_per_problem": len(trials),
        "trials": len(counted),
        "solved": len(solved),
        # The mean over trials of the share solved in each: one attempt per problem.
        "solved_share": statistics.fmean(rates) if rates else None,
        "solved_share_sem": statistics.stdev(rates) / len(rates) ** 0.5 if len(rates) > 1 else None,
        # Solved in at least one trial.  Not a score: it grows with the number of trials.
        "solved_in_any_trial": len({entry["id"] for entry in solved}),
        "errors": sum(entry["outcome"] == records.ERROR for entry in kept),
        "timed_out": sum(bool(entry["timed_out"]) for entry in counted),
        "seconds": {
            "total": sum(entry["seconds"] or 0 for entry in counted),
            "median_solved": median([e["seconds"] for e in solved if e["seconds"] is not None]),
            "self_reported": any("seconds" in entry["self_reported"] for entry in counted),
        },
        "tokens": {
            # Of the trials that reported tokens: a lower bound when some did not.
            "total": sum(total_tokens(entry) for entry in reporting) if reporting else None,
            "median_solved": median(
                [total_tokens(e) for e in solved if total_tokens(e) is not None]
            ),
            "trials_without": len(counted) - len(reporting),
            "self_reported": True,
        },
        "cost_usd": {"total": sum(costs) if costs else None, "trials_without": len(counted) - len(costs)},
        "by_type": dict(sorted(by_type.items())),
    }


def count(number, noun):
    return f"{number:,} {noun}" + ("" if number == 1 else "s")


def show(value, unit=""):
    if value is None:
        return "unknown"
    if isinstance(value, float):
        return f"{value:,.1f}{unit}"
    return f"{value:,}{unit}"


def report(summary, run_info=None):
    lines = []
    if run_info:
        limits = run_info["limits"]
        if limits is None:
            time_limit = "time limit not recorded: the solutions were made elsewhere"
        else:
            time_limit = f"time limit {limits['time_limit_seconds']} s per problem" + (
                "" if limits["standard_time_limit"] else " (not the standard limit)"
            )
        prover = run_info["prover"]
        lines += [
            f"benchmark  {run_info['benchmark']['commit']}"
            + (" with uncommitted changes" if run_info["benchmark"]["dirty"] else ""),
            f"prover     {prover.get('harness') or prover.get('command') or 'not stated'}"
            + f", model {prover.get('model') or 'not stated'}",
            f"network    {run_info['network']}"
            + (", enforced" if run_info.get("network_enforced") else ", declared"),
            time_limit,
        ]
    if summary["since"]:
        lines.append(f"only problems first verified on or after {summary['since']}")
    share = summary["solved_share"]
    solved = f"solved     {summary['solved']} of {count(summary['trials'], 'trial')}"
    if share is not None:
        solved += f", {100 * share:.1f}%"
    if summary["solved_share_sem"] is not None:
        solved += f" ± {100 * summary['solved_share_sem']:.1f} (standard error over {summary['trials_per_problem']} trials)"
    lines.append(solved)
    if summary["trials_per_problem"] > 1:
        lines.append(
            f"           {summary['solved_in_any_trial']} of {summary['problems']} problems "
            "solved in at least one trial (not a score)"
        )
    if summary["errors"]:
        lines.append(
            f"errors     {count(summary['errors'], 'trial')} failed outside the prover, not counted"
        )
    seconds, tokens, cost = summary["seconds"], summary["tokens"], summary["cost_usd"]
    lines.append(
        f"time       {show(seconds['total'], ' s')} in all, median {show(seconds['median_solved'], ' s')} "
        f"on solved problems, {summary['timed_out']} timed out"
        + (" (self-reported)" if seconds["self_reported"] else "")
    )
    lines.append(
        f"tokens     {show(tokens['total'])} in all, median {show(tokens['median_solved'])} "
        f"on solved problems (self-reported; {count(tokens['trials_without'], 'trial')} reported none)"
    )
    if cost["total"] is not None:
        lines.append(
            f"cost       ${cost['total']:,.2f} "
            f"(self-reported; {count(cost['trials_without'], 'trial')} reported none)"
        )
    for kind, of_type in summary["by_type"].items():
        lines.append(f"  {kind:22} {of_type['solved']} of {of_type['trials']}")
    return "\n".join(lines)


def judge_missing(run, problems, environment, *, sandboxed, timeout):
    """Judge the solutions under `run/solutions` that have no counted record yet.

    For solutions made elsewhere.  Their time comes from usage.json like their
    tokens, and the record says so.
    """
    done = {key for key, entry in records.latest(records.load(run)).items() if entry["outcome"] in COUNTED}
    for directory in sorted((run / "solutions").glob("*/*")):
        problem_id, trial = directory.parent.name, directory.name
        if not directory.is_dir() or not trial.isdigit() or (problem_id, int(trial)) in done:
            continue
        if problem_id not in problems:
            print(f"{problem_id}: not a problem of this benchmark, skipped", file=sys.stderr)
            continue
        problem = problems[problem_id]
        fields, verdict = records.judged(problem, directory, environment, sandboxed=sandboxed, timeout=timeout)
        logs = records.trial_directory(run, "logs", problem_id, trial)
        records.write_json(logs / "verdict.json", verdict)
        usage = records.read_usage(logs / "usage.json")
        entry = records.record(
            problem, int(trial), fields, usage, seconds=usage["seconds"], timed_out=False, measured=False
        )
        records.append(run, entry)
        print(f"{problem_id} trial {trial}: {entry['outcome']}" + (f" ({entry['stage']})" if entry["stage"] else ""))


def rejudge(run, problems, environment, *, sandboxed, timeout):
    """Judge every recorded solution again.  Returns the trials whose outcome differs."""
    differing = []
    for (problem_id, trial), entry in sorted(records.latest(records.load(run)).items()):
        directory = records.trial_directory(run, "solutions", problem_id, trial)
        if entry["outcome"] not in COUNTED or entry["stage"] in ("no_submission",) or problem_id not in problems:
            continue
        fields, _ = records.judged(problems[problem_id], directory, environment, sandboxed=sandboxed, timeout=timeout)
        same = fields["outcome"] == entry["outcome"]
        print(f"{problem_id} trial {trial}: recorded {entry['outcome']}, now {fields['outcome']}")
        if not same:
            differing.append((problem_id, trial))
    return differing


def main():
    cli = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    cli.add_argument("run", type=Path, help="the directory of a run")
    cli.add_argument("--since", metavar="YYYY-MM-DD", help="count only problems first verified from this day on")
    cli.add_argument("--judge", action="store_true", help="judge the solutions that have no record yet")
    cli.add_argument("--rejudge", action="store_true", help="judge every solution again and compare")
    cli.add_argument("--environment", type=Path, help="the environment written by benchmark/build.py")
    cli.add_argument("--no-sandbox", action="store_true", help="compile without a sandbox: only for solutions you trust")
    cli.add_argument("--timeout", type=float, help="seconds a solution may take to compile")
    # For --judge on solutions made elsewhere, which have no run.json yet.
    records.add_declarations(cli, required=False)
    options = cli.parse_args()
    run = options.run.resolve()
    info_path = run / "run.json"
    run_info = json.loads(info_path.read_text()) if info_path.exists() else None
    if options.judge or options.rejudge:
        if not options.environment:
            cli.error("--judge and --rejudge need --environment")
        environment = options.environment.resolve()
        listing = records.load_listing(environment)
        problems = {problem["id"]: problem for problem in listing["problems"]}
        judging = {"sandboxed": not options.no_sandbox, "timeout": options.timeout}
        if options.rejudge:
            differing = rejudge(run, problems, environment, **judging)
            print(f"{count(len(differing), 'trial')} differ from the records")
            sys.exit(1 if differing else 0)
        if run_info is None:
            if not options.network:
                cli.error(
                    "these solutions have no run.json: say with --network how their prover "
                    "was kept off the network, and name it with --model and --harness"
                )
            # What this script can say of a run it did not make.  The time limit and
            # the times are the word of whoever made the solutions.
            run_info = {
                "schema_version": records.SCHEMA_VERSION,
                "benchmark": records.benchmark_info(listing),
                "selection": None,
                "limits": None,
                "prover": {"command": None, **records.declarations(options)},
                "network": options.network,
                "network_enforced": False,
                "judge_sandboxed": not options.no_sandbox,
                "seconds_measured": False,
                "machine": None,
                "started_at": None,
                "finished_at": None,
            }
            records.write_json(info_path, run_info)
        judge_missing(run, problems, environment, **judging)
        records.write_json(run / "problems.json", listing)
    listing_path = run / "problems.json"
    if not listing_path.exists():
        raise SystemExit(f"{run} holds no problems.json: it is not a run of benchmark/run.py or score.py --judge")
    listing = json.loads(listing_path.read_text())
    problems = {problem["id"]: problem for problem in listing["problems"]}
    summary = summarize(records.load(run), problems, since=options.since)
    if options.since is None:
        records.write_json(run / "summary.json", summary)
    print(report(summary, run_info))


if __name__ == "__main__":
    main()
