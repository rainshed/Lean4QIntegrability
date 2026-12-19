"""What a run of the benchmark writes down, shared by benchmark/run.py and benchmark/score.py.

A run is a directory:

    run.json                         what was run: benchmark, problems, limits, prover
    results.jsonl                    one record for each trial of each problem
    summary.json                     the totals of the records
    solutions/<id>/<trial>/          Submission.lean and Submission/
    logs/<id>/<trial>/               prover.log, usage.json, verdict.json, the prover's logs

A record says whether the problem was solved, how long the prover took and what
it used.  The time is measured by run.py.  Tokens and cost are whatever the
prover wrote to usage.json: nothing here can observe them.
"""

import json
import os
import platform
import subprocess
import threading
from datetime import datetime, timezone
from pathlib import Path

import build
import judge as judging

SCHEMA_VERSION = 1
# The seconds a prover gets for one problem unless a run says otherwise.  A run
# with another limit says so, and its results compare only with runs of that limit.
STANDARD_TIME_LIMIT = 3600
# The benchmark requires a prover to work without network access.  `none`: its
# process has none, which run.py enforces.  `model-api`: the harness reaches the
# API of its model and nothing else, which the person running it declares.
NETWORK = ("none", "model-api")
SOLVED, UNSOLVED, ERROR = "solved", "unsolved", "error"
# The field of a record's `tokens`, and its name in usage.json.
TOKENS = {
    "input": "input_tokens",
    "output": "output_tokens",
    "cache_read": "cache_read_tokens",
    "cache_write": "cache_write_tokens",
    "reasoning": "reasoning_tokens",
}

WRITING = threading.Lock()


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def amount(value, kind=int):
    """A count or a cost as reported, or None: an absent value is unknown, not zero."""
    if isinstance(value, bool) or not isinstance(value, (int, float)) or value < 0:
        return None
    return kind(value)


def read_usage(path):
    """What a prover reported of itself in usage.json; every field may be missing."""
    try:
        reported = json.loads(path.read_text())
    except (OSError, ValueError):
        reported = None
    if not isinstance(reported, dict):
        reported = {}
    model = reported.get("model")
    return {
        "tokens": {field: amount(reported.get(name)) for field, name in TOKENS.items()},
        "cost_usd": amount(reported.get("cost_usd"), float),
        "model": model if isinstance(model, str) else None,
        "seconds": amount(reported.get("seconds"), float),
    }


def load_listing(environment):
    listing = environment / "problems.json"
    if not listing.exists():
        raise SystemExit(f"{environment} holds no problems.json: build it with benchmark/build.py")
    return json.loads(listing.read_text())


def benchmark_info(listing):
    """Where the problems of a run come from."""
    dirty = subprocess.run(
        ["git", "status", "--porcelain"],
        cwd=build.ROOT, check=False, text=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
    )
    return {
        "commit": listing.get("commit"),
        # Uncommitted changes in the repository that judges: the commit alone
        # does not then say what was run.
        "dirty": bool(dirty.stdout.strip()) if dirty.returncode == 0 else None,
        "toolchain": listing.get("toolchain"),
        "manifest_sha256": listing.get("manifest_sha256"),
        "canary": listing.get("canary"),
    }


def machine():
    return {"platform": platform.platform(), "cpus": os.cpu_count()}


def add_declarations(cli, required=True):
    """What only the person who runs a prover can say of it."""
    cli.add_argument(
        "--network", choices=NETWORK, required=required,
        help="`none`: the prover's process has no network access. `model-api`: the harness "
        "reaches the API of its model and nothing else. The benchmark allows nothing more",
    )
    cli.add_argument("--model", help="the model, as its provider names it")
    cli.add_argument("--harness", help="the agent or harness that runs the model")
    cli.add_argument("--harness-version")
    cli.add_argument("--notes", help="anything else a reader of the results should know")


def declarations(options):
    return {
        "model": options.model,
        "harness": options.harness,
        "harness_version": options.harness_version,
        "notes": options.notes,
    }


def trial_directory(run, kind, problem_id, trial):
    return run / kind / problem_id / str(trial)


def judged(problem, solution, environment, *, sandboxed=True, timeout=None, judge=None):
    """The fields of a record that the judge decides, and its verdict."""
    started = now()
    try:
        verdict = (judge or judging.judge)(
            problem["id"], solution, environment, sandboxed=sandboxed, timeout=timeout
        )
    except judging.Unjudged as fault:
        verdict = {"verdict": "unjudged", "stage": "judge", "reason": str(fault)}
    outcome = {"verified": SOLVED, "rejected": UNSOLVED}.get(verdict["verdict"], ERROR)
    fields = {
        "outcome": outcome,
        "stage": verdict.get("stage"),
        "reason": verdict.get("reason"),
        "solution_sha256": verdict.get("solution_sha256"),
        "judge": {"started_at": started, "finished_at": now()},
    }
    return fields, verdict


def record(problem, trial, fields, usage, *, seconds, timed_out, prover=None, measured=True):
    """One line of results.jsonl."""
    self_reported = ["tokens", "cost_usd"]
    if not measured:
        self_reported.append("seconds")
    return {
        "schema_version": SCHEMA_VERSION,
        "id": problem["id"],
        "trial": trial,
        "statement_sha256": problem["statement_sha256"],
        "outcome": fields["outcome"],
        "stage": fields["stage"],
        "reason": fields["reason"],
        "seconds": seconds,
        "timed_out": timed_out,
        "phases": {"prover": prover, "judge": fields.get("judge")},
        "tokens": usage["tokens"],
        "cost_usd": usage["cost_usd"],
        "model": usage["model"],
        "solution_sha256": fields.get("solution_sha256"),
        "self_reported": self_reported,
    }


def append(run, entry):
    with WRITING, (run / "results.jsonl").open("a") as results:
        results.write(json.dumps(entry) + "\n")


def load(run):
    path = run / "results.jsonl"
    if not path.exists():
        return []
    return [json.loads(line) for line in path.read_text().splitlines() if line.strip()]


def latest(records):
    """{(id, trial): record}: a later record of the same trial replaces an earlier one."""
    return {(entry["id"], entry["trial"]): entry for entry in records}


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    Path(path).write_text(json.dumps(value, indent=2) + "\n")
