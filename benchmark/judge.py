"""Judge one submission to a benchmark problem (Python 3.11+).

The submission is one Lean file that proves `submission`.  It is compiled in the
environment that benchmark/build.py wrote, where no proof of the repository can
be imported, and exported.  The export then goes to verifier/check.py in this
repository, which compares it with the proposition it generates itself, checks
its axioms and replays it in the kernel.  The verdict is the verifier's: this
script decides nothing about what counts as proved.

Compiling a Lean file runs the code it holds.  Judge a submission you do not
trust in a sandbox.

Exit status: 0 verified, 1 rejected, 2 the submission could not be judged.
"""

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import build

ROOT = build.ROOT
# How much of a tool's output a verdict keeps.
TAIL = 4000


class Unjudged(Exception):
    """The judge could not start: the fault is in its setup, not in the submission."""


def tail(text):
    return text[-TAIL:].strip()


def reason(text):
    """The line in which a tool says what it refused, if it wrote one."""
    for mark in ("uncaught exception: ", "error: "):
        for line in text.splitlines():
            if mark in line:
                return line.split(mark, 1)[1].strip()
    return None


def problem_of(environment, target):
    listing = environment / "problems.json"
    if not listing.exists():
        raise Unjudged(f"{environment} holds no problems.json: build it with benchmark/build.py")
    for problem in json.loads(listing.read_text())["problems"]:
        if problem["id"] == target:
            return problem
    raise Unjudged(f"{target} is not a problem of {environment}")


def check_environment(environment, problem):
    """The environment must state the problem from the sources this repository has now.

    The verifier would reject a proof of a changed statement anyway.  This says why
    before the submission is compiled.
    """
    here = build.statement_digest(problem["statement"], problem["module"], ROOT)
    there = build.statement_digest(problem["statement"], problem["module"], environment)
    if here != problem["statement_sha256"] or there != here:
        raise Unjudged(
            f"the statement of {problem['id']} in {environment} is not the one of this "
            "repository: rebuild the environment with benchmark/build.py"
        )
    if not (environment / ".lake/packages/mathlib").exists():
        raise Unjudged(f"run `lake exe cache get` in {environment} first")


def judge(target, submission, environment, self_test=False, timeout=None):
    problem = problem_of(environment, target)
    check_environment(environment, problem)
    verdict = {
        "target": target,
        "statement_sha256": problem["statement_sha256"],
        "submission_sha256": hashlib.sha256(submission.read_bytes()).hexdigest(),
    }

    def rejected(stage, detail):
        return {
            **verdict,
            "verdict": "rejected",
            "stage": stage,
            "reason": reason(detail),
            "detail": tail(detail),
        }

    lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
    capture = lambda args, **kw: subprocess.run(
        args, check=False, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, **kw
    )
    built = capture([lake, "build", problem["module"]], cwd=environment)
    if built.returncode:
        raise Unjudged(f"the environment does not build:\n{tail(built.stdout)}")
    lean_bin = Path(
        capture([lake, "env", "lean", "--print-prefix"], cwd=environment).stdout.strip()
    ) / "bin"
    search = capture([lake, "env", "printenv", "LEAN_PATH"], cwd=environment).stdout.strip()
    with tempfile.TemporaryDirectory(prefix="qintegrability-judge-") as directory:
        work = Path(directory)
        env = dict(
            os.environ,
            PATH=f"{lean_bin}{os.pathsep}{os.environ.get('PATH', '')}",
            LEAN_PATH=f"{work}{os.pathsep}{search}",
            LEAN_ABORT_ON_PANIC="1",
        )
        shutil.copyfile(submission, work / "Submission.lean")
        try:
            compiled = capture(
                [lean_bin / "lean", "-o", "Submission.olean", "Submission.lean"],
                env=env,
                cwd=work,
                timeout=timeout,
            )
        except subprocess.TimeoutExpired:
            return rejected("compile", f"the submission did not compile within {timeout} seconds")
        if compiled.returncode:
            return rejected("compile", compiled.stdout)
        # The constants to export are the verifier's to name.
        names = capture(
            [lean_bin / "lean", "--run", str(ROOT / "verifier/Compare.lean"), "targets"], env=env
        )
        if names.returncode:
            raise Unjudged(f"the verifier did not name its targets:\n{tail(names.stdout)}")
        export = work / "Submission.ndjson"
        with export.open("w") as stream:
            exported = subprocess.run(
                [lean_bin / "leanexport", "Submission", "--", *names.stdout.split()],
                env=env,
                cwd=work,
                check=False,
                stdout=stream,
                stderr=subprocess.PIPE,
                text=True,
            )
        if exported.returncode:
            return rejected("export", exported.stderr)
        receipt = work / "receipt.json"
        check = [
            sys.executable, str(ROOT / "verifier/check.py"), target,
            "--submission-export", str(export), "--receipt", str(receipt),
        ]
        if self_test:
            check.append("--self-test")
        checked = capture(check, cwd=ROOT)
        if checked.returncode or not receipt.exists():
            return rejected("verify", checked.stdout)
        return {**verdict, "verdict": "verified", "receipt": json.loads(receipt.read_text())}


def main():
    cli = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    cli.add_argument("target", help="the id of the problem")
    cli.add_argument("submission", type=Path, help="one Lean file that proves `submission`")
    cli.add_argument(
        "--environment", type=Path, required=True,
        help="the environment written by benchmark/build.py, with the mathlib cache fetched",
    )
    cli.add_argument(
        "--self-test", action="store_true",
        help="also have the verifier reject a placeholder, an unreviewed axiom and a changed target",
    )
    cli.add_argument("--timeout", type=float, help="seconds the submission may take to compile")
    cli.add_argument("--output", type=Path, help="write the verdict as JSON")
    options = cli.parse_args()
    try:
        verdict = judge(
            options.target,
            options.submission.resolve(),
            options.environment.resolve(),
            self_test=options.self_test,
            timeout=options.timeout,
        )
    except Unjudged as fault:
        print(fault, file=sys.stderr)
        sys.exit(2)
    report = json.dumps(verdict, indent=2) + "\n"
    if options.output:
        options.output.parent.mkdir(parents=True, exist_ok=True)
        options.output.write_text(report)
    print(report, end="")
    sys.exit(0 if verdict["verdict"] == "verified" else 1)


if __name__ == "__main__":
    main()
