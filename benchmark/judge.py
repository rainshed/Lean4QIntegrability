"""Judge one solution to a benchmark problem (Python 3.11+).

A solution is a file `Submission.lean` that proves `submission`, with any modules
of its own under `Submission/`.  The judge writes a workspace of its own from the
environment that benchmark/build.py wrote, puts only those files into it, and
builds and exports them there, in a sandbox without network access that can
write nowhere else.  The export then goes to verifier/check.py in this
repository, which compares it with the proposition it generates itself, checks
its axioms and replays it in the kernel.  The verdict is the verifier's: this
script decides nothing about what counts as proved.

Exit status: 0 verified, 1 rejected, 2 the solution could not be judged.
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
import sandbox

ROOT = build.ROOT
SOLUTION = build.SOLUTION
# How much of a tool's output a verdict keeps.
TAIL = 4000


class Unjudged(Exception):
    """The judge could not do its work: the fault is in its setup, not in the solution."""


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
    before the solution is compiled.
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


def solution_files(solution):
    """{path in the workspace: file}: `Submission.lean` and the Lean files under `Submission/`.

    A single Lean file is taken as `Submission.lean`.  Nothing else of a solution
    is read, and a symbolic link is not followed.
    """
    if solution.is_file():
        return {Path(f"{SOLUTION}.lean"): solution}
    files = {}
    main = solution / f"{SOLUTION}.lean"
    if main.is_file() and not main.is_symlink():
        files[Path(f"{SOLUTION}.lean")] = main
    modules = solution / SOLUTION
    if modules.is_dir() and not modules.is_symlink():
        for path in sorted(modules.rglob("*.lean")):
            inside = path.relative_to(solution)
            linked = any((solution / parent).is_symlink() for parent in inside.parents)
            if path.is_file() and not path.is_symlink() and not linked:
                files[inside] = path
    return files


def solution_digest(files):
    """One hash of a solution: of the names and the contents of its files."""
    lines = [f"{name} {build.digest(path.read_bytes())}" for name, path in sorted(files.items())]
    return hashlib.sha256("\n".join(lines).encode()).hexdigest()


def judge(target, solution, environment, *, sandboxed=True, self_test=False, timeout=None):
    problem = problem_of(environment, target)
    check_environment(environment, problem)
    files = solution_files(solution)
    verdict = {
        "target": target,
        "statement_sha256": problem["statement_sha256"],
        "solution_sha256": solution_digest(files),
        "sandboxed": sandboxed,
    }

    def rejected(stage, detail):
        return {
            **verdict,
            "verdict": "rejected",
            "stage": stage,
            "reason": reason(detail),
            "detail": tail(detail),
        }

    if Path(f"{SOLUTION}.lean") not in files:
        return rejected("no_submission", f"the solution holds no {SOLUTION}.lean")
    if sandboxed and not sandbox.works():
        raise Unjudged(
            "a solution is compiled in a sandbox, and this system has none that works: "
            "macOS needs sandbox-exec, Linux needs bwrap. --no-sandbox compiles without one; "
            "use it only for solutions you trust"
        )
    lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
    capture = lambda args, **kw: subprocess.run(
        args, check=False, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, **kw
    )
    built = capture([lake, "build", problem["module"]], cwd=environment)
    if built.returncode:
        raise Unjudged(f"the environment does not build:\n{tail(built.stdout)}")
    with tempfile.TemporaryDirectory(prefix="qintegrability-judge-") as directory:
        work = Path(os.path.realpath(directory))
        workspace = work / "workspace"
        build.write_workspace(workspace, environment)
        # The configuration is the judge's own, whatever the environment has become.
        (workspace / "lakefile.toml").write_text(build.lakefile())
        for inside, path in files.items():
            (workspace / inside).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, workspace / inside)
        (work / "tmp").mkdir()
        env = dict(os.environ, TMPDIR=str(work / "tmp"), LEAN_ABORT_ON_PANIC="1")
        # What runs on the solution runs here: without network, writing only to `work`.
        guard = (lambda args: sandbox.wrap(args, writable=[work])) if sandboxed else list
        try:
            compiled = capture(
                guard([lake, "build", SOLUTION]), cwd=workspace, env=env, timeout=timeout
            )
        except subprocess.TimeoutExpired:
            return rejected("compile", f"error: the solution did not compile within {timeout} seconds")
        if compiled.returncode:
            return rejected("compile", compiled.stdout)
        lean_bin = Path(
            capture([lake, "env", "lean", "--print-prefix"], cwd=workspace).stdout.strip()
        ) / "bin"
        search = capture([lake, "env", "printenv", "LEAN_PATH"], cwd=workspace).stdout.strip()
        env.update(PATH=f"{lean_bin}{os.pathsep}{env.get('PATH', '')}", LEAN_PATH=search)
        # The constants to export are the verifier's to name.
        names = capture(
            [lean_bin / "lean", "--run", str(ROOT / "verifier/Compare.lean"), "targets"], env=env
        )
        if names.returncode:
            raise Unjudged(f"the verifier did not name its targets:\n{tail(names.stdout)}")
        export = work / f"{SOLUTION}.ndjson"
        with export.open("w") as stream:
            exported = subprocess.run(
                guard([lean_bin / "leanexport", SOLUTION, "--", *names.stdout.split()]),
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
    cli.add_argument(
        "solution", type=Path,
        help="a directory with Submission.lean and optionally Submission/, or one Lean file",
    )
    cli.add_argument(
        "--environment", type=Path, required=True,
        help="the environment written by benchmark/build.py, with the mathlib cache fetched",
    )
    cli.add_argument(
        "--no-sandbox", action="store_true",
        help="compile the solution without a sandbox: only for a solution you trust",
    )
    cli.add_argument(
        "--self-test", action="store_true",
        help="also have the verifier reject a placeholder, an unreviewed axiom and a changed target",
    )
    cli.add_argument("--timeout", type=float, help="seconds the solution may take to compile")
    cli.add_argument("--output", type=Path, help="write the verdict as JSON")
    options = cli.parse_args()
    try:
        verdict = judge(
            options.target,
            options.solution.resolve(),
            options.environment.resolve(),
            sandboxed=not options.no_sandbox,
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
