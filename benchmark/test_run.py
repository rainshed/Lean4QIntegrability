"""Tests of one trial of a run, with a prover that is a shell command and a judge that is not Lean."""

import shlex
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

import build
import records
import run
import sandbox

PROBLEM = {
    "id": "A",
    "module": f"{build.PACKAGE}.Tasks.T",
    "statement": "Tasks.T.s",
    "statement_sha256": "0",
}
PROOF = "theorem submission : Tasks.T.s := trivial"


def accepts(target, solution, environment, **_):
    """A judge that accepts any solution without `sorry`."""
    text = (solution / "Submission.lean").read_text()
    verdict = "rejected" if "sorry" in text else "verified"
    return {"verdict": verdict, "stage": None if verdict == "verified" else "verify", "solution_sha256": "1"}


class Trial(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        root = Path(directory.name).resolve()
        self.environment = root / "environment"
        (self.environment / build.PACKAGE / "Tasks").mkdir(parents=True)
        (self.environment / build.PACKAGE / "Tasks/T.lean").write_text("def t := 1\n")
        for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
            (self.environment / name).write_text("{}\n")
        (self.environment / ".lake/packages").mkdir(parents=True)
        self.run = root / "run"
        self.run.mkdir()

    def trial(self, script, time_limit=20, **config):
        config = {
            "run": self.run,
            "environment": self.environment,
            "argv": [sys.executable, "-c", script],
            "time_limit": time_limit,
            "sandboxed": False,
            "compile_timeout": None,
            "keep_workspaces": False,
            **config,
        }
        return run.run_trial(PROBLEM, 1, config, judge=accepts)

    def test_a_proof_is_solved_and_its_files_are_kept(self):
        script = (
            "import json, os, pathlib\n"
            f"pathlib.Path('Submission.lean').write_text({PROOF!r})\n"
            "pathlib.Path('Submission/H.lean').write_text('-- helper')\n"
            "pathlib.Path('logs').mkdir(); pathlib.Path('logs/steps.txt').write_text(os.environ['BENCHMARK_PROBLEM'])\n"
            "json.dump({'input_tokens': 7, 'output_tokens': 3, 'model': 'm'}, open('usage.json', 'w'))\n"
        )
        entry = self.trial(script)
        self.assertEqual((entry["outcome"], entry["timed_out"]), ("solved", False))
        self.assertEqual((entry["tokens"]["input"], entry["tokens"]["output"], entry["model"]), (7, 3, "m"))
        self.assertIsNone(entry["tokens"]["cache_read"])
        self.assertEqual(entry["self_reported"], ["tokens", "cost_usd"])
        self.assertEqual(entry["phases"]["prover"]["exit_status"], 0)
        solution = self.run / "solutions/A/1"
        self.assertEqual((solution / "Submission.lean").read_text(), PROOF)
        self.assertTrue((solution / "Submission/H.lean").exists())
        self.assertEqual((self.run / "logs/A/1/prover/steps.txt").read_text(), "A")
        self.assertFalse((self.run / "workspaces").exists())
        self.assertEqual(records.load(self.run), [entry])

    def test_an_untouched_problem_is_not_judged(self):
        entry = self.trial("print('nothing to say')")
        self.assertEqual((entry["outcome"], entry["stage"]), ("unsolved", "no_submission"))
        self.assertFalse((self.run / "logs/A/1/verdict.json").exists())
        self.assertIn("nothing to say", (self.run / "logs/A/1/prover.log").read_text())

    def test_a_changed_file_that_still_says_sorry_is_judged_and_rejected(self):
        entry = self.trial("open('Submission.lean', 'a').write('-- tried\\n')")
        self.assertEqual((entry["outcome"], entry["stage"]), ("unsolved", "verify"))

    def test_the_time_limit_ends_the_prover_and_what_it_wrote_is_still_judged(self):
        script = (
            "import pathlib, time\n"
            f"pathlib.Path('Submission.lean').write_text({PROOF!r})\n"
            "time.sleep(60)\n"
        )
        entry = self.trial(script, time_limit=2)
        self.assertEqual((entry["outcome"], entry["timed_out"]), ("solved", True))
        self.assertLess(entry["seconds"], 20)
        idle = self.trial("import time; time.sleep(60)", time_limit=1)
        self.assertEqual((idle["outcome"], idle["stage"], idle["timed_out"]), ("unsolved", "timeout", True))

    def test_a_prover_that_does_not_start_is_an_error_and_not_a_failure(self):
        entry = self.trial("", argv=[str(self.run / "no-such-prover")])
        self.assertEqual((entry["outcome"], entry["stage"]), ("error", "prover"))
        self.assertIsNone(entry["seconds"])

    def test_a_judge_that_cannot_judge_is_an_error(self):
        def broken(*_, **__):
            raise run.judging.Unjudged("the environment does not build")

        config = {
            "run": self.run, "environment": self.environment, "time_limit": 20, "sandboxed": False,
            "compile_timeout": None, "keep_workspaces": True,
            "argv": [sys.executable, "-c", f"open('Submission.lean', 'w').write({PROOF!r})"],
        }
        entry = run.run_trial(PROBLEM, 1, config, judge=broken)
        self.assertEqual((entry["outcome"], entry["stage"]), ("error", "judge"))
        self.assertTrue((self.run / "workspaces/A/1/Submission.lean").exists())

    @unittest.skipUnless(sandbox.works(), "this system has no working sandbox")
    def test_network_none_takes_the_network_from_the_prover(self):
        script = (
            "import socket\n"
            "try:\n"
            "    socket.socket().connect(('127.0.0.1', 9))\n"
            "except PermissionError:\n"
            f"    open('Submission.lean', 'w').write({PROOF!r})\n"
            "except OSError:\n"
            "    pass\n"
        )
        argv = run.prover_command(f"{sys.executable} -c {shlex.quote(script)}", "none")
        self.assertEqual(self.trial("", argv=argv)["outcome"], "solved")
        shutil.rmtree(self.run / "solutions")
        open_argv = run.prover_command(f"{sys.executable} -c {shlex.quote(script)}", "model-api")
        self.assertEqual(self.trial("", argv=open_argv)["stage"], "no_submission")


@unittest.skipUnless(sandbox.works(), "this system has no working sandbox")
class Sandbox(unittest.TestCase):
    def test_writing_is_confined_to_the_given_directory(self):
        import subprocess

        with tempfile.TemporaryDirectory() as directory:
            inside = Path(directory).resolve() / "inside"
            inside.mkdir()
            write = lambda path: subprocess.run(
                sandbox.wrap([sys.executable, "-c", f"open({str(path)!r}, 'w').write('x')"], writable=[inside]),
                check=False, capture_output=True,
            ).returncode
            self.assertEqual(write(inside / "a"), 0)
            self.assertNotEqual(write(inside.parent / "b"), 0)
            self.assertFalse((inside.parent / "b").exists())


if __name__ == "__main__":
    unittest.main()
