"""Tests of benchmark/build.py that need neither Lean nor the generator."""

import tempfile
import unittest
from pathlib import Path

import build
import judge
import tomllib


def tree(files):
    """A temporary package: {module: source}."""
    directory = tempfile.TemporaryDirectory()
    root = Path(directory.name)
    for module, text in files.items():
        path = build.source(module, root)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
    return directory, root


class HeaderImports(unittest.TestCase):
    def test_reads_every_form_of_import(self):
        text = (
            "module\n\n-- Generated.\npublic import A.B\nimport C\n"
            "public meta import D\nimport all E\n/- a\ncomment -/\nmeta import F\n\n"
            "namespace X\nimport NotAnImport\n"
        )
        self.assertEqual(build.header_imports(text), ["A.B", "C", "D", "E", "F"])

    def test_stops_at_the_first_declaration(self):
        self.assertEqual(build.header_imports("theorem t : True := trivial\nimport A\n"), [])


class Closure(unittest.TestCase):
    def setUp(self):
        p = build.PACKAGE
        self.directory, self.root = tree(
            {
                f"{p}.Tasks.T": f"module\npublic import {p}.Models.M\npublic import Mathlib.X\n",
                f"{p}.Models.M": f"import {p}.Core.C\n",
                f"{p}.Core.C": "def c := 1\n",
                f"{p}.Results.R": f"import {p}.Tasks.T\nimport {p}.Knowledge.K\n",
                f"{p}.Knowledge.K": "theorem k : True := trivial\n",
            }
        )
        self.addCleanup(self.directory.cleanup)

    def test_follows_the_package_and_leaves_the_rest(self):
        p = build.PACKAGE
        reached = build.closure([f"{p}.Tasks.T"], self.root)
        self.assertEqual(list(reached), [f"{p}.Core.C", f"{p}.Models.M", f"{p}.Tasks.T"])

    def test_a_missing_module_is_an_error(self):
        p = build.PACKAGE
        build.source(f"{p}.Core.C", self.root).unlink()
        with self.assertRaises(ValueError):
            build.closure([f"{p}.Tasks.T"], self.root)

    def test_the_digest_follows_a_definition_under_the_statement(self):
        p = build.PACKAGE
        before = build.statement_digest("Tasks.T.s", f"{p}.Tasks.T", self.root)
        build.source(f"{p}.Results.R", self.root).write_text("-- another proof\n")
        self.assertEqual(before, build.statement_digest("Tasks.T.s", f"{p}.Tasks.T", self.root))
        build.source(f"{p}.Core.C", self.root).write_text("def c := 2\n")
        self.assertNotEqual(before, build.statement_digest("Tasks.T.s", f"{p}.Tasks.T", self.root))
        self.assertNotEqual(before, build.statement_digest("Tasks.T.u", f"{p}.Tasks.T", self.root))


class Environment(unittest.TestCase):
    def test_the_lakefile_keeps_options_and_requirements(self):
        written = tomllib.loads(build.lakefile())
        original = tomllib.loads((build.ROOT / "lakefile.toml").read_text())
        self.assertEqual(written["name"], original["name"])
        self.assertEqual(written.get("leanOptions"), original.get("leanOptions"))
        self.assertEqual(written.get("require"), original.get("require"))
        self.assertEqual(
            [library["globs"] for library in written["lean_lib"]],
            [[f"{build.PACKAGE}.+"], ["Problems.+"], ["Submission", "Submission.+"]],
        )

    def test_the_challenge_is_the_one_the_verifier_builds(self):
        # verifier/check.py: the imports, `open Lean4QIntegrability`, then the theorem.
        text = build.challenge("Lean4QIntegrability.Tasks.T", "Tasks.T.s")
        self.assertEqual(
            [line for line in text.splitlines() if not line.startswith("--")],
            [
                "import Lean4QIntegrability.Tasks.T",
                "open Lean4QIntegrability",
                "theorem submission : Tasks.T.s := by sorry",
            ],
        )

    def test_writing_keeps_the_lake_directory_and_drops_stale_files(self):
        p = build.PACKAGE
        directory, root = tree({f"{p}.Tasks.T": "def t := 1\n"})
        self.addCleanup(directory.cleanup)
        for name in ("lean-toolchain", "lake-manifest.json"):
            (root / name).write_text("{}\n")
        (root / "lakefile.toml").write_text(f'name = "{p}"\n')
        out = root / "out"
        (out / ".lake").mkdir(parents=True)
        (out / "Problems").mkdir()
        (out / "Problems/Stale.lean").write_text("")
        listing = {
            "commit": "0",
            "problems": [
                {"id": "A", "module": f"{p}.Tasks.T", "statement": "Tasks.T.s", "file": "Problems/A.lean"}
            ],
        }
        build.write_environment(out, listing, build.closure([f"{p}.Tasks.T"], root), root)
        self.assertTrue((out / ".lake").exists())
        self.assertFalse((out / "Problems/Stale.lean").exists())
        self.assertTrue((out / "Problems/A.lean").exists())
        self.assertTrue(build.source(f"{p}.Tasks.T", out).exists())


class Workspace(unittest.TestCase):
    def setUp(self):
        p = build.PACKAGE
        self.directory, root = tree({f"{p}.Tasks.T": "def t := 1\n"})
        self.addCleanup(self.directory.cleanup)
        self.environment = root
        for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
            (root / name).write_text("{}\n")
        (root / ".lake/packages/mathlib").mkdir(parents=True)
        (root / ".lake/build/lib").mkdir(parents=True)
        (root / ".lake/build/lib/T.olean").write_text("built")
        self.problem = {"id": "A", "module": f"{p}.Tasks.T", "statement": "Tasks.T.s"}

    def test_a_workspace_states_the_problem_and_shares_only_the_packages(self):
        workspace = self.environment / "w"
        build.write_workspace(workspace, self.environment, self.problem)
        self.assertIn("theorem submission : Tasks.T.s := by sorry", (workspace / "Submission.lean").read_text())
        self.assertIn(build.CANARY, (workspace / "Submission.lean").read_text())
        self.assertTrue((workspace / "Submission").is_dir())
        self.assertTrue((workspace / ".lake/packages").is_symlink())
        self.assertFalse((workspace / ".lake/build").is_symlink())
        self.assertEqual((workspace / ".lake/build/lib/T.olean").read_text(), "built")
        self.assertFalse((workspace / "Problems").exists())
        self.assertFalse((workspace / "problems.json").exists())

    def test_the_judge_reads_only_the_lean_files_of_a_solution(self):
        solution = self.environment / "s"
        (solution / "Submission/Deep").mkdir(parents=True)
        (solution / "Submission.lean").write_text("theorem submission : True := trivial\n")
        (solution / "Submission/Deep/H.lean").write_text("-- helper\n")
        (solution / "Submission/notes.txt").write_text("not Lean\n")
        (solution / "lakefile.toml").write_text("# not the judge's\n")
        (solution / "Submission/Linked.lean").symlink_to(self.environment / "lakefile.toml")
        files = judge.solution_files(solution)
        self.assertEqual(
            sorted(map(str, files)), ["Submission.lean", "Submission/Deep/H.lean"]
        )
        single = judge.solution_files(solution / "Submission/Deep/H.lean")
        self.assertEqual(list(map(str, single)), ["Submission.lean"])
        self.assertNotEqual(judge.solution_digest(files), judge.solution_digest(single))


class Reason(unittest.TestCase):
    def test_the_verifier_is_quoted_before_a_compiler(self):
        text = "Challenge.lean:3:8: warning: uses sorry\nuncaught exception: Illegal axiom detected: 'sorryAx'\nTraceback\n"
        self.assertEqual(judge.reason(text), "Illegal axiom detected: 'sorryAx'")
        self.assertEqual(judge.reason("S.lean:1:0: error: unknown module\n"), "unknown module")
        self.assertIsNone(judge.reason("nothing to say\n"))


if __name__ == "__main__":
    unittest.main()
