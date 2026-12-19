"""Tests of the records of a run and of their totals."""

import json
import tempfile
import unittest
from pathlib import Path

import records
import score

PROBLEMS = {
    "a": {"id": "a", "kind": "specialization", "first_verified": "2026-12-09"},
    "b": {"id": "b", "kind": "claim", "expectation": "holds", "first_verified": "2026-12-15"},
    "c": {"id": "c", "kind": "claim", "expectation": "fails", "first_verified": None},
}


def entry(problem, trial, outcome, seconds=10.0, tokens=(100, 10), **more):
    usage = {"tokens": dict.fromkeys(records.TOKENS), "cost_usd": None, "model": None}
    if tokens:
        usage["tokens"].update(input=tokens[0], output=tokens[1])
    fields = {"outcome": outcome, "stage": None, "reason": None}
    made = records.record(
        {"id": problem, "statement_sha256": "0"}, trial, fields, usage, seconds=seconds, timed_out=False
    )
    made.update(more)
    return made


class Usage(unittest.TestCase):
    def read(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "usage.json"
            if text is not None:
                path.write_text(text)
            return records.read_usage(path)

    def test_a_missing_or_broken_report_is_unknown_not_zero(self):
        for text in (None, "not json", "[1, 2]"):
            with self.subTest(text=text):
                usage = self.read(text)
                self.assertEqual(set(usage["tokens"].values()), {None})
                self.assertIsNone(usage["cost_usd"])

    def test_only_counts_are_taken(self):
        usage = self.read(json.dumps({
            "model": "m", "input_tokens": 5, "output_tokens": "many", "cache_read_tokens": -1,
            "reasoning_tokens": True, "cost_usd": 0.5, "seconds": 12,
        }))
        self.assertEqual(usage["tokens"], {
            "input": 5, "output": None, "cache_read": None, "cache_write": None, "reasoning": None,
        })
        self.assertEqual((usage["cost_usd"], usage["model"], usage["seconds"]), (0.5, "m", 12.0))


class Summary(unittest.TestCase):
    def test_a_problem_counts_one_or_zero_and_an_error_neither(self):
        summary = score.summarize(
            [entry("a", 1, "solved", 30.0), entry("b", 1, "unsolved", 50.0), entry("c", 1, "error", None)],
            PROBLEMS,
        )
        self.assertEqual((summary["solved"], summary["trials"], summary["errors"]), (1, 2, 1))
        self.assertEqual(summary["solved_share"], 0.5)
        self.assertEqual(summary["seconds"], {"total": 80.0, "median_solved": 30.0, "self_reported": False})
        self.assertEqual(summary["by_type"]["specialization"], {"trials": 1, "solved": 1})

    def test_a_later_record_of_a_trial_replaces_the_earlier_one(self):
        summary = score.summarize([entry("a", 1, "error"), entry("a", 1, "solved")], PROBLEMS)
        self.assertEqual((summary["solved"], summary["errors"]), (1, 0))

    def test_trials_give_a_mean_and_never_a_best_of(self):
        entries = [
            entry("a", 1, "solved"), entry("b", 1, "unsolved"),
            entry("a", 2, "unsolved"), entry("b", 2, "unsolved"),
        ]
        summary = score.summarize(entries, PROBLEMS)
        self.assertEqual(summary["solved_share"], 0.25)
        self.assertAlmostEqual(summary["solved_share_sem"], 0.25)
        self.assertEqual(summary["solved_in_any_trial"], 1)

    def test_tokens_that_were_not_reported_are_counted_as_missing(self):
        entries = [entry("a", 1, "solved", tokens=(100, 10)), entry("b", 1, "unsolved", tokens=None)]
        tokens = score.summarize(entries, PROBLEMS)["tokens"]
        self.assertEqual((tokens["total"], tokens["median_solved"], tokens["trials_without"]), (110, 110, 1))
        none = score.summarize([entry("b", 1, "unsolved", tokens=None)], PROBLEMS)["tokens"]
        self.assertIsNone(none["total"])

    def test_since_drops_older_and_undated_problems(self):
        entries = [entry("a", 1, "solved"), entry("b", 1, "solved"), entry("c", 1, "solved")]
        summary = score.summarize(entries, PROBLEMS, since="2026-12-10")
        self.assertEqual((summary["problems"], summary["solved"]), (1, 1))

    def test_the_report_of_an_empty_run_can_be_written(self):
        self.assertIn("0 of 0 trials", score.report(score.summarize([], PROBLEMS)))


if __name__ == "__main__":
    unittest.main()
