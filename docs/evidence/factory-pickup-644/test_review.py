"""Offline checks. The report reader has no authority to approve a delivery."""
import json
from pathlib import Path
import unittest

from review import assess, reference

RULE = Path(__file__).with_name("requirement.json").read_bytes()
OBS = Path(__file__).with_name("observations.json").read_bytes()


class ReviewTests(unittest.TestCase):
    def test_exact_observations(self):
        receipt = assess(RULE, OBS)
        self.assertEqual(receipt["capture"], "reference")
        self.assertEqual(receipt["functional_proof"], "not attempted")
        expected = {
            "baseline": [], "comment": [],
            "other_player": [("grant", 0, 1, 1, 2), ("grant", 0, 2, 2, 1)],
            "always_refuse": [("grant", 0, 1, 1, 0), ("grant", 0, 2, 2, 0)],
            "steal": [("retain", 1, 2, 1, 2)],
            "invalid_player": [("refuse", 0, 3, 0, 1)],
        }
        self.assertEqual(set(receipt["applications"]), set(expected))
        for name, app in receipt["applications"].items():
            checks = app["checks"]
            self.assertEqual({k: v["tested"] for k, v in checks.items()},
                             {"grant": 2, "refuse": 3, "retain": 10})
            self.assertEqual([(k, d["owner"], d["claimant"], d["expected"], d["observed"])
                              for k, c in checks.items() for d in c["differences"]], expected[name])

    def test_changed_intent(self):
        for field, replacement in [
                ("eligible", [1]), ("domain", {"owners": [0, 1], "claimant": [1, 1]}),
                ("assumptions", ["Only player 1 asks."]),
                ("clauses", {"grant": "The result is in range."})]:
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, f"requirement changed .*{field}"):
                rule = json.loads(RULE)
                rule[field] = replacement
                assess(json.dumps(rule).encode(), OBS)

    def test_reduced_capture(self):
        data = reference()
        del data["applications"]["other_player"]
        with self.assertRaisesRegex(ValueError, "application inventory"):
            assess(RULE, json.dumps(data).encode())
        data = reference()
        data["tools"]["policy"]["options"] = "--mode=flow"
        with self.assertRaisesRegex(ValueError, "policy"):
            assess(RULE, json.dumps(data).encode())

    def test_incomplete_or_stale_evidence(self):
        for field, replacement, reason in [
                ("audit", {"units": 4}, "coverage"), ("status", "timeout", "fields"),
                ("stdout", "", "incomplete transcript"),
                ("stdout", " 0, 1, 1", "unexpected input")]:
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, reason):
                data = reference()
                data["applications"]["baseline"][field] = replacement
                assess(RULE, json.dumps(data).encode())
        for key, reason in [("main.adb", "stale source"), ("silver_io.adb", "changed runtime"),
                            ("main~1.spark", "incomplete evidence")]:
            with self.subTest(file=key), self.assertRaisesRegex(ValueError, reason):
                data = reference()
                files = data["applications"]["baseline"]["sha256"]
                if key.endswith(".spark"):
                    del files[key]
                else:
                    files[key] = "0" * 64
                assess(RULE, json.dumps(data).encode())

    def test_wrong_transcript_cannot_reuse_the_previous_result(self):
        data = reference()
        runs = data["applications"]
        runs["baseline"]["stdout"] = runs["always_refuse"]["stdout"]
        report = assess(RULE, json.dumps(data).encode())["applications"]["baseline"]
        self.assertTrue(report["transcript_changed"])
        self.assertEqual(len(report["checks"]["grant"]["differences"]), 2)

    def test_changed_capture_and_duplicate_fields(self):
        data = reference()
        data["applications"]["comment"]["sha256"]["gnatprove.sarif"] = "1" * 64
        receipt = assess(RULE, json.dumps(data).encode())
        self.assertIn("unchecked", receipt["capture"])
        self.assertEqual(receipt["applications"]["comment"]["changed_artifacts"],
                         ["gnatprove.sarif"])
        with self.assertRaisesRegex(ValueError, "duplicate"):
            assess(RULE, b'{"tools": {}, "tools": {}}')


if __name__ == "__main__":
    unittest.main()
