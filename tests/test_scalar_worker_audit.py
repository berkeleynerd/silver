"""Independently audit the scalar worker against the original text and producer output."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from scripts.check_evidence import EvidenceError, audit_reports, static_task_ali, static_task_inventory
from tests import scalar_worker_fixtures as fixtures


class ScalarWorkerAudit(unittest.TestCase):
    def load(self, case):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.sources, self.reports = fixtures.replay(case, Path(directory.name))

    def audit(self):
        return audit_reports(self.reports, {"main", "protected_example", "silver_io", "silver_arguments",
                                            "silver_output_libc", "silver_runtime"},
                             {"silver_output_libc", "silver_runtime"}, static_task_sources=self.sources)

    def test_producer(self):
        for case, record in fixtures.RECORDS.items():
            self.load(case)
            with self.subTest(case=case):
                self.assertEqual(self.audit(), record["summary"])
                self.assertEqual(record["summary"]["flow_checks"], 23)
                self.assertEqual(record["summary"]["proof_checks"], 52)
                self.assertEqual(record["summary"]["termination_checks"], 1)
                self.assertEqual(record["summary"]["initialization_checks"], 3)

    def test_proof_and_flow(self):
        for case in fixtures.RECORDS:
            self.load(case)
            for label, report in fixtures.invalid_reports(case):
                with self.subTest(case=case, label=label):
                    (self.reports / "protected_example~1.spark").write_text(json.dumps(report))
                    with self.assertRaises(EvidenceError):
                        self.audit()

    def test_ali(self):
        for case in fixtures.RECORDS:
            self.load(case)
            inventory = static_task_inventory(self.sources)
            for valid, label, raw in fixtures.ali_controls(case):
                with self.subTest(case=case, label=label):
                    for folder in (self.reports, self.reports / "phase1"):
                        (folder / "protected_example~1.ali").write_bytes(raw)
                    if valid:
                        static_task_ali(self.reports, inventory)
                    else:
                        with self.assertRaises(EvidenceError):
                            static_task_ali(self.reports, inventory)

    def test_ordered_calls_and_private_values(self):
        self.load("feeder")
        path = self.reports / "protected_example__workerTK.gnat-json"
        original = path.read_bytes()
        for old, new in ((b"__take___program_fun", b"__claim___program_fun"),
                         (b"__decode___program_fun", b"__other___program_fun"),
                         (b"__claim___program_fun", b"__take___program_fun"),
                         (b"__workerTK__candidate", b"__workerTK__request"),
                         (b"__workerTK__request", b"__workerTK__candidate"),
                         (b'["protected_example.adb", 49]', b'["protected_example.adb", 50]')):
            with self.subTest(old=old):
                self.assertIn(old, original)
                path.write_bytes(original.replace(old, new))
                with self.assertRaises(EvidenceError):
                    self.audit()

    def test_input_advisories_require_original_name_site_and_rule(self):
        self.load("unused")
        path = self.reports / (fixtures.PACKAGE + ".spark")
        original = path.read_bytes()
        for field, value in (("col", 25), ("line", 12), ("entity", 4),
                             ("rule", "UNUSED_INITIAL_VALUE"),
                             ("message", {"text": 'unused variable "player"'})):
            report = json.loads(original)
            warning, = (row for row in report["flow"] if row["message"]["text"] == 'unused variable "Player"')
            warning[field] = value
            path.write_text(json.dumps(report))
            with self.subTest(field=field), self.assertRaisesRegex(EvidenceError, "invalid static task action advisory"):
                self.audit()

    def test_missing_flow_in_sarif(self):
        self.load("worker")
        path = self.reports / "gnatprove.sarif"
        data = json.loads(path.read_bytes())
        results = data["runs"][0]["results"]
        witness, = (row for row in results if 'initialization of "Request" proved' in row["message"]["text"])
        results.remove(witness)
        path.write_text(json.dumps(data))
        with self.assertRaises(EvidenceError):
            self.audit()
