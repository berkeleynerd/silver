"""Mutation controls for independent checks of the clock-worker producer."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from scripts.check_evidence import EvidenceError, audit_reports
from tests import periodic_fixtures as fixtures


class PeriodicAudit(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)

    def load(self, case="guarded"):
        path = self.root / case
        path.mkdir()
        self.sources, self.reports = fixtures.replay(case, path)

    def audit(self):
        return audit_reports(self.reports,
                             {"main", self.sources[1].stem, "silver_io", "silver_arguments",
                              "silver_output_libc", "silver_runtime"},
                             {"silver_output_libc", "silver_runtime"}, static_task_sources=self.sources)

    def test_genuine_reports(self):
        for case in fixtures.ACCEPTED:
            with self.subTest(case=case):
                self.load(case)
                self.assertEqual(self.audit(), fixtures.RECORDS[case]["summary"])

    def test_invalid_worker_policy(self):
        self.load()
        for label, data in fixtures.invalid_reports():
            with self.subTest(label=label):
                (self.reports / "protected_example~1.spark").write_text(json.dumps(data))
                with self.assertRaises(EvidenceError):
                    self.audit()

    def test_invalid_periodic_ali(self):
        self.load()
        for label, raw in fixtures.invalid_ali():
            with self.subTest(label=label):
                for folder in (self.reports, self.reports / "phase1"):
                    (folder / "protected_example~1.ali").write_bytes(raw)
                with self.assertRaises(EvidenceError):
                    self.audit()

    def test_worker_why(self):
        self.load()
        path = self.reports / "protected_example__producerTK.gnat-json"
        original = path.read_bytes()
        for old, new in ((b"VC_RANGE_CHECK", b"VC_OVERFLOW_CHECK"),
                         (b"protected_example.adb:12:65", b"protected_example.adb:12:64"),
                         (b"__clock___program_fun", b"__other___program_fun")):
            with self.subTest(old=old):
                self.assertIn(old, original)
                path.write_bytes(original.replace(old, new, 1))
                with self.assertRaises(EvidenceError):
                    self.audit()
