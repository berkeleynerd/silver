"""Mutation controls for independent checks of the clock-worker producer."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from scripts.check_evidence import EvidenceError, audit_reports
from tests import mailbox_fixtures, periodic_fixtures as fixtures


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

    def test_mailbox_reports(self):
        for order in mailbox_fixtures.ORDERS:
            path = self.root / order
            path.mkdir()
            self.sources, self.reports = mailbox_fixtures.replay(order, path)
            self.assertEqual(self.audit(), mailbox_fixtures.RECORDS[order]["summary"])
            for label, report in mailbox_fixtures.invalid_reports(order):
                with self.subTest(order=order, label=label):
                    (self.reports / "protected_example~1.spark").write_text(json.dumps(report))
                    with self.assertRaises(EvidenceError):
                        self.audit()

    def test_mailbox_check_ids(self):
        for order in mailbox_fixtures.ORDERS:
            path = self.root / order
            path.mkdir()
            self.sources, self.reports = mailbox_fixtures.replay(order, path)
            # In each package the entry check has ID zero. The two worker
            # work orders then occupy disjoint blocks in declaration order.
            ceiling, addition = (8, 1) if order == "producer" else (1, 3)
            for name, original, alias in (("consumerTK", ceiling + 1, ceiling),
                                          ("producerTK", addition, ceiling),
                                          ("gateT__take", 0, ceiling)):
                with self.subTest(order=order, name=name):
                    work = self.reports / f"protected_example__{name}.gnat-json"
                    data = work.read_bytes()
                    old = f"GP_Check:{original}:".encode()
                    self.assertEqual(data.count(old), 1)
                    work.write_bytes(data.replace(old, f"GP_Check:{alias}:".encode()))
                    try:
                        with self.assertRaisesRegex(EvidenceError, "duplicate Why check ID"):
                            self.audit()
                    finally:
                        work.write_bytes(data)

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

    def test_expression_start_is_distinct_from_operator(self):
        self.load("guarded-late")
        path = self.reports / "protected_example__producerTK.gnat-json"
        # Both subtractions start on line 17. Their operators are on 18.
        raw = path.read_bytes()
        marker = b'["protected_example.adb", 17],["W_LABEL"'
        self.assertIn(marker, raw)
        path.write_bytes(raw.replace(marker, marker.replace(b"17", b"16")))
        with self.assertRaisesRegex(EvidenceError, "wrong periodic expression start"):
            self.audit()

    def test_worker_why(self):
        self.load()
        path = self.reports / "protected_example__producerTK.gnat-json"
        original = path.read_bytes()
        for old, new in ((b"GP_Check:0:", b"GP_Check:01:"),
                         (b"VC_RANGE_CHECK", b"VC_OVERFLOW_CHECK"),
                         (b"protected_example.adb:12:65", b"protected_example.adb:12:64"),
                         (b"__clock___program_fun", b"__other___program_fun")):
            with self.subTest(old=old):
                self.assertIn(old, original)
                path.write_bytes(original.replace(old, new))
                with self.assertRaises(EvidenceError):
                    self.audit()
