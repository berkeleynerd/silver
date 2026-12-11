"""Exact operator-association advisories never count as safety evidence."""
from __future__ import annotations

import copy
import unittest

from scripts.check_evidence import EvidenceError, OPERATOR_REASSOCIATION_ADVISORY_TEXT
from tests import test_evidence as evidence
from tests import test_image_reports as image
from tests import test_library_reports as native


def advisory() -> dict:
    return dict(image.advisory(), rule="operator-reassociation",
                message={"text": OPERATOR_REASSOCIATION_ADVISORY_TEXT})


class NativeOperatorReportTests(image.NativeImageReportTests):
    advisory = staticmethod(advisory)
    advisory_texts = (OPERATOR_REASSOCIATION_ADVISORY_TEXT,)

    def test_package_advisory_binds_its_owned_implementation(self) -> None:
        sources, reports, _ = native.package_report_fixture()
        for unit, kind in (("main", "package-main"), ("audit_state", "package-body")):
            data = copy.deepcopy(reports[unit])
            note = dict(advisory(), file=unit + ".adb")
            data["warn_error"] = [note, copy.deepcopy(note)]
            with self.subTest(unit=unit):
                self.assertTrue(self.accepts(data, kind=kind, package_sources=sources))
                for filename in (unit + ".ads", "other.adb", "./" + unit + ".adb",
                                 "main.adb" if unit != "main" else "audit_state.adb"):
                    data["warn_error"] = [dict(note, file=filename)]
                    self.assertFalse(self.accepts(data, kind=kind, package_sources=sources))
                for section in ("flow", "proof"):
                    bad = copy.deepcopy(reports[unit])
                    bad[section].append(note)
                    self.assertFalse(self.accepts(bad, kind=kind, package_sources=sources))

    def test_package_policy_does_not_accept_other_advisories(self) -> None:
        sources, reports, _ = native.package_report_fixture()
        for make, filename, expected in (
                (image.advisory, "audit_state.adb", True),
                (image.advisory, "audit_state.ads", False),
                (image.array_advisory, "audit_state.adb", False)):
            data = copy.deepcopy(reports["audit_state"])
            data["warn_error"] = [dict(make(), file=filename)]
            with self.subTest(rule=data["warn_error"][0]["rule"], filename=filename):
                self.assertEqual(self.accepts(data, kind="package-body", package_sources=sources), expected)
        for rule, message in (("operator-reassociation", image.IMAGE_ADVISORY_TEXT),
                              ("imprecise-image", OPERATOR_REASSOCIATION_ADVISORY_TEXT)):
            data = copy.deepcopy(reports["audit_state"])
            data["warn_error"] = [dict(advisory(), file="audit_state.adb", rule=rule,
                                       message={"text": message})]
            self.assertFalse(self.accepts(data, kind="package-body", package_sources=sources))


class OperatorEvidenceTests(image.ImageEvidenceTests):
    advisory = staticmethod(advisory)
    advisory_texts = (OPERATOR_REASSOCIATION_ADVISORY_TEXT,)
    counter = "operator_reassociation_advisories"


class PackageOperatorEvidenceTests(unittest.TestCase):
    setUp = evidence.PackageReportEvidenceTests.setUp
    audit = evidence.PackageReportEvidenceTests.audit

    def test_package_advisory_count_is_separate_from_required_evidence(self) -> None:
        baseline = self.audit()
        for unit in ("main", "audit_state"):
            self.reports[unit]["warn_error"] = [dict(advisory(), file=unit + ".adb")] * 2
        result = self.audit()
        self.assertEqual(result["operator_reassociation_advisories"], 4)
        for key in ("flow_checks", "proof_checks", "termination_checks", "initialization_checks"):
            self.assertEqual(result[key], baseline[key])
        self.reports["audit_state"]["flow"] = [
            record for record in self.reports["audit_state"]["flow"]
            if record["rule"] != "SUBPROGRAM_TERMINATION"]
        with self.assertRaisesRegex(EvidenceError, "missing source function termination"):
            self.audit()

    def test_package_advisory_identity_and_placement_are_exact(self) -> None:
        original = copy.deepcopy(self.reports)
        for unit in ("main", "audit_state"):
            note = dict(advisory(), file=unit + ".adb")
            for change in ({"file": unit + ".ads"}, {"file": "other.adb"},
                           {"message": {"text": OPERATOR_REASSOCIATION_ADVISORY_TEXT + " "}},
                           {"rule": "VC_OVERFLOW_CHECK"}, {"severity": "info"},
                           {"suppressed": "source justification"}, {"how_proved": "prover"},
                           {"entity": 1}):
                self.reports = copy.deepcopy(original)
                self.reports[unit]["warn_error"] = [dict(note, **change)]
                with self.subTest(unit=unit, change=change), self.assertRaises(EvidenceError):
                    self.audit()
            for section in ("flow", "proof"):
                self.reports = copy.deepcopy(original)
                self.reports[unit][section].append(note)
                with self.subTest(unit=unit, section=section), self.assertRaises(EvidenceError):
                    self.audit()


if __name__ == "__main__":
    unittest.main()
