"""Audit original procedure-effect reports against independent declaration inventories."""

from __future__ import annotations

import copy
import gzip
import json
from pathlib import Path
import tempfile
import unittest

from scripts.check_evidence import EvidenceError, audit_reports
from tests import test_library_reports as native


PRODUCER = native.ROOT / "docs/evidence/procedure-runtime-effects-445-20261204/producer"
CASES = ("single", "package", "overwrites", "import_only")
RUNTIME_UNITS = {"silver_io", "silver_output_libc", "silver_arguments", "silver_runtime"}


def source_inventory(case: str) -> dict:
    # Declaration order, direct original-body uses and transitive outputs are
    # taken from producer/<case>/originals, independently of report contents.
    argument = case in ("single", "package")
    echoes = {"Echo": ("Put", "Put_Line"), "Gate": ("Input_Is_Valid", "Reject"),
              "Uncalled": ("Put_Line",)}
    echo_formals = {"Echo": (("N", "in"),), "Gate": (("At_Entry", "in"),), "Uncalled": ()}
    if case == "single":
        direct = {"Quiet": (), **echoes, "Wrapper": ()}
        formals = {"Quiet": (), **echo_formals, "Wrapper": ()}
        printers = ("Echo", "Gate", "Uncalled", "Wrapper")
    elif case == "overwrites":
        direct, formals, printers = {"Local": ("Put_Line",)}, {"Local": ()}, ("Local",)
    else:
        direct, formals, printers = {}, {}, ()
    options = dict(application_kind="argument" if argument else "static", indexed_main=True,
                   application_procedures={p: () for p in direct}, application_formals=formals,
                   application_runtime={"owner": ("First_Or_Default",) if argument else (),
                                        "procedures": direct, "may_output": printers,
                                        "io_loaded": case != "import_only"})
    if case != "single":
        if case == "package":
            direct, formals = {**echoes, "Dispatch": ()}, {**echo_formals, "Dispatch": ()}
            printers = ("Echo", "Gate", "Uncalled", "Dispatch")
        else:
            direct = {"Echo": ("Put_Line",), "Quiet": (), "Dispatch": ()}
            formals, printers = {p: () for p in direct}, ("Echo", "Dispatch")
        options.update(indexed_packages=True, application_package={
            "name": "Device", "assigned": False, "functions": (), "procedures": {p: () for p in direct},
            "formals": formals, "states": (), "writes": {p: () for p in direct},
            "runtime": {"owner": (), "procedures": direct, "may_output": printers, "io_loaded": True}})
    return options


def read_report(case: str, unit: str) -> dict:
    path = PRODUCER / case / "evidence" / (unit + "~1.spark.gz")
    return json.loads(gzip.decompress(path.read_bytes()))


def mutations():
    """Each mutation has a required policy failure independent of SARIF or totals."""
    for case, unit in (("single", "main"), ("import_only", "device")):
        original = read_report(case, unit)
        index = next(i for i, r in enumerate(original["flow"]) if r["message"]["text"].startswith("subprogram"))
        owner = next(int(k) for k, v in original["entities"].items() if v["name"].endswith(".Echo"))
        for label, updates in (
                ("wrong declaration owner", {"entity": owner}),
                ("wrong declaration spelling", {"message": {"text": 'subprogram "quiet" has no effect'}}),
                ("wrong declaration file", {"file": "device.adb"}),
                ("missing location", {"line": 0}), ("wrong rule", {"rule": "DEAD_CODE"}),
                ("wrong provenance", {"how_proved": "prover"}), ("suppressed", {"suppressed": ""}),
                ("justified", {"justif_msg": ""})):
            value = copy.deepcopy(original)
            value["flow"][index].update(updates)
            yield case, unit, label, value, "unexpected flow diagnostic|suppressed or justified"

    for case, unit, owner, callee, ghost in (
            ("single", "main", "Main.Echo", "Put", "Written_Bytes"),
            ("package", "device", "Device.Echo", "Put", "Written_Bytes"),
            ("overwrites", "main", "Main", "Local", "Written_Bytes"),
            ("overwrites", "main", "Main", "Dispatch", "Written_Bytes"),
            ("overwrites", "device", "Device.Dispatch", "Echo", "Written_Bytes"),
            ("import_only", "main", "Main", "Dispatch", "silver_io.written_bytes")):
        original = read_report(case, unit)
        message = f'"{ghost}" is set by "{callee}" but not used after the call'
        index = next(i for i, r in enumerate(original["flow"]) if r["message"]["text"] == message)
        wrong_owner = next((int(k) for k, v in original["entities"].items()
                            if v["name"].endswith(".Quiet")), 999)
        # A declaration elsewhere in the unit cannot justify Main's direct Put;
        # a function, package root or effect-free routine cannot produce output.
        if owner.endswith(".Echo"):
            wrong_owner = next(int(k) for k, v in original["entities"].items()
                               if v["name"] == ("Device" if unit == "device" else "Main"))
        other_ghost = "Written_Bytes" if ghost.startswith("silver_io.") else "silver_io.written_bytes"
        for label, updates in (
                ("wrong ghost case", {"message": {"text": message.replace(ghost, ghost.upper())}}),
                ("wrong ghost qualification", {"message": {"text": message.replace(ghost, other_ghost)}}),
                ("unknown global", {"message": {"text": message.replace(ghost, "File_System")}}),
                ("undeclared callee", {"message": {"text": message.replace(f'"{callee}"', '"Bogus"')}}),
                ("callee case", {"message": {"text": message.replace(f'"{callee}"', f'"{callee.lower()}"')}}),
                ("effect-free callee", {"message": {"text": message.replace(f'"{callee}"', '"Quiet"')}}),
                ("wrong caller", {"entity": wrong_owner}), ("wrong unit", {"file": "device.ads"}),
                ("wrong provenance", {"how_proved": "trivial"}), ("suppressed", {"suppressed": ""})):
            value = copy.deepcopy(original)
            value["flow"][index].update(updates)
            yield case, unit, label, value, "unexpected flow diagnostic|suppressed or justified"

    package = read_report("package", "device")
    for field, item in (("file", "device.ads"), ("entity", 1), ("check_tree", {"x": 1}),
                        ("suppressed", "waived"), ("how_proved", "prover"), ("col", 0)):
        value = copy.deepcopy(package)
        value["warn_error"][0][field] = item
        yield "package", "device", "package Image " + field, value, "unexpected Image advisory"
    value = copy.deepcopy(package)
    value["proof"][0]["severity"] = "medium"
    yield "package", "device", "undischarged package VC", value, "expected a proved application"
    value = copy.deepcopy(package)
    value["warn_error"][0]["rule"] = "array-initialization"
    yield "package", "device", "package array advisory", value, "unexpected package warning"
    key = next(k for k, entity in package["entities"].items() if entity["name"] == "Device.Uncalled")
    value = copy.deepcopy(package)
    del value["spark"][key]
    yield "package", "device", "unused body missing coverage", value, "application coverage"
    value = copy.deepcopy(package)
    del value["entities"][key]
    del value["spark"][key]
    yield "package", "device", "unused body missing entirely", value, "missing or duplicate source procedure"

    main = read_report("package", "main")
    for entity in ("Silver_Arguments.Input_Is_Valid", "Silver_Arguments.Reject", "Silver_IO.Put"):
        value = copy.deepcopy(main)
        value["entities"][" 999"] = next(v for v in package["entities"].values() if v["name"] == entity)
        yield "package", "main", "foreign runtime use " + entity, value, "unexpected entities"
    value = copy.deepcopy(main)
    imported = next(v for v in value["entities"].values() if v["name"] == "Device.Dispatch")
    imported["sloc"][0]["column"] = 0
    yield "package", "main", "invalid imported declaration location", value, "unexpected entity declaration"


class ProcedureRuntimeEvidenceTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.directories = {}
        for case in CASES:
            destination = Path(temporary.name) / case
            destination.mkdir()
            originals = PRODUCER / case / "evidence"
            for template in ("*.spark.gz", "gnatprove.out.gz", "gnatprove.sarif.gz"):
                for file in originals.glob(template):
                    (destination / file.stem).write_bytes(gzip.decompress(file.read_bytes()))
            self.directories[case] = destination

    def audit(self, case, options=None):
        return audit_reports(self.directories[case],
                             RUNTIME_UNITS | ({"main"} if case == "single" else {"main", "device"}),
                             {"silver_output_libc", "silver_runtime"}, **(options or source_inventory(case)))

    def test_complete_original_producer_reports(self):
        for case in CASES:
            with self.subTest(case=case):
                stats = self.audit(case)
                self.assertEqual(stats["units"], 5 if case == "single" else 6)
                self.assertEqual(stats["flow_checks"] + stats["proof_checks"],
                                 67 if case in ("single", "package") else 66)

    def test_mutated_application_records_fail_the_unit_policy(self):
        for case, unit, label, value, message in mutations():
            with self.subTest(case=case, unit=unit, mutation=label):
                file = self.directories[case] / (unit + "~1.spark")
                original = file.read_bytes()
                try:
                    file.write_text(json.dumps(value))
                    with self.assertRaisesRegex(EvidenceError, message):
                        self.audit(case)
                finally:
                    file.write_bytes(original)

    def test_transitive_output_and_loaded_spec_come_from_source(self):
        for case in ("overwrites", "import_only"):
            with self.subTest(case=case):
                options = source_inventory(case)
                options["application_package"]["runtime"]["may_output"] = ("Echo",)
                with self.assertRaisesRegex(EvidenceError, "unexpected flow diagnostic"):
                    self.audit(case, options)
                options = source_inventory(case)
                options["application_runtime"]["io_loaded"] = case == "import_only"
                with self.assertRaises(EvidenceError):
                    self.audit(case, options)
        options = source_inventory("single")
        options["application_runtime"]["procedures"]["Quiet"] = ("put_line",)
        with self.assertRaisesRegex(EvidenceError, "invalid direct runtime operations"):
            self.audit("single", options)

    def test_missing_range_check_and_sarif_suppression(self):
        directory = self.directories["package"]
        file = directory / "device~1.spark"
        original = file.read_bytes()
        value = json.loads(original)
        value["proof"] = []
        file.write_text(json.dumps(value))
        with self.assertRaisesRegex(EvidenceError, "SARIF and SPARK diagnostic coverage disagree"):
            self.audit("package")
        file.write_bytes(original)
        file = directory / "gnatprove.sarif"
        value = json.loads(file.read_bytes())
        advisory = next(r for r in value["runs"][0]["results"] if r["ruleId"] == "imprecise-image")
        advisory["suppressions"] = [{"kind": "inSource"}]
        file.write_text(json.dumps(value))
        with self.assertRaisesRegex(EvidenceError, "suppressed SARIF diagnostic"):
            self.audit("package")


class ProcedureRuntimeNativeReportTests(unittest.TestCase):
    setUpClass = classmethod(native.LibraryReportTests.setUpClass.__func__)
    tearDownClass = classmethod(native.LibraryReportTests.tearDownClass.__func__)
    accepts = native.LibraryReportTests.accepts

    def accepted(self, case, unit, value):
        sources = PRODUCER / case / "originals"
        if case == "single":
            return self.accepts(value, kind="procedures-argument",
                                application_source=(sources / "main.adb").read_text())
        return self.accepts(value, kind="package-main" if unit == "main" else "package-body",
                            package_sources=tuple((sources / filename).read_text()
                                                  for filename in ("device.ads", "device.adb", "main.adb")))

    def test_original_application_reports_and_policy_mutations(self):
        for case in CASES:
            for unit in (("main",) if case == "single" else ("main", "device")):
                with self.subTest(case=case, unit=unit):
                    self.assertTrue(self.accepted(case, unit, read_report(case, unit)))
        for case, unit, label, value, _ in mutations():
            with self.subTest(case=case, unit=unit, mutation=label):
                self.assertFalse(self.accepted(case, unit, value))
