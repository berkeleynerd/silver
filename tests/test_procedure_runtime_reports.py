"""Audit original procedure-effect reports against independent declaration inventories."""

from __future__ import annotations

from contextlib import contextmanager
import copy
import gzip
import json
from pathlib import Path
import re
import shutil
import tempfile
import unittest

from scripts.check_evidence import EvidenceError, audit_reports, audit_selected_runtime, eligible_procedure_call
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


@contextmanager
def reassigned_advisory(directory: Path, unit: str, message: str, owner: str):
    """Copy original reports and move one warning to the same owner in all three formats."""
    report_name = unit + "~1.spark"
    report = json.loads((directory / report_name).read_bytes())
    warning, = (r for r in report["flow"] if r["message"]["text"] == message)
    names = {int(key): e["name"] for key, e in report["entities"].items()}
    previous = names[warning["entity"]]
    warning["entity"] = next(key for key, name in names.items() if name == owner)

    sarif = json.loads((directory / "gnatprove.sarif").read_bytes())
    location, = (location for result in sarif["runs"][0]["results"]
                 if result["ruleId"] == warning["rule"] and result["message"]["text"] == message
                 for location in result["locations"]
                 if location["physicalLocation"]["artifactLocation"]["uri"] == warning["file"]
                 and location["physicalLocation"]["region"] ==
                 {"startLine": warning["line"], "startColumn": warning["col"]})
    if location["logicalLocations"] != [{"name": previous}]:
        raise AssertionError("original SARIF warning owner disagrees with the SPARK record")
    location["logicalLocations"] = [{"name": owner}]

    summary = (directory / "gnatprove.out").read_text()
    for name, delta in ((previous, -1), (owner, 1)):
        warning_count = (rf"(?m)^(  {re.escape(name)} at [^\n]+?flow analyzed "
                         r"\(\d+ errors, \d+ checks, )(\d+)(?= warnings)")
        summary, count = re.subn(warning_count, lambda m: m[1] + str(int(m[2]) + delta), summary)
        if count != 1:
            raise AssertionError(f"expected one warning count for {name}")

    with tempfile.TemporaryDirectory() as temporary:
        target = Path(temporary)
        for other in directory.glob("*.spark"):
            if other.name != report_name:
                shutil.copyfile(other, target / other.name)
        (target / report_name).write_text(json.dumps(report))
        (target / "gnatprove.sarif").write_text(json.dumps(sarif))
        (target / "gnatprove.out").write_text(summary)
        yield target, report


def mutations():
    """Each mutation has a required policy failure independent of SARIF or totals."""
    single = read_report("single", "main")
    identities = {entity["name"]: int(key) for key, entity in single["entities"].items()}
    aorte = {entry["claim"]["arg"]: i for i, entry in enumerate(single["assumptions"])
             if entry["claim"]["predicate"] == "CLAIM_AORTE"}
    value = copy.deepcopy(single)
    value["assumptions"][aorte[identities["Main"]]]["claim"]["predicate"] = "CLAIM_POST"
    yield "single", "main", "Main postcondition claim", value, "unapproved claim"
    for target in ("Main", "Silver_Arguments.Input_Is_Valid", "Silver_Arguments.Reject"):
        value = copy.deepcopy(single)
        gate = value["assumptions"][aorte[identities["Main.Gate"]]]
        gate["assumptions"].append({"arg": identities[target], "predicate": "CLAIM_POST"})
        yield "single", "main", target + " postcondition assumption", value, "unapproved claim"

    for case, unit, caller, callee in (
            ("single", "main", "Main", "Silver_Arguments.First_Or_Default"),
            ("single", "main", "Main.Uncalled", "Silver_IO.Put_Line"),
            ("single", "main", "Main.Wrapper", "Main.Gate"),
            ("package", "main", "Main", "Silver_Arguments.First_Or_Default"),
            ("package", "main", "Main", "Device.Dispatch"),
            ("package", "device", "Device.Dispatch", "Device.Gate"),
            ("package", "device", "Device.Uncalled", "Silver_IO.Put_Line")):
        for predicate in ("CLAIM_AORTE", "CLAIM_POST"):
            value = read_report(case, unit)
            names = {int(key): entity["name"] for key, entity in value["entities"].items()}
            rule, = (entry for entry in value["assumptions"]
                     if names[entry["claim"]["arg"]] == caller and entry["claim"]["predicate"] == "CLAIM_EFFECTS")
            reference, = (item for item in rule["assumptions"] if names[item["arg"]] == callee)
            assert reference["predicate"] == "CLAIM_EFFECTS"
            reference["predicate"] = predicate
            yield case, unit, f"{caller} effects depending on {callee} {predicate}", value, "effects assumptions"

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

    def test_claim_owners_use_their_own_effects(self):
        options = source_inventory("single")
        runtime = options["application_runtime"]
        # Main's surviving acquisition cannot obtain its own direct rejection
        # from Gate's distinct claim. The original report stays byte-for-byte intact.
        runtime["owner"] += ("Reject",)
        with self.assertRaisesRegex(EvidenceError, "missing Main runtime dependencies"):
            self.audit("single", options)
        options = source_inventory("single")
        direct = options["application_runtime"]["procedures"]
        direct["Echo"] = ("Put_Line",)
        direct["Uncalled"] = ("Put_Line", "Put")
        with self.assertRaisesRegex(EvidenceError, "claim owner's direct operations"):
            self.audit("single", options)

    def test_postcondition_predicates_and_witnesses_follow_runtime_specs(self):
        original = read_report("single", "main")
        dependencies = {original["entities"][f" {reference['arg']}"]["name"]
                        for entry in original["assumptions"] for reference in entry["assumptions"]
                        if reference["predicate"] == "CLAIM_POST"}
        self.assertEqual(dependencies, {"Silver_IO.Put", "Silver_IO.Put_Line", "Silver_Arguments.First_Or_Default"})
        self.assertEqual(self.audit("single")["units"], 5)
        for unit, factory in (("silver_io", native.report), ("silver_arguments", native.argument_report)):
            baseline = factory()
            audit_selected_runtime(unit, baseline)
            for index in range(len(baseline["proof"])):
                for field, wrong in (("how_proved", "flow"), ("how_proved", "trivial"),
                                     ("file", "silver_runtime.ads"), ("file", unit + ".adb")):
                    with self.subTest(unit=unit, witness=index, field=field, value=wrong):
                        checks = list(baseline["proof"])
                        checks[index] = dict(checks[index], **{field: wrong})
                        with self.assertRaisesRegex(EvidenceError, "missing required runtime postcondition"):
                            audit_selected_runtime(unit, dict(baseline, proof=checks))

    def test_procedure_advisories_require_a_callable_callee(self):
        inventory = {"procedures": {"First": (), "Second": ()},
                     "procedure_names": {"device.first", "device.second"},
                     "spelling": {"device.first": "First", "device.second": "Second"}}
        self.assertTrue(eligible_procedure_call("device.second", "First", inventory, package=True))
        for owner, callee in (("device.first", "Second"), ("device.first", "First"),
                              ("device.pure", "First"), ("device", "First")):
            self.assertFalse(eligible_procedure_call(owner, callee, inventory, package=True))
        self.assertTrue(eligible_procedure_call("main", "First", inventory, package=False, imported=True))
        self.assertFalse(eligible_procedure_call("main.local", "First", inventory, package=False, imported=True))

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

    def test_required_runtime_postconditions_survive_consistent_totals_and_sarif(self):
        directory = self.directories["import_only"]
        for unit, callee in (("silver_io", "Silver_IO.Put"), ("silver_io", "Silver_IO.Put_Line"),
                             ("silver_arguments", "Silver_Arguments.First_Or_Default")):
            with self.subTest(callee=callee):
                report_file = directory / (unit + ".spark")
                sarif_file = directory / "gnatprove.sarif"
                summary_file = directory / "gnatprove.out"
                originals = {p: p.read_bytes() for p in (report_file, sarif_file, summary_file)}
                report = json.loads(originals[report_file])
                witness = next(r for r in report["proof"] if r["rule"] == "VC_POSTCONDITION"
                               and report["entities"][f" {r['entity']}"]["name"] == callee)
                sarif = json.loads(originals[sarif_file])
                results = sarif["runs"][0]["results"]
                matches = [r for r in results if r["ruleId"] == witness["rule"] and
                           r["locations"][0]["physicalLocation"]["artifactLocation"]["uri"] == witness["file"]
                           and r["locations"][0]["physicalLocation"]["region"] ==
                           {"startLine": witness["line"], "startColumn": witness["col"]}]
                self.assertEqual(len(matches), 1)
                summary = re.sub(r"(?m)^Functional Contracts .*$", "Functional Contracts 4 . 4 . .",
                                 originals[summary_file].decode())
                summary = re.sub(r"(?m)^Total .*$", "Total 65 19 46 . .", summary)
                try:
                    wrong_spec = "silver_arguments.ads" if unit == "silver_io" else "silver_io.ads"
                    witness["file"] = witness["check_file"] = wrong_spec
                    matches[0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"] = witness["file"]
                    report_file.write_text(json.dumps(report))
                    sarif_file.write_text(json.dumps(sarif))
                    with self.assertRaisesRegex(EvidenceError, "missing required runtime postcondition"):
                        self.audit("import_only")

                    report["proof"].remove(witness)
                    results.remove(matches[0])
                    report_file.write_text(json.dumps(report))
                    sarif_file.write_text(json.dumps(sarif))
                    summary_file.write_text(summary)
                    with self.assertRaisesRegex(EvidenceError, "missing required runtime postcondition"):
                        self.audit("import_only")
                finally:
                    for path, data in originals.items():
                        path.write_bytes(data)

    def test_selecting_runtime_requires_all_four_reports_and_exact_origins(self):
        directory = self.directories["import_only"]
        file = directory / "silver_output_libc.spark"
        original = file.read_bytes()
        file.unlink()
        with self.assertRaisesRegex(EvidenceError, "incomplete selected runtime report set"):
            audit_reports(directory, (RUNTIME_UNITS - {"silver_output_libc"}) | {"main", "device"},
                          {"silver_runtime"}, **source_inventory("import_only"))
        report = json.loads(original)
        imported = next(e for e in report["entities"].values() if e["name"] == "Silver_Output_Libc.Flush")
        imported["sloc"][0]["file"] = "silver_io.ads"
        file.write_text(json.dumps(report))
        with self.assertRaisesRegex(EvidenceError, r"unapproved external assumption dependency Silver_Output_Libc\.Flush"):
            self.audit("import_only")
        file.write_bytes(original)

        file = directory / "silver_io.spark"
        report = json.loads(file.read_bytes())
        imported = next(e for e in report["entities"].values() if e["name"] == "Silver_Output_Libc.Flush")
        imported["sloc"][0]["file"] = "silver_io.ads"
        file.write_text(json.dumps(report))
        with self.assertRaisesRegex(EvidenceError, "unexpected selected runtime declaration"):
            self.audit("import_only")

    def test_runtime_postcondition_sarif_preserves_owner_origin_and_classification(self):
        directory = self.directories["single"]
        path = directory / "gnatprove.sarif"
        original = json.loads(path.read_bytes())
        owners = ("Silver_IO.Put_Line", "Silver_IO.Put", "Silver_Arguments.First_Or_Default")
        for owner in owners:
            for field in ("owner", "uri", "kind", "level", "logical locations", "duplicate"):
                with self.subTest(owner=owner, field=field):
                    sarif = copy.deepcopy(original)
                    results = sarif["runs"][0]["results"]
                    witness, = (r for r in results if r["ruleId"] == "VC_POSTCONDITION"
                                and r["locations"][0].get("logicalLocations") == [{"name": owner}])
                    location = witness["locations"][0]
                    if field == "owner":
                        location["logicalLocations"] = [{"name": next(other for other in owners if other != owner)}]
                    elif field == "uri":
                        artifact = location["physicalLocation"]["artifactLocation"]
                        artifact["uri"] = "other/" + artifact["uri"]
                    elif field == "kind":
                        witness["kind"] = "informational"
                    elif field == "level":
                        witness["level"] = "note"
                    elif field == "logical locations":
                        location["logicalLocations"].append({"name": owner})
                    else:
                        results.append(copy.deepcopy(witness))
                    path.write_text(json.dumps(sarif))
                    with self.assertRaisesRegex(EvidenceError, "required runtime postcondition"):
                        self.audit("single")

    def test_runtime_postcondition_sarif_matches_spark_owner_at_each_source_site(self):
        directory = self.directories["single"]
        path = directory / "silver_io.spark"
        report = json.loads(path.read_bytes())
        first, second = (record for record in report["proof"] if record["rule"] == "VC_POSTCONDITION")
        self.assertNotEqual(first["entity"], second["entity"])
        first["entity"], second["entity"] = second["entity"], first["entity"]
        path.write_text(json.dumps(report))
        with self.assertRaisesRegex(EvidenceError, "required runtime postcondition owner"):
            self.audit("single")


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

    def test_claim_owners_follow_the_original_procedure_source(self):
        source = (PRODUCER / "single/originals/main.adb").read_text()
        original = read_report("single", "main")
        extra_reject = source.replace("   Wrapper;\nend Main;", "   Wrapper;\n   Reject;\nend Main;")
        move_put = source.replace('      Put ("v=" & Integer\'Image (N));\n', '')
        move_put = move_put.replace('      Put_Line ("unused");', '      Put ("v=");\n      Put_Line ("unused");')
        for changed in (extra_reject, move_put):
            self.assertNotEqual(source, changed)
            self.assertFalse(self.accepts(original, kind="procedures-argument", application_source=changed))

    def test_native_runtime_proof_and_claim_predicates(self):
        for kind, factory in (("body", native.report), ("arguments", native.argument_report)):
            baseline = factory()
            self.assertTrue(self.accepts(baseline, kind=kind))
            for index in range(len(baseline["proof"])):
                for field, wrong in (("how_proved", "flow"), ("how_proved", "trivial"),
                                     ("file", "silver_runtime.ads")):
                    with self.subTest(kind=kind, witness=index, field=field, value=wrong):
                        checks = list(baseline["proof"])
                        checks[index] = dict(checks[index], **{field: wrong})
                        self.assertFalse(self.accepts(dict(baseline, proof=checks), kind=kind))
        for operation in ("Silver_Arguments.Input_Is_Valid", "Silver_Arguments.Reject"):
            report = native.main_report()
            reference = next(item for item in report["assumptions"][0]["assumptions"]
                             if report["entities"][f" {item['arg']}"]["name"] == operation)
            self.assertTrue(self.accepts(report, kind="main"))
            reference["predicate"] = "CLAIM_POST"
            self.assertFalse(self.accepts(report, kind="main"))

    def test_copy_back_advisory_requires_a_legal_procedure_caller(self):
        report = native.unused_procedure_output_report()
        for owner, permitted in (("Main.Id", False), ("Main.Set_Value", False), ("Main.Reset", True)):
            with self.subTest(owner=owner):
                report["flow"][-1]["entity"] = next(int(k) for k, item in report["entities"].items()
                                                     if item["name"] == owner)
                self.assertEqual(self.accepts(report, kind="procedures"), permitted)

    def test_private_state_advisory_requires_a_legal_package_caller(self):
        sources, reports, inventory = native.package_report_fixture(local_warnings=True)
        directory = native.PACKAGE_LOCAL_REPORTS / "reports"
        units = {"main", "audit_state"}
        options = dict(application_kind="assigned", application_package=inventory,
                       indexed_main=True, indexed_packages=True)
        self.assertEqual(audit_reports(directory, units, **options)["units"], 2)
        self.assertTrue(self.accepts(reports["audit_state"], kind="package-body", package_sources=sources))
        message = '"Stored" is set by "Reset" but not used after the call'
        for owner in ("Audit_State", "Audit_State.Read", "Audit_State.Reset", "Audit_State.Depend"):
            with self.subTest(owner=owner), reassigned_advisory(directory, "audit_state", message, owner) as changed:
                path, report = changed
                with self.assertRaisesRegex(EvidenceError, "unexpected flow diagnostic"):
                    audit_reports(path, units, **options)
                self.assertFalse(self.accepts(report, kind="package-body", package_sources=sources))
