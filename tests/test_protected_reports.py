"""Audit the original protected-call controls and their source-bound witnesses."""
import copy
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from scripts.check_evidence import EvidenceError, audit_reports
from scripts.platforms import alire_command, native_layout, tool_environment

FIXTURE = Path(__file__).resolve().parents[1] / "docs/evidence/protected-call-reports-511-20261211"
CASES = json.loads((FIXTURE / "cases.json").read_text())
UNITS = {"main", "protected_example", "silver_io", "silver_arguments", "silver_output_libc", "silver_runtime"}
IMPORTS = {"silver_output_libc", "silver_runtime"}
CEILING = "VC_CEILING_PRIORITY_PROTOCOL"


def blob(digest):
    value = gzip.decompress((FIXTURE / "blobs" / (digest + ".gz")).read_bytes())
    if hashlib.sha256(value).hexdigest() != digest:
        raise ValueError(f"corrupt protected fixture {digest}")
    return value


def source_inventory(case):
    sources = {p: blob(d).decode("ascii").expandtabs().splitlines()
               for p, d in CASES[case]["sources"].items()}
    package = CASES[case].get("package_name", "Protected_Example")
    object_name = CASES[case].get("protected_name", "Counter")
    singleton = package + "." + object_name
    step = "Increment" if case == "production_same_name" else "Step"
    procedures = {step: (), "Snapshot": ("Result",)}
    if case in ("production_chain", "production_dead_chain"):
        procedures["Later"] = ()
    formals = {name: () for name in procedures}
    formals["Snapshot"] = (("Result", "out"),)
    spec, body, main = (sources[name] for name in (package.lower() + ".ads", package.lower() + ".adb", "main.adb"))

    def spec_site(needle, nth=0):
        return [(n, line.index(needle) + 1) for n, line in enumerate(spec, 1) if needle in line][nth]

    declarations = {
        "Main": next((n, line.index("Main") + 1) for n, line in enumerate(main, 1)
                     if re.search(r"procedure\s+Main\s+is", line)),
        package: spec_site(package), singleton: spec_site(object_name),
        singleton + ".Read": spec_site("Read"), singleton + ".Increment": spec_site("Increment"),
        package + "." + step: spec_site(step, int(step == "Increment")),
        package + ".Snapshot": spec_site("Snapshot"),
    }
    calls = {package + "." + step: (singleton + ".Increment",), package + ".Snapshot": (singleton + ".Read",)}
    if "Later" in procedures:
        declarations[package + ".Later"] = spec_site("Later")
        calls[package + ".Later"] = (package + "." + step,)
    names = {singleton + ".Read", singleton + ".Increment", *(package + "." + proc for proc in procedures)}
    ordinary_functions = ()
    if any("function Seed" in line for line in spec):
        ordinary_functions = ("Seed",)
        name = package + ".Seed"
        formals["Seed"] = ()
        declarations[name] = spec_site("Seed")
        calls[name] = ()
        names.add(name)
    calls["Main"] = tuple(sorted(name for name in names if name in "\n".join(main)))
    bounds = {}
    for name in ("Increment", "Read"):
        first = next((n, 1) for n, line in enumerate(body, 1)
                     if line.lstrip().startswith(("procedure " + name, "function " + name)))
        after = next((n, len(line) + 1) for n, line in enumerate(body, 1) if "end " + name + ";" in line)
        bounds[singleton + "." + name] = (first, after)
    initializer = next((n, line.rindex("0") + 1) for n, line in enumerate(spec, 1) if ":=" in line)
    end_line, end_column = spec_site("end " + object_name + ";")
    protected_outputs = ("Seen",) if case == "integrated_protected_out" else ()
    output_sites = {package + ".Snapshot.Result": spec_site("Result")}
    output_sites.update({singleton + ".Increment." + name: spec_site(name) for name in protected_outputs})
    return dict(application_kind="assigned", indexed_main=True, indexed_packages=True,
                application_package=dict(name=package, assigned=True, functions=ordinary_functions, procedures=procedures,
                    formals=formals, states=(), writes={n: () for n in procedures},
                    runtime=dict(owner=(), procedures={n: () for n in procedures}, may_output=(), io_loaded=False),
                    protected=dict(name=object_name, functions=("Read",), procedures={"Increment": protected_outputs},
                        formals={"Read": (), "Increment": tuple((name, "out") for name in protected_outputs)},
                        states=("Value",), declarations=declarations, output_sites=output_sites,
                        specification_after=(end_line, end_column + len("end " + object_name)),
                        calls=calls, bodies=bounds, integer_initializer_sites=(initializer,))),
                application_runtime=dict(owner=("Put_Line",), procedures={}, may_output=(), io_loaded=True))


class ProtectedReports(unittest.TestCase):
    report_cases = tuple(CASES)

    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)

    def reports(self, case):
        path = Path(self.directory.name) / case
        for filename, digest in CASES[case]["reports"].items():
            file = path / filename
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(blob(digest))
        return path

    def audit(self, path):
        inventory = source_inventory(path.name)
        units = UNITS - {"protected_example"} | {inventory["application_package"]["name"].lower()}
        return audit_reports(path, units, IMPORTS, **inventory)

    def assert_policy_rejects(self, path, diagnostic, native):
        with self.assertRaisesRegex(EvidenceError, diagnostic):
            ProtectedReports.audit(self, path)

    def replace_ali_row(self, path, unit, original, replacement):
        for directory in (path, path / "phase1"):
            ali = directory / (unit + "~1.ali")
            data = ali.read_bytes()
            self.assertEqual(data.count(original), 1)
            ali.write_bytes(data.replace(original, replacement))

    def test_all_original_report_sets(self):
        for name in self.report_cases:
            with self.subTest(name=name):
                self.assertEqual(self.audit(self.reports(name))["units"], 6)

    def test_populated_main_work_orders_with_and_without_a_ceiling(self):
        for name, expected in (("admitted_other_checks", 0), ("admitted_ceiling_other_checks", 1)):
            with self.subTest(case=name):
                path = self.reports(name)
                self.assertTrue((path / "main.gnat-json").is_file())
                report = json.loads((path / "main~1.spark").read_text())
                self.assertCountEqual([r["rule"] for r in report["proof"]],
                                      ["VC_OVERFLOW_CHECK", "VC_DIVISION_CHECK"] + [CEILING] * expected)
                self.assertEqual(self.audit(path)["units"], 6)
                # The independent auditor compares the emitted SPARK records
                # with SARIF and the separate coverage summary from this run.
                for missing in ("VC_OVERFLOW_CHECK", "VC_DIVISION_CHECK"):
                    with self.subTest(missing=missing):
                        changed = dict(report, proof=[r for r in report["proof"] if r["rule"] != missing])
                        (path / "main~1.spark").write_text(json.dumps(changed))
                        with self.assertRaisesRegex(EvidenceError, "coverage disagree|check totals disagree"):
                            ProtectedReports.audit(self, path)

    def test_missing_ceiling_with_consistent_sarif_and_summary(self):
        path = self.reports("getter")
        spark_path = path / "main~1.spark"
        spark = json.loads(spark_path.read_text())
        self.assertEqual([r["rule"] for r in spark["proof"]], [CEILING])
        spark["proof"] = []
        spark_path.write_text(json.dumps(spark))
        sarif_path = path / "gnatprove.sarif"
        sarif = json.loads(sarif_path.read_text())
        run = sarif["runs"][0]
        run["results"] = [r for r in run["results"] if r["ruleId"] != CEILING]
        self.assertEqual(run["invocations"][0]["exitCode"], 0)
        sarif_path.write_text(json.dumps(sarif))
        original = (path / "gnatprove.out").read_text()
        legitimate_zero = blob(CASES["unused"]["reports"]["gnatprove.out"]).decode()
        for label in ("Concurrency", "Total"):
            pattern = rf"^{label} +[ .0-9].*$"
            original = re.sub(pattern, re.search(pattern, legitimate_zero, re.M)[0], original, count=1, flags=re.M)
        (path / "gnatprove.out").write_text(original)
        with self.assertRaisesRegex(EvidenceError, "missing or duplicate protected ceiling"):
            self.audit(path)

    def test_unexpected_duplicate_and_corrupt_ceiling(self):
        for case, change in [("getter", "duplicate"), ("unused", "unexpected"), ("getter", "message"),
                ("getter", "entity"), ("getter", "file"), ("getter", "line"), ("getter", "col"),
                ("getter", "how_proved"), ("getter", "severity"), ("getter", "unproved_status"),
                ("getter", "suppressed")]:
            with self.subTest(change=change):
                path = self.reports(case)
                report = json.loads((path / "main~1.spark").read_text())
                record = json.loads(blob(CASES["getter"]["reports"]["main~1.spark"]))["proof"][0]
                if change in ("duplicate", "unexpected"):
                    report["proof"].append(record)
                else:
                    record[change] = {"message": {"text": 'ceiling priority protocol is respected for "Other.Counter"'},
                        "entity": 2, "file": "protected_example.ads", "line": 3, "col": 12,
                        "how_proved": "flow", "severity": "high", "unproved_status": {"status": "unproved"},
                        "suppressed": ""}[change]
                    report["proof"] = [record]
                (path / "main~1.spark").write_text(json.dumps(report))
                with self.assertRaises(EvidenceError):
                    self.audit(path)

    def test_package_proof_cannot_contain_a_ceiling_witness(self):
        path = self.reports("getter")
        with_main = json.loads((path / "main~1.spark").read_text())
        record, = with_main["proof"]
        self.assertEqual(record["rule"], CEILING)
        spark = path / "protected_example~1.spark"
        report = json.loads(spark.read_text())
        entity, = (int(key) for key, value in report["entities"].items()
                   if value["name"] == "Protected_Example")
        record.update(entity=entity, file="protected_example.adb", line=1, col=14)
        report["proof"].append(record)
        spark.write_text(json.dumps(report))
        self.assert_policy_rejects(path, "unexpected protected ceiling witness", ["REQUIRED", "TRUE", "FALSE"])

    def test_ceiling_witness_cannot_have_justification_fields(self):
        for field, value in (("justification", "reason"), ("justified", False),
                             ("annot_kind", "False_Positive"), ("justif_msg", "reason")):
            with self.subTest(field=field):
                path = self.reports("getter")
                spark = path / "main~1.spark"
                report = json.loads(spark.read_text())
                record, = report["proof"]
                self.assertEqual(record["rule"], CEILING)
                self.assertNotIn(field, record)
                record[field] = value
                spark.write_text(json.dumps(report))
                self.assert_policy_rejects(path, "suppressed or justified safety check", ["REQUIRED", "FALSE", "TRUE"])

    def test_ceiling_message_uses_ada_name_casing(self):
        prefix = 'ceiling priority protocol is respected for "'
        cases = [(prefix + name + '"', True) for name in
                 ("protected_example.counter", "PROTECTED_EXAMPLE.COUNTER", "pRoTeCtEd_ExAmPlE.CoUnTeR")]
        cases += [(prefix.capitalize() + 'Protected_Example.Counter"', False),
                  (prefix + 'Protected_ExampleCounter"', False),
                  (prefix + 'Other.Counter"', False)]
        for message, accepted in cases:
            with self.subTest(message=message):
                path = self.reports("getter")
                spark = path / "main~1.spark"
                report = json.loads(spark.read_text())
                report["proof"][0]["message"] = {"text": message}
                spark.write_text(json.dumps(report))
                sarif_path = path / "gnatprove.sarif"
                sarif = json.loads(sarif_path.read_text())
                for result in sarif["runs"][0]["results"]:
                    if result["ruleId"] == CEILING:
                        result["message"] = {"text": message}
                sarif_path.write_text(json.dumps(sarif))
                if accepted:
                    self.assertEqual(self.audit(path)["units"], 6)
                else:
                    with self.assertRaisesRegex(EvidenceError, "unexpected protected ceiling witness"):
                        self.audit(path)

    def test_owner_coverage_termination_and_initialization(self):
        for change in ("missing_object", "duplicate_object", "missing_unused_action", "alias",
                       "termination", "initialization", "wrong_numeric_owner", "ordinary_owner",
                       "package_owner", "unresolved_flow"):
            with self.subTest(change=change):
                path = self.reports("production_same_name" if change == "alias" else "unused")
                file = path / "protected_example~1.spark"
                report = json.loads(file.read_text())
                entities = report["entities"]
                ids = {entity["name"]: key for key, entity in entities.items()}
                prefix = "Protected_Example."
                root, op, get = (ids[prefix + name] for name in ("Counter", "Counter.Increment", "Counter.Read"))
                if change in ("missing_object", "missing_unused_action"):
                    k = root if change == "missing_object" else op
                    del report["spark"][k]
                    del entities[k]
                elif change == "duplicate_object":
                    entities[" 99"] = copy.deepcopy(entities[root])
                    report["spark"][" 99"] = "all"
                elif change == "alias":
                    wrapper = int(ids[prefix + "Increment"])
                    claim = next(c for c in report["assumptions"] if c["claim"]["arg"] == wrapper)
                    claim["assumptions"][0]["arg"] = wrapper
                elif change in ("wrong_numeric_owner", "ordinary_owner", "package_owner"):
                    report["proof"][0]["entity"] = int({"wrong_numeric_owner": get,
                        "ordinary_owner": ids[prefix + "Step"], "package_owner": ids["Protected_Example"]}[change])
                elif change == "unresolved_flow":
                    failed = copy.deepcopy(report["flow"][0])
                    failed.update(rule="CONCURRENT_ACCESS", severity="high")
                    report["flow"].append(failed)
                else:
                    rule = "SUBPROGRAM_TERMINATION" if change == "termination" else "UNINITIALIZED"
                    report["flow"] = [x for x in report["flow"] if x["rule"] != rule]
                file.write_text(json.dumps(report))
                with self.assertRaises(EvidenceError):
                    self.audit(path)

    def test_unit_root_cannot_replace_an_operation_dependency(self):
        for case, unit, owner, target, root in (
            ("unused", "protected_example", "Protected_Example.Step",
             "Protected_Example.Counter.Increment", "Protected_Example"),
            ("getter", "main", "Main", "Protected_Example.Counter.Read", "Main"),
        ):
            with self.subTest(unit=unit):
                path = self.reports(case)
                file = path / (unit + "~1.spark")
                report = json.loads(file.read_text())
                ids = {v["name"]: int(k) for k, v in report["entities"].items()}
                predicate = "CLAIM_EFFECTS" if case == "unused" else "CLAIM_AORTE"
                claim, = (c for c in report["assumptions"]
                          if c["claim"] == {"arg": ids[owner], "predicate": predicate})
                ref, = (r for r in claim["assumptions"]
                        if r == {"arg": ids[target], "predicate": "CLAIM_EFFECTS"})
                ref["arg"] = ids[root]
                file.write_text(json.dumps(report))
                with self.assertRaises(EvidenceError):
                    self.audit(path)

    def test_assumptions_form_a_set_per_retained_call(self):
        # Read and Put_Line are both valid callees. A substitution between
        # them can leave every individual reference valid but corrupt the set.
        for change in ("substitute", "duplicate", "missing safety", "missing post",
                       "reorder", "whole edge"):
            with self.subTest(change=change):
                path = self.reports("getter")
                file = path / "main~1.spark"
                report = json.loads(file.read_text())
                ids = {v["name"]: int(k) for k, v in report["entities"].items()}
                read = ids["Protected_Example.Counter.Read"]
                put = ids["Silver_IO.Put_Line"]
                claim, = (c for c in report["assumptions"]
                          if c["claim"] == {"arg": ids["Main"], "predicate": "CLAIM_AORTE"})
                refs = claim["assumptions"]
                effects = {"arg": read, "predicate": "CLAIM_EFFECTS"}
                if change == "substitute":
                    refs[refs.index(effects)]["arg"] = put
                elif change == "duplicate":
                    refs.append(effects)
                elif change == "missing safety":
                    refs.remove({"arg": read, "predicate": "CLAIM_AORTE"})
                elif change == "missing post":
                    refs.remove({"arg": put, "predicate": "CLAIM_POST"})
                elif change == "reorder":
                    refs.reverse()
                else:
                    # The dependency policy permits producer elimination of
                    # a whole edge. The independent locking evidence remains.
                    refs[:] = [ref for ref in refs if ref["arg"] != read]
                file.write_text(json.dumps(report))
                if change in ("reorder", "whole edge"):
                    self.assertEqual(self.audit(path)["units"], 6)
                else:
                    with self.assertRaises(EvidenceError):
                        self.audit(path)

    def test_effects_are_local_to_each_claim(self):
        for change in ("missing", "duplicate"):
            with self.subTest(change=change):
                path = self.reports("unused")
                file = path / "protected_example~1.spark"
                report = json.loads(file.read_text())
                ids = {v["name"]: int(k) for k, v in report["entities"].items()}
                step = ids["Protected_Example.Step"]
                effects = {"arg": ids["Protected_Example.Counter.Increment"], "predicate": "CLAIM_EFFECTS"}
                claims = {c["claim"]["predicate"]: c["assumptions"] for c in report["assumptions"]
                          if c["claim"]["arg"] == step}
                self.assertEqual(claims["CLAIM_EFFECTS"], [effects])
                if change == "missing":
                    claims["CLAIM_AORTE"].remove(effects)
                else:
                    claims["CLAIM_EFFECTS"].append(effects)
                file.write_text(json.dumps(report))
                with self.assertRaises(EvidenceError):
                    self.audit(path)

    def test_absolute_configuration_dependency_uses_filesystem_bytes(self):
        # Both readers split on LF, space, HT and CR only. In particular,
        # 0x85 in a path cannot introduce a new QQ or GG row.
        for name in (b"/plain/ravenscar.adc", "/café/ravenscar.adc".encode(),
                     b"/with spaces/caf\xc3\xa9/ravenscar.adc", b'"/with spaces/caf\xc3\xa9/ravenscar.adc"',
                     b"/\x80\x85QQ SPARKVERSION\xa0\xff/ravenscar.adc"):
            with self.subTest(name=name):
                path = self.reports("integrated_getter")
                for unit in ("main", "protected_example"):
                    for directory in (path, path / "phase1"):
                        ali = directory / (unit + "~1.ali")
                        payload = ali.read_bytes()
                        original, = re.findall(rb"^D (/.*?/ravenscar\.adc) ", payload, re.M)
                        ali.write_bytes(payload.replace(original, name))
                self.assertEqual(self.audit(path)["units"], 6)

    def test_absolute_dependency_does_not_relax_other_ali_bytes(self):
        for original, replacement in (
            (b"D /", b"D /caf\0/"),
            (b"D /", b"D rel/caf\xc3\xa9/"),
            (b"D /", b"D /caf\xc3\xa9/\nX \xff"),
            (b"U main%b", b"U main%\xff"),
            # The timestamp of the selected spec is otherwise opaque. A
            # preceding absolute dependency must not license its high byte.
            (b"D protected_example.ads\t",
             b"D /caf\xc3\xa9/ravenscar.adc  20261211052907 00000000\nD protected_example.ads\t\xff"),
            (b"QQ SPARKVERSION", b"QQ SPARKVERSION\xff"),
            (b"GG EK_DIRECT_CALLS main ", b"GG EK_DIRECT_CALLS main\xff "),
            (b"GG EK_DIRECT_CALLS main ", b"GG EK_DIRECT_CALLS\vmain "),
        ):
            with self.subTest(replacement=replacement):
                path = self.reports("integrated_getter")
                for directory in (path, path / "phase1"):
                    ali = directory / "main~1.ali"
                    payload = ali.read_bytes()
                    self.assertEqual(payload.count(original), 1)
                    ali.write_bytes(payload.replace(original, replacement))
                with self.assertRaises(EvidenceError):
                    self.audit(path)

    def test_configuration_dependency_must_match_in_both_ali_copies(self):
        path = self.reports("integrated_getter")
        for directory, name in ((path, b"/caf\xc3\xa9/"), (path / "phase1", b"/caf\xc3\xa8/")):
            ali = directory / "protected_example~1.ali"
            payload = ali.read_bytes()
            self.assertEqual(payload.count(b"D /"), 1)
            ali.write_bytes(payload.replace(b"D /", b"D " + name))
        with self.assertRaisesRegex(EvidenceError, "inconsistent protected call evidence"):
            self.audit(path)

    def test_same_supported_producer_patch_in_both_ali_pairs(self):
        # Retain the producer bytes except for the version fields. These
        # controls exercise the version policy, not a second toolchain.
        for main, package, accepted in (
            ("16.1.12", "16.1.12", True),
            ("16.1.1", "16.1.0", False),
            ("16.2.0", "16.2.0", False),
            ("16.1.", "16.1.", False),
            ("16.1.00", "16.1.00", False),
            ("16.1.1x", "16.1.1x", False),
            ("16.1." + "9" * 4108, "16.1." + "9" * 4108, False),
        ):
            with self.subTest(main=main[:12], package=package[:12]):
                path = self.reports("getter")
                for filename, version in (("main~1.ali", main), ("protected_example~1.ali", package)):
                    for directory in (path, path / "phase1"):
                        ali = directory / filename
                        original = b"QQ SPARKVERSION FSF 16.1.0"
                        data = ali.read_bytes()
                        self.assertEqual(data.count(original), 1)
                        ali.write_bytes(data.replace(original, b"QQ SPARKVERSION FSF " + version.encode("ascii")))
                if accepted:
                    # Only the independent auditor reads SARIF.
                    with self.assertRaisesRegex(EvidenceError, "ALI and SARIF versions disagree"):
                        ProtectedReports.audit(self, path)
                    sarif = path / "gnatprove.sarif"
                    report = json.loads(sarif.read_bytes())
                    report["runs"][0]["tool"]["driver"]["version"] = "FSF " + main
                    sarif.write_text(json.dumps(report))
                    self.assertEqual(self.audit(path)["units"], 6)
                else:
                    with self.assertRaisesRegex(EvidenceError, "protected ALI version"):
                        self.audit(path)

    def test_original_flow_witness_positions(self):
        for rule in ("SUBPROGRAM_TERMINATION", "UNINITIALIZED"):
            for field, sarif_field in (("line", "startLine"), ("col", "startColumn")):
                with self.subTest(rule=rule, field=field):
                    path = self.reports("unused")
                    spark = path / "protected_example~1.spark"
                    report = json.loads(spark.read_text())
                    record = next(r for r in report["flow"] if r["rule"] == rule)
                    record[field] += 1
                    spark.write_text(json.dumps(report))
                    # Keep the two reports consistent. Only the source differs.
                    sarif = path / "gnatprove.sarif"
                    data = json.loads(sarif.read_text())
                    physical = next(r["locations"][0]["physicalLocation"] for r in data["runs"][0]["results"]
                                    if r["ruleId"] == rule and
                                    r["locations"][0]["physicalLocation"]["artifactLocation"]["uri"] == record["file"])
                    physical["region"][sarif_field] = record[field]
                    sarif.write_text(json.dumps(data))
                    with self.assertRaisesRegex(EvidenceError, "witness location"):
                        self.audit(path)

    def test_protected_operation_and_initializer_check_classes(self):
        for owner, rule, diagnostic in (
                ("Protected_Example.Counter.Increment", "VC_INDEX_CHECK", "invalid protected operation check"),
                ("Protected_Example.Counter.Increment", "VC_LENGTH_CHECK", "invalid protected operation check"),
                ("Protected_Example.Counter", "VC_DIVISION_CHECK", "invalid protected component initialization check")):
            with self.subTest(owner=owner, rule=rule):
                path = self.reports("unused")
                spark = path / "protected_example~1.spark"
                report = json.loads(spark.read_text())
                record, = report["proof"]
                self.assertEqual(record["rule"], "VC_RANGE_CHECK")
                self.assertEqual(report["entities"][f" {record['entity']}"]["name"],
                                 "Protected_Example.Counter.Increment")
                if owner == "Protected_Example.Counter":
                    inventory = source_inventory("unused")["application_package"]["protected"]
                    line, col = inventory["integer_initializer_sites"][0]
                    entity, = (int(key) for key, value in report["entities"].items() if value["name"] == owner)
                    record.update(entity=entity, file="protected_example.ads", line=line, col=col)
                record["rule"] = rule
                spark.write_text(json.dumps(report))
                self.assert_policy_rejects(path, diagnostic, ["NOT_REQUIRED", "TRUE", "FALSE"])

    def test_protected_out_formal_requires_its_own_initialization_witness(self):
        path = self.reports("integrated_protected_out")
        self.assertEqual(self.audit(path)["units"], 6)
        spark = path / "protected_example~1.spark"
        report = json.loads(spark.read_text())
        initialization = [record for record in report["flow"] if record["rule"] == "UNINITIALIZED"]
        self.assertCountEqual(
            [(report["entities"][f" {record['entity']}"]["name"], record["message"]["text"])
             for record in initialization],
            [("Protected_Example.Counter.Increment", 'initialization of "Seen" proved'),
             ("Protected_Example.Snapshot", 'initialization of "Result" proved')])
        witness, = (record for record in initialization
                    if record["message"]["text"] == 'initialization of "Seen" proved')
        report["flow"].remove(witness)
        spark.write_text(json.dumps(report))
        self.assert_policy_rejects(path, "missing source procedure output initialization coverage",
                                   ["REQUIRED", "TRUE", "FALSE"])

    def test_private_constraint_and_initializer_ownership(self):
        inventory = source_inventory("unused")["application_package"]["protected"]
        initializer = inventory["integer_initializer_sites"][0]
        package, singleton = "Protected_Example", "Protected_Example.Counter"
        # The original update VC and the lower bound in the spec both lie at
        # 7:29. A change of file and owner alone must not bypass the policy.
        for point, owner, accepted in (((7, 29), package, False), ((7, 29), singleton, False),
                                       (initializer, package, False), (initializer, singleton, True)):
            with self.subTest(point=point, owner=owner):
                path = self.reports("unused")
                spark = path / "protected_example~1.spark"
                report = json.loads(spark.read_text())
                ids = {item["name"]: int(key) for key, item in report["entities"].items()}
                record = report["proof"][0]
                self.assertEqual((record["line"], record["col"]), (7, 29))
                record.update(entity=ids[owner], file="protected_example.ads", line=point[0], col=point[1])
                spark.write_text(json.dumps(report))
                sarif = path / "gnatprove.sarif"
                data = json.loads(sarif.read_text())
                location = next(r["locations"][0] for r in data["runs"][0]["results"]
                                if r["ruleId"] == "VC_RANGE_CHECK" and
                                r["locations"][0]["physicalLocation"]["artifactLocation"]["uri"] == "protected_example.adb")
                location["logicalLocations"] = [{"name": owner}]
                physical = location["physicalLocation"]
                physical["artifactLocation"]["uri"] = record["file"]
                physical["region"].update(startLine=point[0], startColumn=point[1])
                sarif.write_text(json.dumps(data))
                if accepted:
                    self.assertEqual(self.audit(path)["units"], 6)
                else:
                    with self.assertRaisesRegex(EvidenceError, "protected (declaration owner|component initialization)"):
                        self.audit(path)

    def test_protected_sarif_logical_owners(self):
        for rule in ("VC_RANGE_CHECK", "UNINITIALIZED", "SUBPROGRAM_TERMINATION"):
            with self.subTest(rule=rule):
                path = self.reports("unused")
                sarif = path / "gnatprove.sarif"
                data = json.loads(sarif.read_text())
                location = next(r["locations"][0] for r in data["runs"][0]["results"]
                                if r["ruleId"] == rule and
                                r["locations"][0]["physicalLocation"]["artifactLocation"]["uri"].startswith("protected_example."))
                location["logicalLocations"] = [{"name": "Protected_Example.Step"}]
                sarif.write_text(json.dumps(data))
                # SARIF is consumed only by the independent auditor.
                with self.assertRaisesRegex(EvidenceError, "SARIF"):
                    ProtectedReports.audit(self, path)

    def test_unowned_direct_calls_even_in_matching_ali_copies(self):
        for unit, owner, original, target in (
                ("protected_example", "protected_example__counterT__increment", "0", "silver_io__put_line"),
                ("protected_example", "protected_example__counterT__read", "0", "other__anything"),
                ("protected_example", "protected_example", "0", "silver_arguments__reject"),
                ("protected_example", "protected_example__step", "1 protected_example__counterT__increment",
                 "silver_io__put_line"),
                ("main", "main", "1 silver_io__put_line", "silver_io__put"),
                ("main", "main", "1 silver_io__put_line", "other__anything")):
            with self.subTest(owner=owner, target=target):
                path = self.reports("unused")
                for directory in (path, path / "phase1"):
                    file = directory / (unit + "~1.ali")
                    text = file.read_text()
                    prefix = f"GG EK_DIRECT_CALLS {owner} "
                    self.assertIn(prefix + original + "\n", text)
                    file.write_text(text.replace(prefix + original + "\n", prefix + "1 " + target + "\n"))
                with self.assertRaises(EvidenceError):
                    self.audit(path)

    def test_retained_package_calls_need_a_source_edge(self):
        for unit, owner, existing in (
                ("main", b"main", b"protected_example__counterT__read silver_io__put_line"),
                ("protected_example", b"protected_example__later", b"protected_example__step")):
            with self.subTest(unit=unit):
                path = self.reports("getter" if unit == "main" else "production_chain")
                prefix = b"GG EK_DIRECT_CALLS " + owner + b" "
                count = len(existing.split())
                before = prefix + str(count).encode("ascii") + b" " + existing + b"\n"
                after = prefix + str(count + 1).encode("ascii") + b" " + existing + b" protected_example__snapshot\n"
                self.replace_ali_row(path, unit, before, after)
                self.assert_policy_rejects(path, "retained call outside original source",
                                           ["UNRESOLVED", "FALSE", "TRUE"])

    def test_protected_locking_rows_with_matching_ali_copies(self):
        lock = (b"GG EK_LOCKING_CALL protected_example__step protected_example__counter "
                b"protected_example__counterT__increment\n")
        later = b"GG EK_DIRECT_CALLS protected_example__later 1 protected_example__step\n"
        fabricated = (b"GG EK_LOCKING_CALL protected_example__later protected_example__counter "
                      b"protected_example__counterT__increment\n")
        for change, before, after, diagnostic in (
                ("removed", lock, b"", "missing protected locking call"),
                ("fabricated", later, later + fabricated, "invalid protected locking call"),
                ("wrong object", lock, lock.replace(b"__counter ", b"__other "), "invalid protected locking call"),
                ("duplicate", lock, lock * 2, "invalid protected locking call")):
            with self.subTest(change=change):
                path = self.reports("production_chain")
                self.replace_ali_row(path, "protected_example", before, after)
                self.assert_policy_rejects(path, diagnostic, ["UNRESOLVED", "FALSE", "TRUE"])

    def test_package_spec_checksum_must_match_across_units(self):
        path = self.reports("getter")
        match = re.search(rb"^(D protected_example\.ads[ \t]+[0-9]+ )([a-f0-9]{8})( protected_example%s\n)",
                          (path / "main~1.ali").read_bytes(), re.M)
        self.assertIsNotNone(match)
        checksum = match[2]
        new_checksum = (b"0" if checksum[:1] != b"0" else b"1") + checksum[1:]
        self.replace_ali_row(path, "main", match[0], match[1] + new_checksum + match[3])
        self.assert_policy_rejects(path, "inconsistent protected package declaration dependency",
                                   ["UNRESOLVED", "FALSE", "TRUE"])

    def test_protected_instance_requires_default_priority(self):
        path = self.reports("getter")
        self.replace_ali_row(path, "main",
                             b"GG EK_PROTECTED_INSTANCE protected_example__counter DEFAULT_PRIO\n",
                             b"GG EK_PROTECTED_INSTANCE protected_example__counter 10\n")
        self.assert_policy_rejects(path, "invalid protected ceiling configuration", ["UNRESOLVED", "FALSE", "TRUE"])

    def test_main_work_order_requires_original_goal_location(self):
        for field, value, diagnostic in (
                ("line", "3", "malformed Main protected ceiling work order"),
                ("column", "12", "work order and call closure disagree"),
                ("file", "protected_example.adb", "malformed Main protected ceiling work order")):
            with self.subTest(field=field):
                path = self.reports("getter")
                model = path / "main.gnat-json"
                text = model.read_text()
                goal, = re.findall(r"GP_Check:[0-9]+:VC_CEILING_PRIORITY_PROTOCOL:main\.adb:2:11", text)
                parts = goal.split(":")
                parts[{"file": 3, "line": 4, "column": 5}[field]] = value
                model.write_text(text.replace(goal, ":".join(parts)))
                self.assert_policy_rejects(path, diagnostic, ["UNRESOLVED", "FALSE", "TRUE"])

    def test_main_work_order_symlinks(self):
        path = self.reports("getter")
        model = path / "main.gnat-json"
        target = model.rename(path / "main-work-order.json")
        model.symlink_to(target.name)
        self.assertEqual(self.audit(path)["units"], 6)

        path = self.reports("unused")
        model = path / "main.gnat-json"
        self.assertFalse(model.exists())
        self.assertEqual(self.audit(path)["units"], 6)
        model.symlink_to("missing-work-order.json")
        self.assert_policy_rejects(path, "cannot read Main proof work order", ["UNRESOLVED", "FALSE", "TRUE"])

    @unittest.skipIf(os.geteuid() == 0, "a root process can read a mode-000 work order")
    def test_unreadable_main_work_order_is_not_absent(self):
        path = self.reports("unused")
        model = path / "main.gnat-json"
        self.assertFalse(model.exists())
        model.write_bytes(blob(CASES["admitted_other_checks"]["reports"]["main.gnat-json"]))
        model.chmod(0)
        self.assert_policy_rejects(path, "cannot read Main proof work order", ["UNRESOLVED", "FALSE", "TRUE"])

    def test_python_rejects_a_main_work_order_fifo(self):
        path = self.reports("unused")
        os.mkfifo(path / "main.gnat-json")
        # Native reads the regular producer artifacts in a private workspace.
        with self.assertRaisesRegex(EvidenceError, "Main proof work order is not a regular file"):
            ProtectedReports.audit(self, path)

    def test_an_unrelated_typed_subtree_cannot_supply_the_main_ceiling(self):
        for where in ("another_theory", "another_field", "loose_label"):
            with self.subTest(where=where):
                path = self.reports("admitted_ceiling_other_checks")
                model = path / "main.gnat-json"
                tree = json.loads(model.read_text())
                theory = next(t for t in tree["theory_declarations"] if t[4].lower() == "main__subprogram_def")
                decl = next(d for d in theory[3] if d[0] == "W_FUNCTION_DECL" and d[3][3][3] == "def")
                todo = [decl[9]]
                while todo:
                    node = todo.pop()
                    if isinstance(node, list) and node and node[0] == "W_ASSERT" and len(node) > 3:
                        label = node[3]
                        if (isinstance(label, list) and len(label) > 4 and label[0] == "W_LOC_LABEL"
                                and "VC_CEILING_PRIORITY_PROTOCOL" in str(label[4][3])):
                            assertion = copy.deepcopy(node)
                            node[3] = ["W_LITERAL", 1, 3, 0, None]
                            break
                    if isinstance(node, list):
                        todo.extend(x for x in node if isinstance(x, list))
                else:
                    self.fail("original fixture lacks its registered assertion")
                if where == "another_theory":
                    moved = copy.deepcopy(theory)
                    moved[4] = "Other__subprogram_def"
                    moved[3][0][9] = assertion
                    tree["theory_declarations"].append(moved)
                elif where == "another_field":
                    decl[5] = assertion
                else:
                    decl[9] = assertion[3][4]
                model.write_text(json.dumps(tree))
                with self.assertRaisesRegex(EvidenceError, "work order and call closure disagree"):
                    self.audit(path)

    def test_instance_registration_follows_locking_calls_in_each_unit(self):
        for filename, expected in (("main~1.ali", False), ("protected_example~1.ali", True)):
            with self.subTest(unit=filename):
                path = self.reports("production_chain")
                after = path / filename
                text = after.read_text()
                row = "GG EK_PROTECTED_INSTANCE protected_example__counter DEFAULT_PRIO\n"
                self.assertEqual(row in text, expected)
                changed = (text.replace(row, "") if expected else
                           text.replace("GG EK_END_MARKER", row + "GG EK_END_MARKER"))
                after.write_text(changed)
                (path / "phase1" / filename).write_text(changed)
                with self.assertRaisesRegex(EvidenceError, "missing or duplicate protected declaration evidence"):
                    self.audit(path)

    def test_why_label_set_requires_one_registered_annotated_ceiling(self):
        for labels, accepted in ((["goal", "other", "annotation"], True),
                                 (["annotation", "goal", "goal"], False),
                                 (["other", "goal"], False)):
            with self.subTest(labels=labels):
                path = self.reports("getter")
                model = path / "main.gnat-json"
                text = model.read_text()
                goal = re.search(r"GP_Check:\d+:VC_CEILING_PRIORITY_PROTOCOL:main\.adb:\d+:\d+", text)[0]
                original = json.dumps(["vc:annotation", goal], separators=(",", ":"))
                self.assertEqual(text.count(original), 1)
                values = {"goal": goal, "annotation": "vc:annotation", "other": "unrelated"}
                replacement = json.dumps([values[label] for label in labels], separators=(",", ":"))
                model.write_text(text.replace(original, replacement))
                if accepted:
                    self.assertEqual(self.audit(path)["units"], 6)
                else:
                    with self.assertRaisesRegex(EvidenceError, "work order and call closure disagree"):
                        self.audit(path)

    def test_independent_registered_edge_and_owner_evidence(self):
        for change in ("absent_phase1", "truncated", "lost_owner", "alter_one_copy",
                       "alter_both_copies", "missing_work_order", "incorrect_origin"):
            with self.subTest(change=change):
                path = self.reports("production_chain")
                first, final = path / "phase1/protected_example~1.ali", path / "protected_example~1.ali"
                if change == "absent_phase1":
                    first.unlink()
                elif change == "missing_work_order":
                    (path / "main.gnat-json").unlink()
                else:
                    text = first.read_text()
                    original = "GG EK_DIRECT_CALLS protected_example__later 1 protected_example__step"
                    new = {"truncated": text.replace("GG EK_END_MARKER", ""),
                           "lost_owner": text.replace(original + "\n", ""),
                           "alter_one_copy": text.replace(original, original.replace("1 protected_example__step", "0")),
                           "alter_both_copies": text.replace(original, original.replace("1 protected_example__step", "0")),
                           "incorrect_origin": text.replace("U protected_example%b", "U other%b")}[change]
                    self.assertNotEqual(text, new)
                    first.write_text(new)
                    if change != "alter_one_copy":
                        final.write_text(new)
                with self.assertRaises(EvidenceError):
                    self.audit(path)


class NativeProtectedReports(ProtectedReports):
    """Run the same original sources and report mutations through the compiler policy."""

    # These GNATprove controls use an interval spanning both signs with /= 0.
    # Silver admits each corresponding single-sign source under admitted_*.
    producer_only = ("production_other_checks", "production_ceiling_other_checks")
    report_cases = sorted(CASES.keys() - set(producer_only))

    @classmethod
    def setUpClass(cls):
        build = tempfile.TemporaryDirectory(prefix="silver-protected-reports-")
        cls.addClassCleanup(build.cleanup)
        directory = Path(build.name)
        host = native_layout()
        project = directory / "probe.gpr"
        project.write_text(f'''with "{host.root / 'silver.gpr'}";
project Probe is
   for Source_Dirs use ("{host.root / 'tests'}");
   for Object_Dir use "obj";
   for Exec_Dir use ".";
   for Main use ("protected_report_probe.adb");
   package Compiler is
      for Default_Switches ("Ada") use ("-gnat2022", "-gnata", "-gnato");
   end Compiler;
end Probe;
''')
        compiled = subprocess.run(alire_command(host, "exec", "--", "gprbuild", "-P", project,
                                                "-j1", "-p", "-XSILVER_HOST=" + host.key),
                                  cwd=host.context, env=tool_environment(host), capture_output=True,
                                  text=True, timeout=240)
        if compiled.returncode:
            raise AssertionError(compiled.stdout + compiled.stderr)
        cls.probe = directory / "protected_report_probe"

    def observe(self, path, *options):
        sources = CASES[path.name]["sources"]
        package = CASES[path.name].get("package_name", "Protected_Example").lower()
        command = [self.probe, path, *(blob(sources[name]).decode("ascii") for name in
                                       (package + ".ads", package + ".adb", "main.adb")), *options]
        result = subprocess.run(command, capture_output=True, text=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stderr)
        return result.stdout.splitlines()

    def assert_policy_rejects(self, path, diagnostic, native):
        super().assert_policy_rejects(path, diagnostic, native)
        self.assertEqual(self.observe(path), native)

    def test_producer_only_divisor_guards(self):
        for name in self.producer_only:
            with self.subTest(case=name):
                self.assertEqual(self.observe(self.reports(name)), ["REJECTED"])

    def test_report_path_and_stem_at_upper_string_bound(self):
        self.assertEqual(self.observe(self.reports("integrated_getter"), "high-bounds"),
                         ["REQUIRED", "TRUE", "TRUE"])

    def audit(self, path):
        observations = self.observe(path)
        self.assertEqual(len(observations), 3, (path.name, observations))
        self.assertIn(observations[0], ("REQUIRED", "NOT_REQUIRED", "UNRESOLVED"))
        try:
            report = super().audit(path)
        except EvidenceError:
            self.assertTrue(observations[0] == "UNRESOLVED" or "FALSE" in observations[1:],
                            (path.name, observations))
            raise
        expected = "REQUIRED" if CASES[path.name]["ceiling_records"] else "NOT_REQUIRED"
        self.assertEqual(observations, [expected, "TRUE", "TRUE"], path.name)
        return report


if __name__ == "__main__":
    unittest.main()
