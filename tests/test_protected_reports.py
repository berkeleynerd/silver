"""Audit the original protected-call controls and their source-bound witnesses."""
import copy
import gzip
import hashlib
import json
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
    return dict(application_kind="assigned", indexed_main=True, indexed_packages=True,
                application_package=dict(name=package, assigned=True, functions=ordinary_functions, procedures=procedures,
                    formals=formals, states=(), writes={n: () for n in procedures},
                    runtime=dict(owner=(), procedures={n: () for n in procedures}, may_output=(), io_loaded=False),
                    protected=dict(name=object_name, functions=("Read",), procedures={"Increment": ()},
                        formals={"Read": (), "Increment": ()}, states=("Value",), declarations=declarations,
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
                       "termination", "initialization", "wrong_numeric_owner", "unresolved_flow"):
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
                elif change == "wrong_numeric_owner":
                    report["proof"][0]["entity"] = int(get)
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
