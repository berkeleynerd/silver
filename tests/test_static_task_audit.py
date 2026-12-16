"""Independent Python controls for the indexed static-task evidence audit."""

import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from scripts.check_evidence import EvidenceError, audit_reports, task_work_order_json
from tests import entry_fixtures
from tests.test_protected_reports import CASES as FINITE_CASES, blob


FIXTURES = Path(__file__).resolve().parents[1] / "docs/evidence/static-tasks-547-20261215/cases"
RUNTIME = {"silver_io", "silver_arguments", "silver_runtime", "silver_output_libc"}
IMPORTS = {"silver_runtime", "silver_output_libc"}
PACKAGE = "Protected_Example"
SINGLETON = PACKAGE + ".Counter"
STEM = PACKAGE.lower()
SPEC, BODY = STEM + ".ads", STEM + ".adb"
CEILING, NONTERMINATION = "VC_CEILING_PRIORITY_PROTOCOL", "VC_TASK_TERMINATION"
RANGE = "VC_RANGE_CHECK"
EFFECTS, AORTE = "CLAIM_EFFECTS", "CLAIM_AORTE"

# Declaration and proof sites read from the retained #547 Linux reports.
# Keep these independent of the checker and the constructors for Why and ALI.
LAYOUTS = {
    "pair": ([("Increment", 4, 7), ("Decrement", 5, 13)],
             [("Producer", 9, "Increment"), ("Consumer", 10, "Decrement")]),
    "single": ([("Increment", 4, 7)], [("Producer", 8, "Increment")]),
    "shared": ([("Increment", 4, 7)], [("Producer", 8, "Increment"), ("Other", 9, "Increment")]),
    "null": ([("Increment", 4, 0)], [("Producer", 8, "Increment")]),
    "advisory": ([("Increment", 4, 0)], [("Producer", 8, "Increment")]),
}


def why_identifier(name, module=None):
    location = ["W_MODULE", 0, 0, "", module] if module else None
    return ["W_IDENTIFIER", 0, 0, ["W_NAME", 0, 0, name, "", location, False]]


def why_call(name, module, args):
    return ["W_CALL", 0, 0, why_identifier(name, module), args, None]


def why_label(number, rule, file, line, column, term):
    check = f"GP_Check:{number}:{rule}:{file}:{line}:{column}"
    return ["W_LOC_LABEL", 0, 0, [file, line], ["W_LABEL", 0, 0, ["vc:annotation", check], term]]


def work_order(theory, definition, post=None):
    fn = ["W_FUNCTION_DECL", 0, 0, why_identifier("def"), None, [], None, post, None, definition]
    return {"theory_declarations": [["W_THEORY_DECLARATION", 0, 0, [fn], theory]]}


class StaticTaskAuditTests(unittest.TestCase):
    def setUp(self):
        temporary = TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.reports = self.root / "reports"
        self.reports.mkdir()
        (self.reports / "phase1").mkdir()
        self.sources = tuple(self.root / name for name in ("main.adb", SPEC, BODY))
        # Use previously retained producer output for all four unchanged
        # runtime audits. The task fixtures retain the #547 logical records
        # and represent only the Why terms the Python checker inspects.
        files = FINITE_CASES["production_empty"]["reports"]
        self.runtime = {}
        for unit in RUNTIME:
            payload = blob(files[unit + ".spark"])
            (self.reports / (unit + ".spark")).write_bytes(payload)
            self.runtime[unit] = json.loads(payload)
        self.runtime_sarif = json.loads(blob(files["gnatprove.sarif"]))
        run = self.runtime_sarif["runs"][0]
        run["invocations"][0]["commandLine"] = (
            "gnatprove -U --mode=all --report=all --checks-as-errors=on --no-inlining --no-loop-unrolling")
        runtime_sources = {unit + suffix for unit in RUNTIME for suffix in (".ads", ".adb")}
        run["results"] = [row for row in run["results"]
                          if row["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
                          in runtime_sources]

    def test_indexed_entry_reports(self):
        for case in ("event", "initially-open", "never-opens", "keyword2", "null", "overwrite2",
                     "mailbox2", "no-call", "two-callers"):
            with self.subTest(case=case):
                sources = entry_fixtures.original(case, self.root)
                reports = self.root / case
                entry_fixtures.reports(case, reports)
                if case in ("no-call", "two-callers"):
                    with self.assertRaises(EvidenceError):
                        audit_reports(reports, RUNTIME | {"main", STEM}, IMPORTS, static_task_sources=sources)
                else:
                    stats = audit_reports(reports, RUNTIME | {"main", STEM}, IMPORTS, static_task_sources=sources)
                    self.assertEqual(stats["units"], 6)

    def test_entry_selected_identifiers_must_be_ascii(self):
        sources = entry_fixtures.original("mailbox2", self.root)
        entry_fixtures.reports("mailbox2", self.reports)
        self.assertEqual(sources, self.sources)
        self.assertEqual(self.audit()["units"], 6)
        # U+212A has the same lowercase mapping as ASCII k in Python.
        owner = "Protected_Example.Gate.Take"
        consumer = STEM + "__consumerTK.gnat-json"
        entry = STEM + "__gateT__take.gnat-json"
        for files, spelling, failure in (
            ((STEM + "~1.spark", "gnatprove.sarif"), owner, "invalid static task entity"),
            ((entry,), "Protected_example__gateT__take__subprogram_def", "original Why theory"),
            ((consumer,), "take", "Why worker acquisition"),
            ((consumer,), "Protected_example__gateT__take___program_fun", "Why worker acquisition"),
        ):
            with self.subTest(spelling=spelling):
                originals = {self.reports / name: (self.reports / name).read_bytes() for name in files}
                before = json.dumps(spelling).encode("ascii")
                after = json.dumps(spelling.replace("k", "\u212a")).encode("ascii")
                try:
                    for path, original in originals.items():
                        self.assertIn(before, original)
                        path.write_bytes(original.replace(before, after))
                    with self.assertRaisesRegex(EvidenceError, failure):
                        self.audit()
                finally:
                    for path, original in originals.items():
                        path.write_bytes(original)

    def test_entry_range_coverage_and_ali_identity(self):
        sources = entry_fixtures.original("mailbox2", self.root)
        entry_fixtures.reports("mailbox2", self.reports)

        def audit():
            audit_reports(self.reports, RUNTIME | {"main", STEM}, IMPORTS, static_task_sources=sources)

        audit()
        application = self.reports / (STEM + "~1.spark")
        original = application.read_bytes()
        data = json.loads(original)
        check, = (r for r in data["proof"] if r["rule"] == RANGE)
        self.assertEqual(data["entities"][f" {check['entity']}"]["name"], PACKAGE + ".Gate.Take")
        data["proof"].remove(check)
        application.write_text(json.dumps(data))
        with self.assertRaises(EvidenceError):
            audit()
        application.write_bytes(original)
        order = self.reports / (STEM + "__gateT__take.gnat-json")
        retained = order.read_bytes()
        order.unlink()
        with self.assertRaises(EvidenceError):
            audit()
        order.write_bytes(retained)
        # Even a matching pair of ALIs can belong to another entry.
        stale = self.root / "stale"
        entry_fixtures.reports("keyword2", stale)
        for phase in (Path("."), Path("phase1")):
            for name in ("main~1.ali", STEM + "~1.ali"):
                (self.reports / phase / name).write_bytes((stale / phase / name).read_bytes())
        with self.assertRaises(EvidenceError):
            audit()

    def write(self, name, value):
        (self.reports / name).write_text(json.dumps(value))

    def prepare(self, case):
        source = "single" if case in {"null", "advisory"} else case
        original = FIXTURES / (source + "-production-io") / "src"
        for path in self.sources:
            path.write_bytes((original / path.name).read_bytes())
        if case in {"null", "advisory"}:
            self.sources[1].write_text(self.sources[1].read_text().replace(
                "Integer range 0 .. 100 := 0", "Boolean := False"))
            body = self.sources[2].read_text()
            first, last = body.index("      begin"), body.index("      end Increment;")
            action = ("      begin\n         null;\n" if case == "null" else
                      "         Unused : Boolean := True;\n      begin\n"
                      "         Value := True;\n         Value := False;\n")
            self.sources[2].write_text(body[:first] + action + body[last:])

        actions, workers = LAYOUTS[case]
        main = {" 1": {"name": "Main", "sloc": [{"file": "main.adb", "line": 2, "column": 11}]}}
        self.main = self.report(main)
        self.main["assumptions"].append(self.claim(1, EFFECTS))
        declarations = [(PACKAGE, 1, 9), (SINGLETON, 3, 14)]
        declarations.extend((SINGLETON + "." + name, line, 17) for name, line, _ in actions)
        declarations.extend((PACKAGE + "." + name, line, 9) for name, line, _ in workers)
        self.keys = {name: 11 + n for n, (name, _, _) in enumerate(declarations)}
        entities = {f" {self.keys[name]}": {"name": name,
                    "sloc": [{"file": SPEC, "line": line, "column": col}]}
                    for name, line, col in reversed(declarations)}
        self.package = self.report(entities)
        claims = self.package["assumptions"]
        for name in (PACKAGE, SINGLETON):
            claims.append(self.claim(self.keys[name], AORTE))
        root = STEM + "__counter"
        self.package_rows = [f"EK_DIRECT_CALLS {STEM} 0", f"EK_PROTECTED_INSTANCE {root} DEFAULT_PRIO"]
        for name, _, line in actions:
            key = self.keys[SINGLETON + "." + name]
            symbol = root + "T__" + name.lower()
            claims.append(self.claim(key, AORTE))
            if case != "advisory":
                claims.append(self.claim(key, EFFECTS))
            self.package_rows.append(f"EK_DIRECT_CALLS {symbol} 0")
            if line:
                self.check(key, RANGE, BODY, line, 28, "range check proved")
                term = why_label(key, RANGE, BODY, line, 28, ["W_LITERAL", 0, 0, 0])
                self.write(symbol + ".gnat-json", work_order(symbol + "__subprogram_def", term))
        for name, line, action in workers:
            key = self.keys[PACKAGE + "." + name]
            target_key = self.keys[SINGLETON + "." + action]
            claims.extend((self.claim(key, EFFECTS, [(target_key, EFFECTS)]),
                           self.claim(key, AORTE, [(target_key, AORTE), (target_key, EFFECTS)])))
            self.check(key, CEILING, SPEC, line, 9, f'ceiling priority protocol is respected for "{SINGLETON}"')
            self.check(key, NONTERMINATION, SPEC, line, 9, "nontermination of task proved")
            symbol = STEM + "__" + name.lower() + "TK"
            target = root + "T__" + action.lower()
            self.package_rows.extend((f"EK_TASK_INSTANCE {symbol} {symbol[:-2]} 1",
                                      f"EK_DIRECT_CALLS {symbol} 1 {target}",
                                      f"EK_LOCKING_CALL {symbol} {root} {target}"))
            term = why_call("<=", "Int", [why_identifier("last", "System__priority")] * 2)
            ceiling = why_label(key + 50, CEILING, SPEC, line, 9, term)
            post = why_label(key + 100, NONTERMINATION, SPEC, line, 9, ["W_LITERAL", 0, 0, 1])
            loop = ["W_LOOP", 0, 0, None, None, None, why_call(action.lower(), target + "___program_fun", [])]
            self.write(symbol + ".gnat-json", work_order(symbol + "__task_body",
                       [ceiling_assertion(ceiling), loop], post))
        if case == "advisory":
            self.package["flow"].append({
                "rule": "INEFFECTIVE", "severity": "warning", "how_proved": "flow",
                "file": BODY, "line": 7, "col": 16, "entity": self.keys[SINGLETON + ".Increment"],
                "message": {"text": "unused assignment"}, "unproved_status": {"status": "unknown"},
            })
        self.write_alis()

    @staticmethod
    def report(entities):
        return dict(progress="PROGRESS_PROOF", stop_reason="STOP_REASON_NONE", entities=entities,
                    spark=dict.fromkeys(entities, "all"), assumptions=[], proof=[], flow=[], warn_error=[],
                    skip_flow_proof=[], skip_proof=[], pragma_assume=[])

    @staticmethod
    def claim(key, predicate, dependencies=()):
        return {"claim": {"arg": key, "predicate": predicate},
                "assumptions": [{"arg": arg, "predicate": tag} for arg, tag in dependencies]}

    def check(self, owner, rule, file, line, col, message):
        self.package["proof"].append({
            "entity": owner, "rule": rule, "file": file, "line": line, "col": col,
            "check_file": file, "check_line": line, "check_col": col,
            "severity": "info", "how_proved": "prover", "message": {"text": message},
            "unproved_status": {"status": "unknown"},
        })

    def write_alis(self):
        for stem, rows in (("main", ["EK_DIRECT_CALLS main 0"]), (STEM, self.package_rows)):
            text = f"U {stem}%b {stem}.adb 00000000\n"
            if stem == STEM:
                text += f"U {stem}%s {SPEC} 00000000\n"
            text += f"D {SPEC} 20261215000000 00000000 {STEM}%s\nQQ SPARKVERSION FSF 16.1.0\n"
            text += "".join(f"GG {row}\n" for row in rows) + "GG EK_END_MARKER\n"
            for prefix in (self.reports, self.reports / "phase1"):
                (prefix / (stem + "~1.ali")).write_text(text)

    def write_reports(self, change_sarif=None):
        self.write("main~1.spark", self.main)
        self.write(STEM + "~1.spark", self.package)
        summary = []
        for stem, report in {**self.runtime, "main~1": self.main, STEM + "~1": self.package}.items():
            spark = report["spark"]
            summary.append(f"in unit {stem}, {list(spark.values()).count('all')} subprograms and "
                           f"packages out of {len(spark)} analyzed")
        flow = sum(len(report["flow"]) for report in self.runtime.values())
        proof = sum(len(report["proof"]) for report in self.runtime.values()) + len(self.package["proof"])
        summary.append(f"Total {flow + proof} {flow} {proof} . .")
        (self.reports / "gnatprove.out").write_text("\n".join(summary) + "\n")
        sarif = json.loads(json.dumps(self.runtime_sarif))
        results = sarif["runs"][0]["results"]
        for report in (self.main, self.package):
            for check in report["proof"] + report["flow"]:
                warning = check["severity"] == "warning"
                name = report["entities"][f" {check['entity']}"]["name"]
                physical = {"artifactLocation": {"uri": check["file"]},
                            "region": {"startLine": check["line"], "startColumn": check["col"]}}
                results.append({"ruleId": check["rule"], "kind": "open" if warning else "pass",
                                "level": "warning" if warning else "none", "message": check["message"],
                                "locations": [{"physicalLocation": physical,
                                               "logicalLocations": [{"name": name}]}]})
        if change_sarif is not None:
            change_sarif(results)
        self.write("gnatprove.sarif", sarif)

    def audit(self):
        return audit_reports(self.reports, RUNTIME | {STEM, "main"}, IMPORTS, static_task_sources=self.sources)

    def test_pair(self):
        self.prepare("pair")
        self.write_reports()
        self.assertEqual(self.audit()["units"], 6)

    def test_single(self):
        self.prepare("single")
        self.write_reports()
        self.assertEqual(self.audit()["units"], 6)

    def test_shared_target_has_two_workers(self):
        self.prepare("shared")
        self.write_reports()
        self.assertEqual(self.audit()["units"], 6)

    def test_null_action_has_no_why_work_order(self):
        self.prepare("null")
        self.write_reports()
        self.assertEqual(self.audit()["units"], 6)

    def test_entry_advisory_names_match_native_policy(self):
        sources = entry_fixtures.original("overwrite2", self.root)
        entry_fixtures.reports("overwrite2", self.reports)
        package = self.reports / (STEM + "~1.spark")
        data = json.loads(package.read_bytes())
        check, = data["flow"]
        sarif = json.loads((self.reports / "gnatprove.sarif").read_bytes())
        warning, = (item for item in sarif["runs"][0]["results"] if item["level"] == "warning")
        self.assertEqual(check["message"], warning["message"])
        self.assertEqual(sources, self.sources)
        self.assertEqual(self.audit()["assignment_advisories"], 1)
        for name in ("Bad__Name", "Bad_", "A" * 4097):
            with self.subTest(length=len(name)):
                text = f'initialization of "{name}" has no effect'
                check["message"]["text"] = warning["message"]["text"] = text
                self.write(package.name, data)
                self.write("gnatprove.sarif", sarif)
                with self.assertRaisesRegex(EvidenceError, "invalid static task action advisory"):
                    self.audit()

    def test_spec_advisory_uses_original_spelling(self):
        self.prepare("advisory")
        warning, = self.package["flow"]
        warning.update(file=SPEC, line=4, col=17)
        warning["message"]["text"] = 'subprogram "Increment" has no effect'
        self.write_reports()
        self.assertEqual(self.audit()["assignment_advisories"], 1)
        for text in ('subprogram "increment" has no effect', 'Subprogram "Increment" has no effect'):
            warning["message"]["text"] = text
            self.write_reports()
            with self.assertRaisesRegex(EvidenceError, "invalid static task action advisory"):
                self.audit()
        warning["rule"] = "UNUSED_VARIABLE"
        for name in ("Bad__Name", "Bad_", "A" * 4097):
            warning["message"]["text"] = f'unused variable "{name}"'
            self.write_reports()
            with self.assertRaisesRegex(EvidenceError, "invalid static task action advisory"):
                self.audit()

    def test_warning_only_changes_the_owning_actions_effects_claim(self):
        self.prepare("advisory")
        self.write_reports()
        self.assertEqual(self.audit()["assignment_advisories"], 1)
        self.package["flow"].clear()
        self.write_reports()
        with self.assertRaisesRegex(EvidenceError, "claims or dependencies"):
            self.audit()

    def test_replacing_both_ali_copies_cannot_swap_acquisitions(self):
        self.prepare("pair")
        self.package_rows = [row.replace("increment", "decrement")
                             if "producerTK" in row else row for row in self.package_rows]
        self.write_alis()
        self.write_reports()
        with self.assertRaisesRegex(EvidenceError, "ALI task instances, direct calls or locks"):
            self.audit()

    def test_transplanted_proofs_with_correct_totals_and_matching_sarif(self):
        self.prepare("pair")
        producer = self.keys[PACKAGE + ".Producer"]
        consumer = self.keys[PACKAGE + ".Consumer"]
        for item in self.package["proof"]:
            if item["entity"] == consumer:
                item.update(entity=producer, line=9, check_line=9)
        self.write_reports()
        with self.assertRaisesRegex(EvidenceError, "checks differ from original Why"):
            self.audit()

    def test_unreported_scalar_obligation_still_in_why(self):
        self.prepare("pair")
        self.package["proof"] = [check for check in self.package["proof"]
                                 if not (check["rule"] == RANGE and check["line"] == 7)]
        self.write_reports()
        with self.assertRaisesRegex(EvidenceError, "checks differ from original Why"):
            self.audit()

    def test_sarif_cannot_change_worker_owner(self):
        self.prepare("pair")

        def wrong_owner(results):
            task = next(row for row in results if row["ruleId"] == NONTERMINATION)
            task["locations"][0]["logicalLocations"][0]["name"] = PACKAGE + ".Consumer"

        self.write_reports(wrong_owner)
        with self.assertRaisesRegex(EvidenceError, "SARIF must preserve"):
            self.audit()

    def test_exact_worker_dependency_sets(self):
        self.prepare("pair")
        worker = self.keys[PACKAGE + ".Producer"]
        other = self.keys[SINGLETON + ".Decrement"]
        for claim in self.package["assumptions"]:
            if claim["claim"]["arg"] == worker:
                for dependency in claim["assumptions"]:
                    dependency["arg"] = other
        self.write_reports()
        with self.assertRaisesRegex(EvidenceError, "claims or dependencies"):
            self.audit()

    def test_deep_work_order_and_strict_json(self):
        depth = 2500
        term = '["W_CALL",' * depth + '"end"' + ']' * depth
        parsed = task_work_order_json('{"theory_declarations":' + term + '}')
        node = parsed["theory_declarations"]
        for _ in range(depth):
            self.assertEqual(node[0], "W_CALL")
            node = node[1]
        self.assertEqual(node, "end")
        payload = {"a": [1, False, None, {}, {"α": "[],\"{}"}], "b": [1.5, []]}
        self.assertEqual(task_work_order_json(json.dumps(payload, indent=2)), payload)
        for text in ('[1,]', '{"a":0,}', '[1 2]', '[1}', '{"a":}', '{"a" 0}', '[] []',
                     '{false:1}', '[', '["x"', '{}x', '{"a":1,"\\u0061":2}'):
            with self.subTest(text=text), self.assertRaises((EvidenceError, json.JSONDecodeError)):
                task_work_order_json(text)

    def test_worker_assertion_cannot_be_assumed_or_untyped(self):
        self.prepare("single")
        self.write_reports()
        path = self.reports / (STEM + "__producerTK.gnat-json")
        original = path.read_text()
        for kind in (2, True, None):
            with self.subTest(kind=kind):
                tree = json.loads(original)
                assertion = tree["theory_declarations"][0][3][0][9][0]
                if kind is None:
                    assertion.pop()
                else:
                    assertion[4] = kind
                self.write(path.name, tree)
                with self.assertRaisesRegex(EvidenceError, "ceiling Why assertion"):
                    self.audit()
        tree = json.loads(original)
        tree["theory_declarations"][0][3][0][7][4][4][3] = True
        self.write(path.name, tree)
        with self.assertRaisesRegex(EvidenceError, "nontermination Why"):
            self.audit()

    def test_indexed_headers_and_call_order_even_when_phases_match(self):
        self.prepare("single")
        self.write_reports()
        path = self.reports / (STEM + "~1.ali")
        original = path.read_text()
        unit, spec, dependency, version = original.splitlines()[:4]
        direct, lock = ["GG " + row for row in self.package_rows[-2:]]
        for old, new in ((version, "D\n" + version),
                         (version, "GG EK_TASK_INSTANCE bogusTK bogus 1\n" + version),
                         (dependency, dependency + "\nD " + SPEC + " bad"),
                         (unit, unit.rsplit(" ", 1)[0]),
                         (spec + "\n" + dependency, dependency + "\n" + spec),
                         (version, version[:-1] + "1" * 4108),
                         (direct + "\n" + lock, lock + "\n" + direct)):
            with self.subTest(old=old):
                changed = original.replace(old, new)
                self.assertNotEqual(original, changed)
                path.write_text(changed)
                (self.reports / "phase1" / path.name).write_text(changed)
                with self.assertRaises(EvidenceError):
                    self.audit()

    def test_long_worker_uses_full_theory_inside_shortened_file(self):
        self.prepare("single")
        worker = "Persistent_Worker_" + "W" * 50
        for snapshots in self.sources[1:]:
            snapshots.write_text(snapshots.read_text().replace("Producer", worker))
        old_symbol = STEM + "__producerTK"
        symbol = STEM + "__" + worker.lower() + "TK"
        old_file = self.reports / (old_symbol + ".gnat-json")
        tree = json.loads(old_file.read_text())
        tree["theory_declarations"][0][4] = symbol + "__task_body"
        old_file.unlink()
        self.write(hashlib.sha1(symbol.encode("ascii")).hexdigest()[:20] + "-" + symbol[-33:] + ".gnat-json",
                   tree)
        self.package_rows = [row.replace(old_symbol, symbol).replace("producer 1", worker.lower() + " 1")
                             for row in self.package_rows]
        self.package["entities"][f" {self.keys[PACKAGE + '.Producer']}"]["name"] = PACKAGE + "." + worker
        self.write_alis()
        self.write_reports()
        self.assertEqual(self.audit()["units"], 6)


def ceiling_assertion(term):
    return ["W_ASSERT", 0, 0, term, 1]


if __name__ == "__main__":
    unittest.main()
