"""Source-bound native audits of the #547 task .spark records and mutations."""

from copy import deepcopy
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from tests import entry_fixtures, mailbox_fixtures, periodic_fixtures, scalar_worker_fixtures
from scripts.platforms import alire_command, native_layout, tool_environment


CASES = Path(__file__).resolve().parents[1] / "docs/evidence/static-tasks-547-20261215/cases"
PACKAGE = "Protected_Example"
OBJECT = PACKAGE + ".Counter"
SPEC = "protected_example.ads"
BODY = "protected_example.adb"
CEILING = "VC_CEILING_PRIORITY_PROTOCOL"
NONTERMINATION = "VC_TASK_TERMINATION"
EFFECTS = "CLAIM_EFFECTS"
AORTE = "CLAIM_AORTE"
CEILING_TEXT = f'ceiling priority protocol is respected for "{OBJECT}"'

# Compact fixture data from the indexed Linux probes. Keep the per-report
# numeric keys and physical points, omitting timing, statistics and tree data.
# Each row has package and singleton keys, then operations (key, name, spec
# line, range-check line or None) and workers (key, name, spec line, target).
ROWS = {
    "pair": (5, 6, [(1, "Increment", 4, 7), (3, "Decrement", 5, 13)],
             [(2, "Producer", 9, 1), (4, "Consumer", 10, 3)]),
    "single": (3, 4, [(1, "Increment", 4, 7)], [(2, "Producer", 8, 1)]),
    "shared": (4, 5, [(1, "Increment", 4, 7)], [(3, "Producer", 8, 1), (2, "Other", 9, 1)]),
    "null": (2, 3, [(4, "Increment", 4, None)], [(1, "Producer", 8, 4)]),
    "advisory": (3, 4, [(1, "Increment", 4, None)], [(2, "Producer", 8, 1)]),
}


def sources(case):
    fixture = "single" if case in ("null", "advisory") else case
    path = CASES / (fixture + "-production-io") / "src"
    spec, body, main = ((path / name).read_text(encoding="ascii") for name in (SPEC, BODY, "main.adb"))
    if fixture != case:
        spec = spec.replace("Integer range 0 .. 100 := 0", "Boolean := False")
        first = body.index("      begin")
        last = body.index("      end Increment;")
        action = ("      begin\n         null;\n" if case == "null" else
                  "         Unused : Boolean := True;\n      begin\n         Value := True;\n         Value := False;\n")
        body = body[:first] + action + body[last:]
    return spec, body, main


def entity(name, line, column, file=SPEC):
    return dict(name=name, sloc=[dict(file=file, line=line, column=column)])


def claim(owner, predicate, dependencies=()):
    return dict(claim=dict(arg=owner, predicate=predicate),
                assumptions=[dict(arg=target, predicate=token) for target, token in dependencies])


def check(owner, rule, file, line, col, message):
    return dict(entity=owner, rule=rule, severity="info", how_proved="prover",
                message=dict(text=message), unproved_status=dict(status="unknown"), check_tree={},
                file=file, line=line, col=col, check_file=file, check_line=line, check_col=col)


def report(case="pair", scope="package"):
    result = dict(progress="PROGRESS_PROOF", stop_reason="STOP_REASON_NONE",
                  skip_flow_proof=[], skip_proof=[], pragma_assume=[], warn_error=[], flow=[],
                  proof=[], entities={}, assumptions=[])
    entities, claims, proof = (result[key] for key in ("entities", "assumptions", "proof"))
    if scope == "main":
        entities[" 1"] = entity("Main", 2, 11, "main.adb")
        claims.append(claim(1, EFFECTS))
    else:
        package, singleton, actions, workers = ROWS[case]
        entities[f" {package}"] = entity(PACKAGE, 1, 9)
        entities[f" {singleton}"] = entity(OBJECT, 3, 14)
        claims.extend([claim(package, AORTE), claim(singleton, AORTE)])
        for key, name, line, update in actions:
            entities[f" {key}"] = entity(OBJECT + "." + name, line, 17)
            claims.append(claim(key, AORTE))
            if case == "advisory":
                result["flow"].append(dict(entity=key, rule="INEFFECTIVE", severity="warning",
                                           how_proved="flow", file=BODY, line=7, col=16, check_tree={},
                                           message=dict(text="unused assignment"),
                                           unproved_status=dict(status="unknown")))
            else:
                claims.append(claim(key, EFFECTS))
            if update is not None:
                proof.append(check(key, "VC_RANGE_CHECK", BODY, update, 28, "range check proved"))
        for key, name, line, target in workers:
            entities[f" {key}"] = entity(PACKAGE + "." + name, line, 9)
            claims.append(claim(key, EFFECTS, [(target, EFFECTS)]))
            claims.append(claim(key, AORTE, [(target, EFFECTS), (target, AORTE)]))
            proof.append(check(key, CEILING, SPEC, line, 9, CEILING_TEXT))
            proof.append(check(key, NONTERMINATION, SPEC, line, 9, "nontermination of task proved"))
    result["spark"] = dict.fromkeys(entities, "all")
    return result


def worker_record(data, owner, rule):
    record, = (r for r in data["proof"] if r["entity"] == owner and r["rule"] == rule)
    return record


def dependencies(data, owner, predicate):
    refs, = (c["assumptions"] for c in data["assumptions"] if c["claim"] == dict(arg=owner, predicate=predicate))
    return refs


class StaticTaskReports(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build = tempfile.TemporaryDirectory(prefix="silver-static-task-reports-")
        cls.addClassCleanup(build.cleanup)
        directory = Path(build.name)
        host = native_layout()
        project = directory / "probe.gpr"
        project.write_text(f'''with "{host.root / 'silver.gpr'}";
project Probe is
   for Source_Dirs use ("{host.root / 'tests'}");
   for Object_Dir use "obj";
   for Exec_Dir use ".";
   for Main use ("static_task_report_probe.adb");
   package Compiler is
      for Default_Switches ("Ada") use ("-gnat2022", "-gnata", "-gnato");
   end Compiler;
end Probe;
''')
        built = subprocess.run(alire_command(host, "exec", "--", "gprbuild", "-P", project,
                                             "-j1", "-p", "-XSILVER_HOST=" + host.key),
                               cwd=host.context, env=tool_environment(host), capture_output=True,
                               text=True, timeout=240)
        if built.returncode:
            raise AssertionError(built.stdout + built.stderr)
        cls.probe = directory / "static_task_report_probe"
        cls.path = directory / "input.spark"

    def audit(self, data, accepted, case="pair", scope="package", units=None):
        text = json.dumps(data) if isinstance(data, dict) else data
        self.path.write_text(text, encoding="ascii")
        run = subprocess.run([self.probe, scope, self.path, *(units or sources(case))],
                             capture_output=True, text=True, timeout=30)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(run.stdout.strip(), str(accepted).upper(), run.stderr)

    def test_scalar_worker_reports(self):
        for case, record in scalar_worker_fixtures.RECORDS.items():
            units = scalar_worker_fixtures.units(case)
            for scope, name in (("package", "protected_example"), ("main", "main")):
                raw = scalar_worker_fixtures.blob(record["reports"][name + "~1.spark"])
                with self.subTest(case=case, scope=scope):
                    self.audit(raw.decode("ascii"), True, scope=scope, units=units)
            for label, data in scalar_worker_fixtures.invalid_reports(case, with_work_orders=False):
                with self.subTest(case=case, label=label):
                    self.audit(data, False, units=units)

    def test_periodic_mailbox_ownership(self):
        for order in mailbox_fixtures.ORDERS:
            units = mailbox_fixtures.units(order)
            reports = mailbox_fixtures.RECORDS[order]["reports"]
            for scope, name in (("package", "protected_example"), ("main", "main")):
                raw = mailbox_fixtures.blob(reports[name + "~1.spark"])
                self.audit(raw.decode("ascii"), True, units=units, scope=scope)
            for label, data in mailbox_fixtures.invalid_reports(order):
                with self.subTest(order=order, label=label):
                    self.audit(data, False, units=units)

    def test_periodic_dependencies_and_range_sites(self):
        for case in periodic_fixtures.ACCEPTED:
            main, spec, body = (data.decode("ascii") for data in periodic_fixtures.originals(case).values())
            for scope, name in (("package", spec.split()[1].lower()), ("main", "main")):
                with self.subTest(case=case, scope=scope):
                    digest = periodic_fixtures.RECORDS[case]["reports"][name + "~1.spark"]
                    self.audit(periodic_fixtures.blob(digest).decode("ascii"), True,
                               scope=scope, units=(spec, body, main))
        main, spec, body = (data.decode("ascii") for data in periodic_fixtures.originals().values())
        for label, data in periodic_fixtures.invalid_reports():
            with self.subTest(label=label):
                self.audit(data, False, units=(spec, body, main))

    def test_entry_claims_and_action_sites(self):
        case = entry_fixtures.RECORDS["mailbox2"]
        units = tuple(entry_fixtures.blob(case["inputs"][name]).decode("ascii")
                      for name in (SPEC, BODY, "main.adb"))
        raw = entry_fixtures.blob(case["reports"][PACKAGE.lower() + "~1.spark"])
        self.audit(raw.decode("ascii"), True, units=units)
        data = json.loads(raw)
        names = {v["name"].split(".")[-1]: int(k) for k, v in data["entities"].items()}
        record, = (r for r in data["proof"] if r["rule"] == "VC_RANGE_CHECK")
        self.assertEqual(record["entity"], names["Take"])
        record["entity"] = names["Signal"]
        self.audit(data, False, units=units)
        for predicate in (AORTE, EFFECTS):
            data = json.loads(raw)
            claim, = (r for r in data["assumptions"]
                      if r["claim"] == {"arg": names["Take"], "predicate": predicate})
            data["assumptions"].remove(claim)
            self.audit(data, False, units=units)

    def test_original_inventory_and_claim_shapes(self):
        for case in ROWS:
            for scope in ("package", "main"):
                with self.subTest(case=case, scope=scope):
                    self.audit(report(case, scope), True, case, scope)

    def test_order_case_and_projected_tree_contents(self):
        data = report()
        data["proof"].reverse()
        data["assumptions"].reverse()
        dependencies(data, 2, AORTE).reverse()
        data["entities"][" 2"]["name"] = "protected_example.PRODUCER"
        record = worker_record(data, 2, CEILING)
        record["message"]["text"] = CEILING_TEXT.replace(OBJECT, OBJECT.upper())
        # The file exceeds the probe's 64 KiB buffer. Only an immediate
        # check_tree is discarded, and the following fields remain visible.
        record["check_tree"] = {"note": "x" * 80_000, "severity": "high", "entity": 4}
        self.audit(data, True)
        record["check_col"] = 10
        self.audit(data, False)

    def test_proof_pair_must_belong_to_each_worker(self):
        for case in ("pair", "shared"):
            first, second = (w[0] for w in ROWS[case][3])
            for rule in (CEILING, NONTERMINATION):
                for change in ("missing", "duplicate", "other owner", "other position"):
                    with self.subTest(case=case, rule=rule, change=change):
                        data = report(case)
                        record = worker_record(data, first, rule)
                        if change == "missing":
                            data["proof"].remove(record)
                        elif change == "duplicate":
                            data["proof"].append(record)
                        elif change == "other owner":
                            record["entity"] = second
                        else:
                            record["line"] = record["check_line"] = worker_record(data, second, rule)["line"]
                        self.audit(data, False, case)
            # Replace both records, preserving the total and the rule counts.
            data = report(case)
            for rule in (CEILING, NONTERMINATION):
                worker_record(data, first, rule).update(worker_record(data, second, rule))
            self.audit(data, False, case)

    def test_proof_sites_messages_and_provenance(self):
        for rule in (CEILING, NONTERMINATION):
            for field, value in (("check_file", BODY), ("check_line", 10), ("check_col", 8),
                                 ("file", BODY), ("line", 10), ("col", 8), ("entity", 6),
                                 ("message", dict(text="termination of task proved")),
                                 ("severity", "high"), ("how_proved", "trivial"),
                                 ("unproved_status", dict(status="unproved")), ("suppressed", ""),
                                 ("justification", "manual"), ("justified", False),
                                 ("annot_kind", "False_Positive"), ("justif_msg", "reason"),
                                 ("rule", "VC_SUBPROGRAM_TERMINATION")):
                with self.subTest(rule=rule, field=field):
                    data = report()
                    worker_record(data, 2, rule)[field] = value
                    self.audit(data, False)
        for name in ("Other.Counter", "Protected_Example.Consumer", "Protected_ExampleCounter"):
            with self.subTest(subject=name):
                data = report()
                worker_record(data, 2, CEILING)["message"]["text"] = CEILING_TEXT.replace(OBJECT, name)
                self.audit(data, False)
        data = report()
        del worker_record(data, 2, NONTERMINATION)["check_line"]
        self.audit(data, False)

    def test_progress_assumptions_and_coverage(self):
        for field in ("skip_flow_proof", "skip_proof", "pragma_assume", "warn_error"):
            with self.subTest(field=field):
                data = report()
                data[field].append({"entity": 2})
                self.audit(data, False)
        for field in ("progress", "stop_reason"):
            with self.subTest(field=field):
                self.audit(dict(report(), **{field: "STOPPED"}), False)
        for key in report()["entities"]:
            for mapping in ("entities", "spark"):
                with self.subTest(key=key, mapping=mapping):
                    data = report()
                    del data[mapping][key]
                    self.audit(data, False)
        data = report()
        data["spark"][" 2"] = "spec"
        self.audit(data, False)
        data = report()
        data["entities"][" 7"] = data["entities"][" 2"]
        data["spark"][" 7"] = "all"
        self.audit(data, False)
        for change in ("name", "file", "line", "column"):
            with self.subTest(change=change):
                data = report()
                owner = data["entities"][" 2"]
                if change == "name":
                    owner["name"] = "Protected_Example.Other"
                else:
                    owner["sloc"][0][change] = {"file": BODY, "line": 10, "column": 10}[change]
                self.audit(data, False)

    def test_claims_are_unique_complete_and_owner_specific(self):
        for i, entry in enumerate(report()["assumptions"]):
            for change in ("missing", "duplicate", "wrong owner"):
                with self.subTest(claim=entry["claim"], change=change):
                    data = report()
                    claims = data["assumptions"]
                    if change == "missing":
                        del claims[i]
                    elif change == "duplicate":
                        claims.append(claims[i])
                    else:
                        claims[i]["claim"]["arg"] = 4 if entry["claim"]["arg"] == 2 else 2
                    self.audit(data, False)
        for token in (EFFECTS, AORTE):
            for change in ("empty", "swapped targets", "duplicate", "post", "task dependency"):
                with self.subTest(token=token, change=change):
                    data = report()
                    left, right = (dependencies(data, k, token) for k in (2, 4))
                    if change == "empty":
                        left.clear()
                    elif change == "swapped targets":
                        for ref in left + right:
                            ref["arg"] = 3 if ref["arg"] == 1 else 1
                    elif change == "duplicate":
                        left.append(left[0])
                    elif change == "post":
                        left[0]["predicate"] = "CLAIM_POST"
                    else:
                        left[0]["arg"] = 4
                    self.audit(data, False)
        for missing in (0, 1):
            data = report()
            del dependencies(data, 2, AORTE)[missing]
            self.audit(data, False)
        for owner in (1, 5, 6):
            data = report()
            dependencies(data, owner, AORTE).append(dict(arg=1, predicate=EFFECTS))
            self.audit(data, False)

    def test_binding_comes_from_original_units(self):
        spec, body, main = sources("pair")
        swapped = body.replace("Counter.Increment", "TEMP").replace(
            "Counter.Decrement", "Counter.Increment").replace("TEMP", "Counter.Decrement")
        self.audit(report(), False, units=(spec, swapped, main))
        data = report()
        for entry in data["assumptions"]:
            for ref in entry["assumptions"]:
                ref["arg"] = 3 if ref["arg"] == 1 else 1
        self.audit(data, True, units=(spec, swapped, main))
        moved = spec.replace("   task Producer;", "\ttask Producer;")
        self.audit(report(), False, units=(moved, body, main))
        data = report()
        data["entities"][" 2"]["sloc"][0]["column"] = 14
        for rule in (CEILING, NONTERMINATION):
            record = worker_record(data, 2, rule)
            record["col"] = record["check_col"] = 14
        self.audit(data, True, units=(moved, body, main))

    def test_operation_safety_and_flow_warning_owner(self):
        for change in ("failed", "wrong action", "worker", "second site"):
            with self.subTest(change=change):
                data = report()
                check_record = data["proof"][0]
                check_record.update({"failed": dict(severity="high"), "wrong action": dict(entity=3),
                                     "worker": dict(entity=2), "second site": dict(check_line=13)}[change])
                self.audit(data, False)
        for change in ("lost advisory", "extra effects", "wrong owner", "moved site", "different message"):
            with self.subTest(change=change):
                data = report("advisory")
                warning, = data["flow"]
                if change == "lost advisory":
                    data["flow"].clear()
                elif change == "extra effects":
                    data["assumptions"].append(claim(1, EFFECTS))
                elif change == "wrong owner":
                    warning["entity"] = 2
                elif change == "moved site":
                    warning["line"] = 13
                else:
                    warning["message"]["text"] = "not proved"
                self.audit(data, False, "advisory")

    def test_main_has_no_acquisition_imports_or_proof(self):
        original = report(scope="main")
        for change in ("missing", "duplicate", "aorte", "call", "import", "proof", "warning"):
            with self.subTest(change=change):
                data = deepcopy(original)
                if change == "missing":
                    data["assumptions"].clear()
                elif change == "duplicate":
                    data["assumptions"].append(claim(1, EFFECTS))
                elif change == "aorte":
                    data["assumptions"] = [claim(1, AORTE)]
                elif change == "call":
                    dependencies(data, 1, EFFECTS).append(dict(arg=1, predicate=EFFECTS))
                elif change == "import":
                    data["entities"][" 2"] = entity(OBJECT + ".Increment", 4, 17)
                elif change == "proof":
                    data["proof"].append(check(1, CEILING, "main.adb", 2, 11, CEILING_TEXT))
                else:
                    data["flow"].append(report("advisory")["flow"][0])
                self.audit(data, False, scope="main")


if __name__ == "__main__":
    unittest.main()
