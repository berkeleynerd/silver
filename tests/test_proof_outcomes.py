"""Exercise unsuccessful GNATprove reports through the production Silver driver."""
from __future__ import annotations

import gzip
import json
import lzma
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
import textwrap
import unittest

from scripts.bootstrap import prepare_context
from scripts.platforms import HostLayout, alire_command, tool_environment
from tests import entry_fixtures
from tests.test_output_integrity import LIBRARIES
from tests.test_silver import CANONICAL, HOST, PROTECTED_CONFIGURATION, ROOT


MAIN = "main~1.spark"
PROJECT = "program.gpr"
RUNTIME_REPORTS = ("silver_io.spark", "silver_output_libc.spark", "silver_arguments.spark",
                   "silver_runtime.spark")
INPUT_REPORTS = ("silver_io-input.spark", "silver_input_libc.spark")
INPUT_SOURCES = ("silver_io-input.ads", "silver_io-input.adb", "silver_input_libc.ads")
PROOF_FAILURE = "Verification did not succeed for admitted Silver. No build attempted."


def archive(directory: str) -> dict:
    with lzma.open(ROOT / "docs/evidence" / directory / "records.json.xz", "rt", encoding="utf-8") as stream:
        return json.load(stream)


def goal(attempts: dict[str, str], **transformations) -> dict:
    return {"proof_attempts": {prover: {"result": result, "steps": 1, "time": 0.001}
                              for prover, result in attempts.items()},
            "transformations": transformations}


def producer_report(**fields) -> bytes:
    data = dict(entities={" 1": {"name": "Main", "sloc": [{"file": "main.adb", "line": 1, "column": 11}]}},
                spark={" 1": "all"}, assumptions=[], proof=[], flow=[], warn_error=[], pragma_assume=[],
                skip_proof=[], skip_flow_proof=[],
                progress="PROGRESS_PROOF", stop_reason="STOP_REASON_NONE")
    data.update(fields)
    return json.dumps(data).encode("ascii")


def report(*goals: dict, **fields) -> bytes:
    check = dict(file="main.adb", check_file="main.adb", rule="VC_ASSERT", severity="medium", how_proved="prover",
                 check_tree=goals, unproved_status={"status": "unknown"})
    check.update(fields)
    return producer_report(proof=[check])


class ProofOutcomeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        temporary = tempfile.TemporaryDirectory(prefix="silver-proof-outcomes-")
        cls.addClassCleanup(temporary.cleanup)
        cls.directory = Path(temporary.name).resolve()
        cls.host = HostLayout(cls.directory / "installation with spaces", HOST.key)
        cls.host.root.mkdir()
        (cls.host.root / "src").symlink_to(ROOT / "src", target_is_directory=True)
        for name in ("alire.toml", "silver.gpr", "proof/silver_proof_containers.gpr"):
            target = cls.host.root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, target)
        prepare_context(cls.host)
        built = subprocess.run(
            alire_command(HOST, "exec", "--", "gprbuild", "-P", cls.host.root / "silver.gpr",
                          "-XSILVER_HOST=" + HOST.key, "-p", "-j1", "silver.adb"),
            cwd=HOST.context, env=tool_environment(HOST), capture_output=True, text=True, timeout=240)
        if built.returncode:
            raise AssertionError(built.stdout + built.stderr)

        # The driver and admission logic are real. Only Alire's external proof
        # and build commands are fixtures. The latter exposes accidental builds.
        alr = cls.host.alr
        alr.parent.mkdir(parents=True, exist_ok=True)
        alr.write_text("#!" + sys.executable + "\n" + textwrap.dedent('''\
            import json
            from pathlib import Path
            import shutil
            import sys

            root = Path(__file__).resolve().parents[4]
            run = Path((root / "current-case").read_text())
            scenario = json.loads((run / "scenario.json").read_text())
            tool = Path(sys.argv[sys.argv.index("--") + 1]).name
            project = Path(sys.argv[sys.argv.index("-P") + 1])
            if not project.is_absolute() or not project.is_file():
                raise SystemExit("driver did not supply its snapshot project")
            workspace = project.parent
            if tool == "gnatprove":
                (run / "workspace").write_text(str(workspace))
                shutil.copytree(run / "reports", workspace / "obj/gnatprove")
                for name in scenario["changed"]:
                    path = workspace / name
                    raw = path.read_bytes()
                    (run / "before" / name).write_bytes(raw)
                    first = next(i for i in range(len(raw)) if raw[i:i + 1].isalpha())
                    path.write_bytes(raw[:first] + raw[first:first + 1].swapcase() + raw[first + 1:])
                for name in scenario["removed"]:
                    (workspace / name).unlink()
                raise SystemExit(scenario["status"])
            if tool == "gprbuild":
                (run / "build-invoked").touch()
                executable = workspace / "bin/main"
                executable.parent.mkdir(exist_ok=True)
                executable.write_text("#!/bin/sh\\nprintf '%s\\\\n' 'fixture executable ran'\\n")
                executable.chmod(0o755)
            else:
                raise SystemExit("unexpected external tool")
            '''), encoding="utf-8")
        alr.chmod(0o755)

        retained = archive("driver-712-20261220")
        edge = retained["trials"]["control/edge"]
        cls.edge_source = edge["source"].encode("ascii")
        cls.edge_reports = {k: v.encode("ascii") for k, v in edge["files"].items() if k.endswith(".spark")}
        proof = retained["proof"]
        cls.real_failures = {name: proof[name]["silver.spark"].encode("utf-8")
                             for name in ("driver", "recheck")}
        paired = archive("segmented-positions-20261220/paired")
        cls.bad_range = paired["bad"]["obj/gnatprove/p.spark"].encode("utf-8")
        cls.null_report = paired["null"]["obj/gnatprove/main.spark"].encode("utf-8")

    def replay(self, reports: dict[str, bytes], *, sources: dict[str, bytes] | None = None,
               changed: tuple[str, ...] = (), removed: tuple[str, ...] = (),
               status: int = 17, command: str = "run", audit_success: bool = False,
               unwritable_stdout: bool = False) -> list[str]:
        with tempfile.TemporaryDirectory(dir=self.directory) as temporary:
            run = Path(temporary)
            author = run / "author"
            author.mkdir()
            originals = {"main.adb": CANONICAL} if sources is None else sources
            for name, raw in originals.items():
                (author / name).write_bytes(raw)
            (run / "reports").mkdir()
            for name, raw in reports.items():
                (run / "reports" / name).write_bytes(raw)
            (run / "before").mkdir()
            (run / "scenario.json").write_text(json.dumps(dict(status=status, changed=changed, removed=removed)))
            (self.host.root / "current-case").write_text(str(run))
            with (run / "scenario.json").open("rb") as read_only:
                result = subprocess.run([self.host.compiler / "bin/silver", command, author / "main.adb"],
                                        cwd=run, stdout=read_only if unwritable_stdout else subprocess.PIPE,
                                        stderr=subprocess.PIPE, text=True, timeout=30)
            output = (result.stdout or "") + result.stderr
            lines = output.splitlines()
            self.assertEqual(result.returncode, 0 if audit_success else 3, output)
            self.assertTrue((run / "workspace").is_file(), output)
            workspace = Path((run / "workspace").read_text())
            self.assertEqual(workspace.parent, self.host.artifacts)
            self.addCleanup(shutil.rmtree, workspace)
            self.assertEqual((run / "build-invoked").is_file(), audit_success, output)
            self.assertEqual((workspace / "bin/main").is_file(), audit_success, output)
            self.assertEqual("Executable:" in output, audit_success, output)
            self.assertEqual("fixture executable ran" in lines, audit_success and command == "run", output)
            if not audit_success:
                self.assertNotIn("Execution completed successfully.", output)
            if status and not unwritable_stdout:
                self.assertIn(PROOF_FAILURE, lines)
                self.assertIn("Proof command cause undetermined.", lines)
                self.assertFalse(any(line.startswith(("System resource", "System errno")) for line in lines))
                self.assertIn(f"Raw system status: {status << 8}", lines)
                self.assertIn(f"Verification workspace: {workspace}", lines)
                proof_command, = (line for line in lines if line.startswith("Verification command: "))
                arguments = shlex.split(proof_command.removeprefix("Verification command: "))
                self.assertEqual(Path(arguments[arguments.index("--") + 1]).name, "gnatprove")
                self.assertEqual(Path(arguments[arguments.index("-P") + 1]), workspace / PROJECT)
                self.assertIn("--checks-as-errors=on", arguments)
            elif not status:
                self.assertFalse(any(line.startswith("Verification workspace:") for line in lines), output)

            self.assertEqual({path.name: path.read_bytes() for path in author.iterdir()}, originals)
            for name, raw in originals.items():
                if name not in (*changed, *removed):
                    self.assertEqual((workspace / name).read_bytes(), raw)
            for name in changed:
                before = (run / "before" / name).read_bytes()
                after = (workspace / name).read_bytes()
                self.assertEqual(len(before), len(after))
                self.assertNotEqual(before, after)
                self.assertEqual(before.lower(), after.lower())
                if name in originals:
                    self.assertEqual(before, originals[name])
                elif name == "ravenscar.adc":
                    self.assertEqual(before, PROTECTED_CONFIGURATION)
                elif name in (*LIBRARIES, *INPUT_SOURCES):
                    self.assertEqual(before, (ROOT / "src" / name).read_bytes())
            for name in removed:
                self.assertFalse((workspace / name).exists())
            retained = workspace / "obj/gnatprove"
            self.assertEqual({path.name: path.read_bytes() for path in retained.iterdir()}, reports)
            return lines

    def assert_reports(self, lines: list[str], expected: dict[str, str]) -> None:
        self.assertCountEqual([line for line in lines if line.startswith("Report ")],
                              [f"Report {name}: {result}" for name, result in expected.items()])

    def assert_snapshots(self, lines: list[str], *, matched: tuple[str, ...],
                         changed: tuple[str, ...] = (), unreadable: tuple[str, ...] = ()) -> None:
        self.assertCountEqual([line for line in lines if line.startswith("Snapshot ")],
                              [f"Snapshot {state}: {name}"
                               for state, names in (("matched", matched), ("changed", changed),
                                                    ("unreadable", unreadable))
                               for name in names])

    def test_real_step_and_time_limit_reports(self) -> None:
        # These unsuccessful compiler proofs have unattempted siblings, ordinary
        # limits and a nested CE attempt. Proofs of other goals do not erase them.
        for name, raw in self.real_failures.items():
            with self.subTest(record=name):
                lines = self.replay({MAIN: raw, "silver_io.spark": self.null_report}, command="compile")
                limit = "step-limit" if name == "driver" else "timeout"
                self.assert_reports(lines, {MAIN: f"read missing foreign-source {limit} proved-goal ce-search"})
                self.assert_snapshots(lines, matched=("main.adb", PROJECT))

    def test_retained_mixed_limit_row(self) -> None:
        # Keep the original compiler location so this replay also exercises
        # the source mismatch independently of both ordinary solver limits.
        path = ROOT / "docs/evidence/boolean-objects-20261030/full-native-failed-194142"
        with gzip.open(path / "silver_output_profile.spark.gz", "rt", encoding="utf-8") as stream:
            row, = (record for record in json.load(stream)["proof"]
                    if record["line"] == 3395 and record["rule"] == "VC_PRECONDITION")
        lines = self.replay({MAIN: producer_report(proof=[row])})
        self.assert_reports(lines, {MAIN: "read foreign-source timeout memory-limit ce-search"})

    def test_real_application_and_swapped_reports(self) -> None:
        sources = {"main.adb": self.edge_source}
        expected = {MAIN: "read proved-goal", "silver_io.spark": "read proved-goal",
                    "silver_arguments.spark": "read proved-goal", "silver_runtime.spark": "read",
                    "silver_output_libc.spark": "read"}
        self.assert_reports(self.replay(self.edge_reports, sources=sources), expected)
        swapped = self.edge_reports.copy()
        io = "silver_io.spark"
        swapped[MAIN], swapped[io] = swapped[io], swapped[MAIN]
        expected[MAIN] = expected[io] = "read foreign-source proved-goal"
        self.assert_reports(self.replay(swapped, sources=sources), expected)

    def test_unprotected_package_has_no_configuration_snapshot(self) -> None:
        sources = {p.name: p.read_bytes() for p in (ROOT / "samples/package_counter").glob("*.ad?")}
        lines = self.replay({}, sources=sources)
        self.assert_snapshots(lines, matched=(*sources, PROJECT, *LIBRARIES))
        self.assert_reports(lines, {name: "unavailable" for name in (MAIN, "counter~1.spark", *RUNTIME_REPORTS)})

    def test_incomplete_coverage_and_check_origin_survive_mixed_results(self) -> None:
        raw = json.loads(report(goal({"CVC5": "Timeout"})))
        for mode in ("spec", "none", "invalid"):
            with self.subTest(coverage=mode):
                raw["spark"][" 1"] = mode
                self.assert_reports(self.replay({MAIN: json.dumps(raw).encode()}), {MAIN: "read missing timeout"})
        foreign = report(goal({"CVC5": "Timeout"}), check_file="different.adb")
        self.assert_reports(self.replay({MAIN: foreign}), {MAIN: "read foreign-source timeout"})
        original = json.loads(self.edge_reports[MAIN])
        del original["proof"][0]["check_file"]
        self.assert_reports(self.replay({MAIN: json.dumps(original).encode()}),
                            {MAIN: "read missing proved-goal"})

    def test_mixed_defects_retain_all_selected_package_and_runtime_evidence(self) -> None:
        sources = {name: entry_fixtures.blob(entry_fixtures.RECORDS["mailbox2"]["inputs"][name])
                   for name in entry_fixtures.AUTHOR}
        changed = ("main.adb", "protected_example.ads", PROJECT, "ravenscar.adc", "silver_io.adb")
        removed = ("protected_example.adb", "silver_runtime.ads")
        outcomes = {MAIN: report(goal({"CVC5": "Timeout"})), "protected_example~1.spark": self.bad_range,
                    "silver_io.spark": self.null_report, "silver_arguments.spark": b'{"proof": [',
                    "silver_runtime.spark": report(goal({"Z3": "High failure (signaled)"}))}
        lines = self.replay(outcomes, sources=sources, changed=changed, removed=removed)
        self.assert_snapshots(lines, matched=("silver_io.ads", "silver_output_libc.ads",
                                             "silver_arguments.ads", "silver_arguments.adb"),
                              changed=changed, unreadable=removed)
        self.assert_reports(lines, {MAIN: "read timeout",
                                   "protected_example~1.spark": "read foreign-source unproved proved-goal ce-search",
                                   "silver_io.spark": "read foreign-source", "silver_output_libc.spark": "unavailable",
                                   "silver_arguments.spark": "incomplete",
                                   "silver_runtime.spark": "read missing foreign-source unproved"})

    def test_line_input_reports_and_snapshots_are_selected(self) -> None:
        original = (ROOT / "samples/lantern_tower.adb").read_bytes()
        changed = ("silver_io-input.adb",)
        removed = ("silver_input_libc.ads",)
        lines = self.replay({name: self.null_report for name in (MAIN, *RUNTIME_REPORTS, *INPUT_REPORTS)},
                            sources={"main.adb": original}, changed=changed, removed=removed)
        self.assert_snapshots(lines, matched=("main.adb", PROJECT, *LIBRARIES, INPUT_SOURCES[0]),
                              changed=changed, unreadable=removed)
        imports = ("silver_runtime.spark", "silver_output_libc.spark", "silver_input_libc.spark")
        expected = {name: ("read missing foreign-source" if name in imports else "read foreign-source")
                    for name in (*RUNTIME_REPORTS, *INPUT_REPORTS)}
        self.assert_reports(lines, {MAIN: "read", **expected})

    def test_prover_alternatives_are_local_to_each_goal(self) -> None:
        winner = goal({"CVC5": "Timeout", "Z3": "Valid", "altergo": "Unknown\n(unknown)"})
        separate = (goal({"Z3": "Out of\nmemory"}), goal({}), goal({"CVC5": "Unknown\n(sat)"}))
        for checks, expected in (((winner,), "read proved-goal"),
                                 ((winner, *separate), "read missing memory-limit unproved proved-goal")):
            with self.subTest(goals=len(checks)):
                lines = self.replay({MAIN: report(*checks, severity="info" if len(checks) == 1 else "high")})
                self.assert_reports(lines, {MAIN: expected})

    def test_counterexample_search_cannot_prove_a_goal_or_supply_its_limit(self) -> None:
        for answer in ("Valid", "Timeout"):
            with self.subTest(answer=answer):
                probe = goal({"CVC5_CE": answer})
                lines = self.replay({MAIN: report(goal({}, introduce_premises=[probe]))})
                self.assert_reports(lines, {MAIN: "read missing ce-search"})

    def test_missing_attempts_and_unexplained_failures(self) -> None:
        cases = ((b"{}", "read missing"),
                 (report(), "read missing"),
                 (report(goal({"CVC5": "Unknown\n(sat)"}),
                         unproved_status={"status": "limit", "memory": True, "time": True, "steps": True}),
                  "read unproved"),
                 (producer_report(opaque={"proof_attempts": {"CVC5": {"result": "Timeout"}}}), "read"),
                 (producer_report(proof={}), "read malformed"),
                 (None, "unavailable"))
        for raw, expected in cases:
            with self.subTest(report=raw):
                lines = self.replay({} if raw is None else {MAIN: raw})
                self.assert_reports(lines, {MAIN: expected})

    def test_flow_failures_and_exclusions_are_independent_of_prover_results(self) -> None:
        valid_check = json.loads(report(goal({"CVC5": "Valid"}), severity="info"))["proof"]
        cases = ({"flow": [{"severity": "high", "rule": "UNINITIALIZED", "file": "main.adb"}]},
                 {"warn_error": [{"severity": "error"}]},
                 {"skip_proof": [1]}, {"skip_flow_proof": [1]}, {"pragma_assume": [1]})
        for defect in cases:
            with self.subTest(defect=defect):
                lines = self.replay({MAIN: producer_report(proof=valid_check, **defect)})
                self.assert_reports(lines, {MAIN: "read unproved proved-goal"})

    def test_damaged_attempts_cannot_hide_a_limit(self) -> None:
        original = report(goal({"CVC5": "Valid", "Z3": "Timeout"}))
        cases = ((original.replace(b', "steps": 1', b'', 1), "read missing timeout"),
                 (original.replace(b'"steps": 1', b'"steps": 1.5', 1), "read malformed timeout"),
                 (original.replace(b'"time": 0.001', b'"time": null', 1), "read malformed timeout"),
                 (original.replace(b'"result": "Valid"', b'"result": "Valid", "result": "Valid"'),
                  "read malformed timeout"),
                 (original.replace(b'"Z3"', b'"CVC5"'), "read malformed timeout"),
                 (report(goal({"Trivial": "Timeout"})), "read malformed missing"),
                 (report(goal({"CVC5": "Timeout"}), severity="info"), "read conflicting timeout"),
                 (report(goal({"CVC5": "Valid"})), "read conflicting proved-goal"),
                 (report(goal({"Z3": "Timeout", "CVC5": "Unknown"})), "read timeout unproved"))
        for raw, expected in cases:
            with self.subTest(record=raw):
                self.assert_reports(self.replay({MAIN: raw}), {MAIN: expected})

    def test_partial_reports_and_advisories(self) -> None:
        valid = report(goal({"Z3": "Valid"}), severity="info")
        row, = json.loads(valid)["proof"]
        warning = {"severity": "warning", "file": "main.adb", "rule": "UNUSED_VARIABLE"}
        cases = ((b'{"proof": [', "incomplete"),
                 (b'{"proof": [}', "incomplete malformed"),
                 (valid[:-1], "incomplete proved-goal"),
                 (producer_report(proof={"x": row}), "read malformed"),
                 (producer_report(progress="PROGRESS_FLOW"), "read missing"),
                 (producer_report(stop_reason="STOP_REASON_ERROR"), "read missing"),
                 (producer_report(flow=[warning], warn_error=[warning]), "read"),
                 (producer_report(entities={}, spark={}), "read missing"),
                 (producer_report(assumptions={}), "read malformed"),
                 (producer_report(assumptions=[{"claim": {}}]), "read"),
                 (producer_report(proof=[dict(row, justified=True)]), "read unproved proved-goal"),
                 (producer_report(flow=[dict(warning, suppressed="yes")]), "read unproved"),
                 (report(goal({}, introduce_premises=[goal({})])), "read missing ce-search"))
        for raw, expected in cases:
            with self.subTest(report=raw):
                self.assert_reports(self.replay({MAIN: raw}), {MAIN: expected})

    def test_nonzero_status_blocks_even_with_successful_evidence(self) -> None:
        complete = {MAIN: self.null_report}
        self.assert_reports(self.replay(complete), {MAIN: "read"})
        self.replay(complete, status=0, audit_success=True)
        lines = self.replay({}, status=0)
        self.assertIn("Verification failure for admitted Silver: missing or incomplete proof evidence.", lines)

    def test_nonzero_status_survives_failed_diagnostic_output(self) -> None:
        self.replay({MAIN: self.null_report}, unwritable_stdout=True)


if __name__ == "__main__":
    unittest.main()
