"""Exercise the native ALI reader against source inventories and paired mutations."""

from pathlib import Path
import subprocess
import tempfile
import unittest

from tests import mailbox_fixtures, periodic_fixtures, scalar_worker_fixtures
from scripts.check_evidence import EvidenceError, static_task_ali, static_task_inventory
from scripts.platforms import alire_command, native_layout, tool_environment
from tests.test_static_task_inventory import ENTRY, PAIR, SHARED, SINGLE, Sources


# Selected records from the pair probe, with insignificant whitespace normalized.
# The variants below are scanner fixtures. They do not invoke the ALI producer.
UNIT = "protected_example"
BOX = UNIT + "__counter"
INC, DEC = BOX + "T__increment", BOX + "T__decrement"
P, C = UNIT + "__producer", UNIT + "__consumer"
BODY = f"U {UNIT}%b {UNIT}.adb fc85d721 OO PK"
SPEC = f"U {UNIT}%s {UNIT}.ads dea63832 OO PK"
DEPENDENCY = f"D {UNIT}.ads 20261215013652 dea63832 {UNIT}%s"
VERSION = "QQ SPARKVERSION FSF 16.1.0"
END = "GG EK_END_MARKER"
MAIN_BODY = "U main%b main.adb c58e45c0 OO SU"
MAIN_ROOT = "GG EK_DIRECT_CALLS main 0"
SCOPE = f"GG EK_FLOW_SCOPE {P}TK FALSE FALSE FALSE FALSE TRUE {UNIT} VISIBLE_PART"
MAIN = (MAIN_BODY, DEPENDENCY, VERSION, MAIN_ROOT, SCOPE, END)
ROOT = f"GG EK_DIRECT_CALLS {UNIT} 0"
SINGLETON = f"GG EK_PROTECTED_INSTANCE {BOX} DEFAULT_PRIO"
P_INSTANCE = f"GG EK_TASK_INSTANCE {P}TK {P} 1"
C_INSTANCE = f"GG EK_TASK_INSTANCE {C}TK {C} 1"
INC_ROOT = f"GG EK_DIRECT_CALLS {INC} 0"
DEC_ROOT = f"GG EK_DIRECT_CALLS {DEC} 0"
P_CALL = f"GG EK_DIRECT_CALLS {P}TK 1 {INC}"
C_CALL = f"GG EK_DIRECT_CALLS {C}TK 1 {DEC}"
P_LOCK = f"GG EK_LOCKING_CALL {P}TK {BOX} {INC}"
C_LOCK = f"GG EK_LOCKING_CALL {C}TK {BOX} {DEC}"
PACKAGE = (BODY, SPEC, DEPENDENCY, VERSION, P_INSTANCE, C_INSTANCE, INC_ROOT, DEC_ROOT,
           P_CALL, P_LOCK, C_CALL, C_LOCK, ROOT, SINGLETON, END)
ONE_WORKER = tuple(row for row in PACKAGE if row not in (C_INSTANCE, DEC_ROOT, C_CALL, C_LOCK))
SHARED_TARGET = tuple(row.replace(C, UNIT + "__other").replace(DEC, INC)
                      for row in PACKAGE if row != DEC_ROOT)


def change(rows, original, *replacement):
    if rows.count(original) != 1:
        raise AssertionError(f"expected one row matching {original!r}")
    i = rows.index(original)
    return rows[:i] + replacement + rows[i + 1:]


# Queue operands use the singleton name. Direct and locking calls instead
# use the protected type. Keep both spelling conventions in these controls.
QUEUE_NAME = BOX + "__decrement"
QUEUE = f"GG EK_MAX_QUEUE_LENGTH {QUEUE_NAME} 0"


def globals_row(owner, kind, calls="0"):
    return (f"GG EK_GLOBALS {owner} local FALSE {kind} ORIGIN_FLOW 0 calls_proof 0 calls 0 "
            f"calls_conditional 0 ENTRY_CALLS {calls} SUSPENDS_ON 0 UNSYNCH_ACCESSES 0")


CALLER = globals_row(C + "TK", "E_TASK_TYPE", "1 " + QUEUE_NAME)
SIGNALLER = globals_row(P + "TK", "E_TASK_TYPE")
ACTION = globals_row(DEC, "E_ENTRY")
PACKAGE_GLOBALS = globals_row(UNIT, "E_PACKAGE")
MAIN_GLOBALS = globals_row("main", "E_PROCEDURE")
ENTRY_PACKAGE = change(PACKAGE, END, QUEUE, PACKAGE_GLOBALS,
                       globals_row(INC, "E_PROCEDURE"), ACTION, CALLER, SIGNALLER, END)
ENTRY_MAIN = change(MAIN, END, MAIN_GLOBALS, END)


class StaticTaskEvidenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build = tempfile.TemporaryDirectory(prefix="silver-static-task-evidence-")
        cls.addClassCleanup(build.cleanup)
        directory = Path(build.name)
        host = native_layout()
        project = directory / "probe.gpr"
        project.write_text(f'''with "{host.root / 'silver.gpr'}";
project Probe is
   for Source_Dirs use ("{host.root / 'tests'}");
   for Object_Dir use "obj";
   for Exec_Dir use ".";
   for Main use ("static_task_evidence_probe.adb");
   package Compiler is
      for Default_Switches ("Ada") use ("-gnat2022", "-gnata", "-gnato");
   end Compiler;
end Probe;
''')
        compiled = subprocess.run(
            alire_command(host, "exec", "--", "gprbuild", "-P", project,
                          "-j1", "-p", "-XSILVER_HOST=" + host.key),
            cwd=host.context, env=tool_environment(host), capture_output=True,
            text=True, timeout=240,
        )
        if compiled.returncode:
            raise AssertionError(compiled.stdout + compiled.stderr)
        cls.probe = directory / "static_task_evidence_probe"

    def reports(self, package=PACKAGE, main=MAIN, stem=UNIT):
        files = tempfile.TemporaryDirectory(prefix="silver-task-ali-")
        self.addCleanup(files.cleanup)
        directory = Path(files.name)
        (directory / "phase1").mkdir()
        for parent in (directory, directory / "phase1"):
            for unit, rows in (("main", main), (stem, package)):
                (parent / (unit + "~1.ali")).write_bytes(("\n".join(rows) + "\n").encode())
        return directory

    def check(self, directory, expected, sources=PAIR, stem=UNIT, control="original"):
        result = subprocess.run(
            [self.probe, directory, stem, sources.specification, sources.body, sources.main, control],
            capture_output=True, text=True, timeout=30,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout.splitlines(), [str(expected).upper()])

    def test_scalar_worker_ali(self):
        for case in scalar_worker_fixtures.RECORDS:
            with tempfile.TemporaryDirectory() as temp:
                _, reports = scalar_worker_fixtures.replay(case, Path(temp))
                sources = Sources(*scalar_worker_fixtures.units(case))
                self.check(reports, True, sources)
                for valid, label, raw in scalar_worker_fixtures.ali_controls(case):
                    with self.subTest(case=case, label=label):
                        for folder in (reports, reports / "phase1"):
                            (folder / "protected_example~1.ali").write_bytes(raw)
                        self.check(reports, valid, sources)

    def test_periodic_mailbox_ali(self):
        for order in mailbox_fixtures.ORDERS:
            with tempfile.TemporaryDirectory() as temp:
                paths, reports = mailbox_fixtures.replay(order, Path(temp))
                sources = Sources(*mailbox_fixtures.units(order))
                inventory = static_task_inventory(paths)
                self.check(reports, True, sources)
                static_task_ali(reports, inventory)
                for valid, label, raw in mailbox_fixtures.ali_controls(order):
                    with self.subTest(order=order, label=label):
                        for folder in (reports, reports / "phase1"):
                            (folder / "protected_example~1.ali").write_bytes(raw)
                        self.check(reports, valid, sources)
                        if valid:
                            static_task_ali(reports, inventory)
                        else:
                            with self.assertRaises(EvidenceError):
                                static_task_ali(reports, inventory)

    def test_periodic_effects_and_phase_identity(self):
        for case in periodic_fixtures.ACCEPTED:
            with self.subTest(case=case), tempfile.TemporaryDirectory() as temp:
                paths, reports = periodic_fixtures.replay(case, Path(temp))
                main, spec, body = (p.read_text(encoding="ascii") for p in paths)
                self.check(reports, True, Sources(spec, body, main), paths[1].stem)
        with tempfile.TemporaryDirectory() as temp:
            paths, reports = periodic_fixtures.replay("guarded", Path(temp))
            main, spec, body = (p.read_text(encoding="ascii") for p in paths)
            for label, raw in periodic_fixtures.invalid_ali():
                with self.subTest(label=label):
                    for folder in (reports, reports / "phase1"):
                        (folder / "protected_example~1.ali").write_bytes(raw)
                    self.check(reports, False, Sources(spec, body, main))

    def test_periodic_unexpected_worker_rows(self):
        # A familiar owner cannot make a row disappear from either census.
        for unit, extra in (
            ("protected_example", f"GG EK_MAX_QUEUE_LENGTH {P}TK 0"),
            ("protected_example", f"GG EK_PROTECTED_INSTANCE {P}TK DEFAULT_PRIO"),
            ("main", f"GG EK_GLOBALS {P}TK local FALSE E_PROCEDURE"),
        ):
            with self.subTest(row=extra), tempfile.TemporaryDirectory() as temp:
                paths, reports = periodic_fixtures.replay("guarded", Path(temp))
                main, spec, body = (path.read_text(encoding="ascii") for path in paths)
                for folder in (reports, reports / "phase1"):
                    path = folder / (unit + "~1.ali")
                    raw = path.read_bytes()
                    self.assertEqual(raw.count(END.encode()), 1)
                    path.write_bytes(raw.replace(END.encode(), (extra + "\n" + END).encode()))
                self.check(reports, False, Sources(spec, body, main))
                with self.assertRaises(EvidenceError):
                    static_task_ali(reports, static_task_inventory(paths))

    def test_original_topologies_and_case_folding(self):
        self.check(self.reports(), True)
        self.check(self.reports(ONE_WORKER), True, SINGLE)
        self.check(self.reports(SHARED_TARGET), True, SHARED)
        folded = PAIR.change("specification", "task Producer;", "task prOducer;").change(
            "body", "Counter.Increment;", "cOuNtEr.iNcReMeNt;")
        self.check(self.reports(), True, folded, control="high_bounds")

    def check_entry(self, expected, package=ENTRY_PACKAGE, main=ENTRY_MAIN):
        directory = self.reports(package, main)
        self.check(directory, expected, ENTRY)
        paths = tuple(directory / name for name in ("main.adb", UNIT + ".ads", UNIT + ".adb"))
        for path, text in zip(paths, (ENTRY.main, ENTRY.specification, ENTRY.body)):
            path.write_text(text)
        inventory = static_task_inventory(paths)
        self.assertEqual(inventory["entry"], "protected_example.counter.decrement")
        self.assertEqual(inventory["barrier"], "ready")
        if expected:
            self.assertEqual(static_task_ali(directory, inventory), "16.1.0")
        else:
            with self.assertRaises(EvidenceError):
                static_task_ali(directory, inventory)

    def test_entry_graph_census_in_both_phases(self):
        self.check_entry(True)
        for original in ENTRY_PACKAGE:
            if original.startswith(("GG EK_GLOBALS ", "GG EK_MAX_QUEUE_LENGTH ")):
                for count in (0, 2):
                    with self.subTest(row=original, count=count):
                        self.check_entry(False, change(ENTRY_PACKAGE, original, *([original] * count)))
        self.check_entry(False, main=MAIN)
        self.check_entry(False, main=change(ENTRY_MAIN, END, QUEUE, END))
        self.check(self.reports(change(PACKAGE, END, QUEUE, END)), False)

    def test_entry_first_end_marker_must_be_the_footer(self):
        for earlier in (END, END + " extra"):
            with self.subTest(earlier=earlier):
                self.check_entry(False, package=change(ENTRY_PACKAGE, END, earlier, END))
                self.check_entry(False, main=change(ENTRY_MAIN, END, earlier, END))

    def test_entry_graph_binds_queue_and_distinct_caller(self):
        for original, altered in (
            (QUEUE, QUEUE[:-1] + "1"),
            (QUEUE, QUEUE.replace(QUEUE_NAME, DEC)),
            (CALLER, CALLER.replace(QUEUE_NAME, DEC)),
            (CALLER, CALLER.replace("1 " + QUEUE_NAME, "0")),
            (SIGNALLER, SIGNALLER.replace("ENTRY_CALLS 0", "ENTRY_CALLS 1 " + QUEUE_NAME)),
            (ACTION, ACTION.replace("E_ENTRY", "E_PROCEDURE")),
            (ACTION, ACTION.replace("ENTRY_CALLS", "ENTRY_CALLS 0 ENTRY_CALLS")),
            (CALLER, CALLER.replace("SUSPENDS_ON 0", "SUSPENDS_ON 1")),
            (CALLER, CALLER + " 0"),
        ):
            with self.subTest(altered=altered):
                self.check_entry(False, change(ENTRY_PACKAGE, original, altered))
        caller = MAIN_GLOBALS.replace("ENTRY_CALLS 0", "ENTRY_CALLS 1 " + QUEUE_NAME)
        self.check_entry(False, main=change(ENTRY_MAIN, MAIN_GLOBALS, caller))

    def test_entry_globals_require_exact_flags_and_owner_kinds(self):
        self.check_entry(True)
        # reports() applies the same mutation to both phases of the unit.
        for name, row, old, new in (
            ("caller locality", CALLER, " local ", " global "),
            ("caller flag", CALLER, " FALSE ", " TRUE "),
            ("unsynchronized access", CALLER, "UNSYNCH_ACCESSES 0", "UNSYNCH_ACCESSES 1"),
            ("worker kind", CALLER, "E_TASK_TYPE", "E_PROCEDURE"),
            ("package kind", PACKAGE_GLOBALS, "E_PACKAGE", "E_PROCEDURE"),
        ):
            with self.subTest(name=name):
                self.assertEqual(row.count(old), 1)
                self.check_entry(False, package=change(ENTRY_PACKAGE, row, row.replace(old, new)))
        with self.subTest(name="Main kind"):
            altered = MAIN_GLOBALS.replace("E_PROCEDURE", "E_TASK_TYPE")
            self.check_entry(False, main=change(ENTRY_MAIN, MAIN_GLOBALS, altered))

    def test_exactly_one_of_each_selected_row_in_each_unit(self):
        for unit, rows in (("package", PACKAGE), ("main", MAIN)):
            for row in rows:
                if row == SCOPE:
                    continue
                for replacement in ((), (row, row)):
                    with self.subTest(unit=unit, row=row, copies=len(replacement)):
                        self.check(self.reports(**{unit: change(rows, row, *replacement)}), False)

    def test_worker_fields_and_default_singleton(self):
        for row, altered in (
            (P_INSTANCE, P_INSTANCE.replace(P + "TK", P)),
            (P_INSTANCE, f"GG EK_TASK_INSTANCE {P}TK {C} 1"),
            (P_INSTANCE, P_INSTANCE[:-1] + "2"),
            (P_INSTANCE, P_INSTANCE[:-1] + "01"),
            (P_CALL, P_CALL.replace(P, C)),
            (P_CALL, P_CALL.replace(INC, DEC)),
            (P_CALL, f"GG EK_DIRECT_CALLS {P}TK 0"),
            (P_CALL, f"GG EK_DIRECT_CALLS {P}TK 2 {INC} {DEC}"),
            (P_LOCK, P_LOCK.replace(P, C)),
            (P_LOCK, P_LOCK.replace(INC, DEC)),
            (P_LOCK, f"GG EK_LOCKING_CALL {P}TK {UNIT}__other {INC}"),
            (SINGLETON, SINGLETON.replace("DEFAULT_PRIO", "97")),
            (SINGLETON, SINGLETON.replace(BOX, UNIT + "__other")),
            (ROOT, f"GG EK_DIRECT_CALLS {UNIT} 1 {INC}"),
            (INC_ROOT, f"GG EK_DIRECT_CALLS {INC} 1 {DEC}"),
        ):
            with self.subTest(altered=altered):
                self.check(self.reports(change(PACKAGE, row, altered)), False)

    def test_swapped_edges_remain_paired_but_disagree_with_source(self):
        swapped = change(change(PACKAGE, P_CALL, P_CALL.replace(INC, DEC)), P_LOCK, P_LOCK.replace(INC, DEC))
        swapped = change(change(swapped, C_CALL, C_CALL.replace(DEC, INC)), C_LOCK, C_LOCK.replace(DEC, INC))
        sources = PAIR.change("body", "Counter.Increment;", "Counter.Placeholder;").change(
            "body", "Counter.Decrement;", "Counter.Increment;").change(
            "body", "Counter.Placeholder;", "Counter.Decrement;")
        self.check(self.reports(swapped), False)
        self.check(self.reports(), False, sources)
        self.check(self.reports(swapped), True, sources)

    def test_shared_target_still_needs_both_owners(self):
        for row in (P_INSTANCE, P_CALL, P_LOCK):
            with self.subTest(row=row):
                duplicate = row.replace(P, UNIT + "__other")
                self.check(self.reports(change(SHARED_TARGET, row, duplicate)), False, SHARED)

    def test_relocated_or_extra_rows_and_unowned_edges(self):
        for row in (P_INSTANCE, P_CALL, P_LOCK, INC_ROOT, SINGLETON, ROOT):
            with self.subTest(row=row):
                main = change(MAIN, END, row, END)
                self.check(self.reports(main=main), False)
                self.check(self.reports(change(PACKAGE, row), main), False)
        for row in (MAIN_ROOT, "GG EK_DIRECT_CALLS unknown 0", P_INSTANCE.replace(P, "unknown"),
                    f"GG EK_LOCKING_CALL {INC} {BOX} {DEC}"):
            with self.subTest(extra=row):
                self.check(self.reports(change(PACKAGE, END, row, END)), False)
        self.check(self.reports(main=change(MAIN, MAIN_ROOT, f"GG EK_DIRECT_CALLS main 1 {INC}")), False)
        self.check(self.reports(change(change(PACKAGE, P_LOCK), P_CALL, P_LOCK, P_CALL)), False)

    def test_malformed_graph_rows_and_sections(self):
        for row in (P_INSTANCE, P_CALL, P_LOCK, INC_ROOT, ROOT, SINGLETON, END):
            for altered in (row.rsplit(" ", 1)[0], row + " extra"):
                with self.subTest(altered=altered):
                    self.check(self.reports(change(PACKAGE, row, altered)), False)
        for altered in (change(PACKAGE, VERSION, "D", VERSION),
                        change(PACKAGE, VERSION, P_INSTANCE, VERSION),
                        change(PACKAGE, VERSION, "GG EK_FLOW_SCOPE note", VERSION),
                        change(PACKAGE, VERSION, VERSION, "U stray"),
                        change(PACKAGE, END, END, SCOPE),
                        change(PACKAGE, END, "GG", END)):
            with self.subTest(rows=altered):
                self.check(self.reports(altered), False)

    def test_unit_identity_and_shared_spec_dependency(self):
        for row, altered in (
            (BODY, BODY.replace("%b", "%s")),
            (SPEC, SPEC.replace(".ads", ".adb")),
            (DEPENDENCY, DEPENDENCY.replace(".ads", ".adb")),
            (DEPENDENCY, DEPENDENCY.replace("%s", "%b")),
            (DEPENDENCY, DEPENDENCY.replace("dea63832", "dea63831")),
            (DEPENDENCY, DEPENDENCY + " extra"),
        ):
            with self.subTest(altered=altered):
                self.check(self.reports(change(PACKAGE, row, altered)), False)
        self.check(self.reports(main=change(MAIN, MAIN_BODY, MAIN_BODY.replace("main%b", "other%b"))), False)
        self.check(self.reports(change(change(PACKAGE, SPEC), BODY, SPEC, BODY)), False)
        for bad in ("z0a63832", "dea6383", "dea638321"):
            with self.subTest(checksum=bad):
                altered = DEPENDENCY.replace("dea63832", bad)
                self.check(self.reports(change(PACKAGE, DEPENDENCY, altered),
                                        change(MAIN, DEPENDENCY, altered)), False)

    def test_version_family_canonical_patch_and_word_limit(self):
        for bad in (VERSION[:-1] + "1", VERSION.replace("FSF", "other"), VERSION + " extra"):
            with self.subTest(version=bad):
                self.check(self.reports(change(PACKAGE, VERSION, bad)), False)
        # Old bytes beyond the occupied release in field four may differ.
        extra = "D system.ads 20260430083320 e2b7c99d system%s"
        self.check(self.reports(change(PACKAGE, VERSION, extra, VERSION)), True)
        for release, expected in (("16.1.", False), ("16.1.00", False), ("16.1.1a", False),
                                  ("16.2.0", False), ("16.1.123", True),
                                  ("16.1." + "9" * 4107, True), ("16.1." + "9" * 4108, False)):
            with self.subTest(prefix=release[:10], size=len(release)):
                altered = "QQ SPARKVERSION FSF " + release
                self.check(self.reports(change(PACKAGE, VERSION, altered), change(MAIN, VERSION, altered)),
                           expected)

    def test_phase_agreement_includes_ignored_bytes_and_simultaneous_eof(self):
        for unit in ("main", UNIT):
            for phase in ("phase1", "."):
                for edit in ("whitespace", "eof"):
                    with self.subTest(unit=unit, phase=phase, edit=edit):
                        directory = self.reports()
                        file = directory / phase / (unit + "~1.ali")
                        raw = file.read_bytes()
                        file.write_bytes(raw.replace(b"U ", b"U\t", 1) if edit == "whitespace" else raw[:-1])
                        self.check(directory, False)

    def test_open_and_read_failures(self):
        for unit in ("main", UNIT):
            for phase in ("phase1", "."):
                with self.subTest(unit=unit, phase=phase):
                    directory = self.reports()
                    file = directory / phase / (unit + "~1.ali")
                    file.unlink()
                    self.check(directory, False)
                    file.mkdir()
                    self.check(directory, False)

    def test_byte_policy_unbounded_opaque_rows_and_final_line_without_lf(self):
        directory = self.reports()
        for file in directory.rglob("*.ali"):
            raw = file.read_bytes().replace(b"\n", b"\r\n").rstrip()
            file.write_bytes(b'D "/tmp/a \xc3\xa9/ravenscar.adc" 20261215013652 00000000\n'
                             + b"X " + b"x" * 5000 + b" y" * 5000 + b"\n" + raw)
        self.check(directory, True)
        for bad in ("X \0", "X é", "D relative/é"):
            with self.subTest(row=bad):
                self.check(self.reports((bad,) + PACKAGE), False)

    def test_source_inventory_guards(self):
        for mode in ("missing_target", "swapped_targets", "wrong_closing", "main_lock"):
            with self.subTest(mode=mode):
                self.check(self.reports(), False, control=mode)

    def test_long_logical_names_keep_full_identity_under_physical_alias(self):
        names = (("Protected_Example", "Package_" + "A" * 96),
                 ("Producer", "Worker_" + "B" * 440), ("Increment", "Update_" + "C" * 193))

        def source(text):
            for old, new in names:
                text = text.replace(old, new)
            return text

        def ali(row):
            row = row.replace(UNIT + ".ad", "pkg_unit.ad")
            for old, new in names:
                row = row.replace(old.lower(), new.lower())
            return row

        sources = Sources(source(SINGLE.specification), source(SINGLE.body), source(SINGLE.main))
        package = tuple(map(ali, ONE_WORKER))
        main = tuple(map(ali, MAIN))
        self.check(self.reports(package, main, "pkg_unit"), True, sources, "pkg_unit")
        target = ali(P_CALL)
        altered = change(package, target, target[:-1] + "x")
        self.check(self.reports(altered, main, "pkg_unit"), False, sources, "pkg_unit")
        worker = names[1][1].lower()
        altered = tuple(row.replace(worker, worker[:-1] + "x") for row in package)
        self.check(self.reports(altered, main, "pkg_unit"), False, sources, "pkg_unit")
        # Even internally consistent physical filenames must match the derived stem.
        wrong_package = tuple(row.replace("pkg_unit.", "other.") for row in package)
        wrong_main = tuple(row.replace("pkg_unit.", "other.") for row in main)
        self.check(self.reports(wrong_package, wrong_main, "other"), False, sources, "other")


if __name__ == "__main__":
    unittest.main()
