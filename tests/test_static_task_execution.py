"""Audit and observe persistent task executables built by the Silver driver."""
from __future__ import annotations

from contextlib import suppress
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time
from tempfile import TemporaryDirectory
import unittest

from scripts.check_evidence import audit_reports, static_task_inventory
from tests import mailbox_fixtures, periodic_fixtures, scalar_worker_fixtures
from tests.entry_fixtures import original
from tests.test_silver import HOST, PROTECTED_CONFIGURATION, ROOT, invoke


CASES = ROOT / "docs/evidence/static-tasks-547-20261215/cases"
SINGLE = CASES / "single-production-io/src"
PACKAGE = "Protected_Example"


def application_units(directory: Path, stem: str) -> tuple[Path, Path, Path]:
    return directory / "main.adb", directory / f"{stem}.ads", directory / f"{stem}.adb"


def check_static_task_execution(test: unittest.TestCase, executable: Path,
                                sources: tuple[Path, Path, Path], *, workers: int,
                                stdout: str = "", stderr: str = "") -> None:
    """Audit the actual proof job and stop the actual executable at a deadline."""
    workspace = executable.parent.parent
    test.assertTrue(executable.is_file(), executable)
    imports = {"silver_output_libc", "silver_runtime"}
    package = static_task_inventory(sources)["package"]
    units = {"main", package, "silver_io", "silver_arguments"} | imports
    statistics = audit_reports(workspace / "obj/gnatprove", units, imports,
                               static_task_sources=sources)
    test.assertEqual(statistics["units"], len(units))
    thread_counts = []
    with subprocess.Popen([str(executable)], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, start_new_session=True) as process:
        deadline = time.monotonic() + 1
        try:
            while process.poll() is None:
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    break
                time.sleep(min(remaining, 0.05))
                if sys.platform.startswith("linux"):
                    with suppress(FileNotFoundError):
                        task_directory = Path("/proc") / str(process.pid) / "task"
                        thread_counts.append(len(list(task_directory.iterdir())))
            alive_at_deadline = process.poll() is None
        finally:
            if process.poll() is None:
                with suppress(ProcessLookupError):
                    os.killpg(process.pid, signal.SIGTERM)
            try:
                observed_stdout, observed_stderr = process.communicate(timeout=2)
            except subprocess.TimeoutExpired:
                with suppress(ProcessLookupError):
                    os.killpg(process.pid, signal.SIGKILL)
                observed_stdout, observed_stderr = process.communicate(timeout=2)
    test.assertTrue(alive_at_deadline, (process.returncode, observed_stdout, observed_stderr))
    test.assertEqual(process.returncode, -signal.SIGTERM, observed_stderr)
    test.assertEqual(observed_stdout, stdout.encode("utf-8"))
    test.assertEqual(observed_stderr, stderr.encode("utf-8"))
    if sys.platform.startswith("linux"):
        test.assertEqual(thread_counts[-1:], [workers + 1], thread_counts)


class StaticTaskExecutionTests(unittest.TestCase):
    def test_single_worker_and_shared_target(self) -> None:
        # The sample manifest covers the distinct-target pair and checkpoint.
        for case, workers in (("single-production-io", 1), ("shared-production-io", 2)):
            with self.subTest(case=case):
                self.check_application(CASES / case / "src", workers)

    def test_scalar_worker_reversed_and_unused_inputs(self) -> None:
        for case in ("worker", "unused"):
            with self.subTest(case=case), TemporaryDirectory() as directory:
                path = Path(directory)
                scalar_worker_fixtures.replay(case, path)
                self.check_application(path, 2, package="protected_example", timeout=240)

    def test_scalar_worker_guarded_function(self) -> None:
        # Check is a Why keyword. GNAT2Why also escapes Result, a name
        # outside that keyword list. Both uses retain their full modules.
        # Arithmetic and the private assignment cross a physical line.
        spec, body, main = scalar_worker_fixtures.units("feeder")
        body = body.replace("if Command = 101 then\n         Result := 1;",
                            "if Command < 100 then\n         Result := Command\n           + 1;")
        self.assertIn("+ 1;", body)
        body = body.replace("Candidate := Decode (Request);",
                            "Candidate :=\n           cHeCk (iNpUt_CoDe);")
        self.assertIn("cHeCk", body)
        with TemporaryDirectory() as directory:
            root = Path(directory)
            for path, source in zip(application_units(root, PACKAGE.lower()), (main, spec, body)):
                source = (source.replace("Decode", "Check").replace("Request", "Input_Code")
                          .replace("Gate", "Mailbox").replace("Claim", "Publish")
                          .replace("Worker", "Processor").replace("Candidate", "Result"))
                path.write_text(source, encoding="ascii")
            self.check_application(root, 2, timeout=240)

    def test_scalar_worker_unused_initial_values(self) -> None:
        # Each formal is read, but its value is overwritten before use.
        spec, body, main = scalar_worker_fixtures.units("feeder")
        body = body[:body.index("      begin\n         if Owner")] + """         Scratch : Integer := Player;
      begin
         Scratch := 0;
         if Scratch = 0 then Owner := 0; end if;
""" + body[body.index("      end Claim;"):]
        body = body[:body.index("      Result : Integer")] + """      Result : Integer := Command;
   begin
      Result := 0;
""" + body[body.index("      return Result;"):]
        with TemporaryDirectory() as directory:
            root = Path(directory)
            for path, source in zip(application_units(root, PACKAGE.lower()), (main, spec, body)):
                path.write_text(source, encoding="ascii")
            executable = self.check_application(root, 2, timeout=240)
            report = executable.parent.parent / "obj/gnatprove/protected_example~1.spark"
            warnings = [row["message"]["text"] for row in json.loads(report.read_bytes())["flow"]
                        if row["rule"] == "UNUSED_INITIAL_VALUE"]
            self.assertCountEqual(warnings, ['unused initial value of "Player"', 'unused initial value of "Command"'])

    def test_scalar_worker_aggregate_limits(self) -> None:
        spec, body, main = scalar_worker_fixtures.units("worker")
        # One charge in the feeder, the rest in the private function.
        body = body.replace("Code := 102;", "Code := 101 + 1;")
        self.assertIn("101 + 1", body)
        for count in (62, 63):
            changed = body.replace("return Result;", "Result := Result + 0; " * count + "return Result;")
            self.assertEqual(changed.count("+"), count + 1)
            self.assertLess(len(spec + changed + main), 4096)
            for size in (4096, 4097):
                with self.subTest(operators=count + 1, size=size), TemporaryDirectory() as directory:
                    root = Path(directory)
                    padded = main.ljust(size - len(spec + changed))
                    units = application_units(root, PACKAGE.lower())
                    for path, source in zip(units, (padded, spec, changed)):
                        path.write_text(source, encoding="ascii")
                    valid = size == 4096 and count == 62
                    before = set(HOST.artifacts.glob("program-*"))
                    for command in (("check",) if valid else ("check", "compile")):
                        result = invoke(command, units[0])
                        self.assertEqual(result.returncode, 0 if valid else 2, result.stdout)
                        self.assertEqual(set(HOST.artifacts.glob("program-*")), before)

    def test_periodic_workers(self) -> None:
        # Compare the production driver with the original indexed probes.
        # The minimum and maximum periods must both build and stay alive.
        for case in periodic_fixtures.ACCEPTED:
            with self.subTest(case=case), TemporaryDirectory() as directory:
                root = Path(directory)
                inputs = periodic_fixtures.originals(case)
                for name, data in inputs.items():
                    (root / name).write_bytes(data)
                spec, = (name for name in inputs if name.endswith(".ads"))
                self.check_application(root, 1, package=Path(spec).stem, timeout=240)

    def test_periodic_mailbox_consumer_first(self) -> None:
        # The manifest exercises the opposite declaration order.
        spec, body, main = mailbox_fixtures.units("consumer")
        with TemporaryDirectory() as directory:
            root = Path(directory)
            for filename, text in (("main.adb", main), ("protected_example.ads", spec),
                                   ("protected_example.adb", body)):
                (root / filename).write_text(text, encoding="ascii")
            self.check_application(root, 2, package="protected_example", timeout=240)

    def test_periodic_rejections_precede_producer(self) -> None:
        originals = periodic_fixtures.originals()
        for old, new in ((b"(100)", b"(0)"), (b"15811200", b"15811199"),
                         (b"delay until Next;", b"delay 0.1;"),
                         (b"Pending := not Pending;", b"delay until Ada.Real_Time.Clock;"),
                         (b"if Next <=", b"if Next >=")):
            with self.subTest(new=new), TemporaryDirectory() as directory:
                root = Path(directory)
                changed = {key: data.replace(old, new) for key, data in originals.items()}
                self.assertNotEqual(changed, originals)
                for name, data in changed.items():
                    (root / name).write_bytes(data)
                before = set(HOST.artifacts.glob("program-*"))
                for command in ("check", "compile"):
                    result = invoke(command, root / "main.adb")
                    self.assertEqual(result.returncode, 2, result.stdout)
                    self.assertNotIn("Executable:", result.stdout)
                    self.assertEqual(set(HOST.artifacts.glob("program-*")), before)
                    for name, data in changed.items():
                        self.assertEqual((root / name).read_bytes(), data)

    def test_entry_workers_and_barriers(self) -> None:
        # Exercise a closed queue, an initially open barrier, a reversed
        # declaration order with a Why keyword, and genuine flow advisories.
        for case in ("never-opens", "initially-open", "keyword2", "null", "overwrite2"):
            with self.subTest(case=case), TemporaryDirectory() as directory:
                root = Path(directory)
                original(case, root)
                executable = self.check_application(root, 2)
                if case == "never-opens" and sys.platform.startswith("linux"):
                    binders = list((executable.parent.parent / "obj").glob("b__*.ads"))
                    self.assertEqual(len(binders), 1, binders)
                    binder = binders[0].read_bytes()
                    self.assertIn(b"system.tasking.protected_objects.operations%b", binder)
                    self.assertNotIn(b"system.tasking.protected_objects.single_entry%", binder)

    def test_entry_guards_and_local_shadowing(self) -> None:
        main, specification, body = application_units(ROOT / "samples/static_task_mailbox", PACKAGE.lower())
        original_body = body.read_bytes()
        entry = b"""      entry Take when Pending is
      begin
         if Value > 0 then
            Value := Value - 1;
         end if;
         Pending := False;
      end Take;
"""
        self.assertEqual(original_body.count(entry), 1)
        # The barrier resolves the private cell. The statements can test
        # that cell, test its negation, or refer to a local of the same name.
        for case, replacement in (
            ("guard", b"""      entry Take when Pending is
      begin
         if Pending then
            Pending := False;
         else
            Pending := True;
         end if;
      end Take;
"""),
            ("inverse", b"""      entry Take when Pending is
      begin
         if not Pending then
            Value := 0;
         end if;
         Pending := False;
      end Take;
"""),
            ("shadow", b"""      entry Take when Pending is
         Pending : Boolean := False;
      begin
         if not Pending then
            Value := 0;
         end if;
      end Take;
"""),
        ):
            with self.subTest(case=case), TemporaryDirectory() as directory:
                root = Path(directory)
                shutil.copyfile(main, root / main.name)
                shutil.copyfile(specification, root / specification.name)
                (root / body.name).write_bytes(original_body.replace(entry, replacement))
                self.check_application(root, 2, timeout=240)

    def test_entry_rejections_do_not_start_verification(self) -> None:
        for case in ("two-callers", "no-call", "bad-barrier"):
            with self.subTest(case=case), TemporaryDirectory() as directory:
                units = original(case, Path(directory))
                before = set(HOST.artifacts.glob("program-*"))
                originals = tuple(path.read_bytes() for path in units)
                for command in ("check", "compile"):
                    result = invoke(command, units[0])
                    self.assertEqual(result.returncode, 2, result.stdout)
                    self.assertNotIn("Executable:", result.stdout)
                    self.assertEqual(set(HOST.artifacts.glob("program-*")), before)
                    self.assertEqual(tuple(path.read_bytes() for path in units), originals)

    def test_long_logical_package_uses_physical_alias(self) -> None:
        package = "Task_Package_" + "X" * 60
        self.check_variant((PACKAGE.encode("ascii"), package.encode("ascii")),
                           package=package, snapshot_stem="pkg_unit")

    def test_mixed_task_and_finite_package_is_rejected_before_tools(self) -> None:
        with TemporaryDirectory() as directory:
            root = Path(directory)
            main, spec, body = application_units(SINGLE, PACKAGE.lower())
            task_declaration = b"   task Producer;"
            task_body = b"   task body Producer is"
            spec_bytes, body_bytes = spec.read_bytes(), body.read_bytes()
            self.assertEqual(spec_bytes.count(task_declaration), 1)
            self.assertEqual(body_bytes.count(task_body), 1)
            spec_bytes = spec_bytes.replace(task_declaration, b"   procedure Advance;\n" + task_declaration)
            body_bytes = body_bytes.replace(task_body, b"   procedure Advance is\n   begin\n"
                                            b"      Counter.Increment;\n   end Advance;\n" + task_body)
            originals = main.read_bytes(), spec_bytes, body_bytes
            units = application_units(root, PACKAGE.lower())
            for path, data in zip(units, originals):
                path.write_bytes(data)
            before = set(HOST.artifacts.glob("program-*"))
            for command in ("check", "compile"):
                with self.subTest(command=command):
                    result = invoke(command, units[0])
                    self.assertEqual(result.returncode, 2, result.stdout)
                    self.assertIn("Rejected: application sources are outside the Silver catalogue.", result.stdout)
                    self.assertNotIn("Executable:", result.stdout)
                    self.assertEqual(set(HOST.artifacts.glob("program-*")), before)
                    self.assertEqual(tuple(path.read_bytes() for path in units), originals)

    def test_why_keyword_as_action_name(self) -> None:
        self.check_variant((b"Increment", b"Check"))

    def test_multiline_check_location(self) -> None:
        self.check_variant((b"Value := Value + 1;", b"Value := Value\n              + 1;"))

    def test_deep_boolean_work_order(self) -> None:
        # Fit the source bound while exercising nested Why call/argument arrays.
        self.check_variant((b"   private", b"   private\n      B : Boolean := False;"),
                           (b"         if Value", b"         B := B" + b" or B" * 550 +
                            b";\n         if Value"), timeout=600)

    def check_variant(self, *changes: tuple[bytes, bytes], package: str = PACKAGE,
                      snapshot_stem: str | None = None, timeout: int = 120) -> None:
        with TemporaryDirectory() as directory:
            root = Path(directory)
            author_units = application_units(root, package.lower())
            for original, author in zip(application_units(SINGLE, PACKAGE.lower()), author_units):
                data = original.read_bytes()
                for old, new in changes:
                    data = data.replace(old, new)
                author.write_bytes(data)
            for _, new in changes:
                self.assertTrue(any(new in path.read_bytes() for path in author_units))
            self.check_application(root, 1, package=package, snapshot_stem=snapshot_stem, timeout=timeout)

    def check_application(self, directory: Path, workers: int, *, package: str = PACKAGE,
                          snapshot_stem: str | None = None, timeout: int = 120) -> Path:
        author_units = application_units(directory, package.lower())
        originals = tuple(path.read_bytes() for path in author_units)
        source = author_units[0]
        admission = invoke("check", source)
        self.assertEqual(admission.returncode, 0, admission.stdout)
        compilation = invoke("compile", source, timeout=timeout)
        self.assertEqual(compilation.returncode, 0, compilation.stdout)
        match = re.search(r"^Executable: (.+)$", compilation.stdout, re.MULTILINE)
        self.assertIsNotNone(match, compilation.stdout)
        executable = ROOT / Path(match.group(1))
        workspace = executable.parent.parent
        self.assertEqual(workspace.parent, HOST.artifacts)
        self.addCleanup(shutil.rmtree, workspace)
        snapshots = application_units(workspace, snapshot_stem or package.lower())
        for path, data in zip(snapshots, originals):
            self.assertEqual(path.read_bytes(), data, path.name)
        self.assertEqual((workspace / "ravenscar.adc").read_bytes(), PROTECTED_CONFIGURATION)
        project = (workspace / "program.gpr").read_text()
        self.assertIn('for Global_Configuration_Pragmas use "ravenscar.adc";', project)
        self.assertIn(f'for Spec ("{package.lower()}") use "{snapshots[1].name}" at 1;', project)
        self.assertIn(f'for Body ("{package.lower()}") use "{snapshots[2].name}" at 1;', project)
        check_static_task_execution(self, executable, snapshots, workers=workers)
        self.assertEqual(tuple(path.read_bytes() for path in author_units), originals)
        return executable


if __name__ == "__main__":
    unittest.main()
