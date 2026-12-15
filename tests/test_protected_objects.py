"""Protected scalar actions through the three-unit application entry point."""

from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from textwrap import dedent
import unittest

from tests.test_silver import ROOT, invoke, linux_stack


class ProtectedObjectTests(unittest.TestCase):
    def compile(self, sources: Path) -> Path:
        main = sources / "main.adb"
        checked = invoke("check", main)
        self.assertEqual(checked.returncode, 0, checked.stdout)
        compiled = invoke("compile", main)
        self.assertEqual(compiled.returncode, 0, compiled.stdout)
        location = re.search(r"^Executable: (.+)$", compiled.stdout, re.MULTILINE)
        self.assertIsNotNone(location, compiled.stdout)
        executable = ROOT / location.group(1)
        workspace = executable.parent.parent
        self.addCleanup(shutil.rmtree, workspace)
        for original in sources.glob("*.ad?"):
            self.assertEqual((workspace / original.name).read_bytes(), original.read_bytes())
        configuration = workspace / "ravenscar.adc"
        self.assertEqual(configuration.read_bytes(),
                         b"pragma Profile (Ravenscar);\n"
                         b"pragma Partition_Elaboration_Policy (Sequential);\n")
        self.assertIn('for Global_Configuration_Pragmas use "ravenscar.adc";',
                      (workspace / "program.gpr").read_text())
        return executable

    def assert_run(self, executable: Path, expected: bytes, *arguments: str,
                   status: int = 0) -> None:
        result = subprocess.run([executable, *arguments], capture_output=True,
                                timeout=10, check=False)
        self.assertEqual((result.returncode, result.stdout, result.stderr),
                         (status, expected, b""))

    def compile_sample(self, name: str, expected: bytes) -> None:
        self.assert_run(self.compile(ROOT / "samples" / name), expected)

    def test_counter_saturates_across_wrapper_and_direct_calls(self) -> None:
        self.compile_sample("protected_counter", b" 2\n")

    def test_counter_with_mixed_line_endings(self) -> None:
        with tempfile.TemporaryDirectory() as scratch:
            sources = shutil.copytree(ROOT / "samples/protected_counter", Path(scratch) / "units")
            for unit in sources.glob("*.ad?"):
                unit.write_bytes(unit.read_bytes().replace(b"\n", b"\n\r", 1))
            self.assert_run(self.compile(sources), b" 2\n")

    @linux_stack(64)
    def test_deep_action_and_wrapper_at_combined_source_limit(self) -> None:
        spec = ("package P is pragma SPARK_Mode(On);protected N is procedure Step;"
                "function Read return Integer;private B:Boolean:=True;V:Integer:=0;"
                "end N;procedure W;end P;")
        body = ("package body P is pragma SPARK_Mode(On);protected body N is "
                "procedure Step is begin %send Step;function Read return Integer is "
                "begin return V;end Read;end N;procedure W is begin %send W;end P;")
        main = ("with P,Silver_IO;procedure Main is pragma SPARK_Mode(On);"
                "X:Integer:=0;begin P.W;X:=P.N.Read;"
                "Silver_IO.Put_Line(Integer'Image(X));end Main;")
        # The action cannot loop. Exercise recursive conditionals there and
        # counted loops around its call in an ordinary package procedure.
        for site, opening, closing in (
            ("action", "if B then ", "end if;"),
            ("wrapper", "for I in 1..1 loop ", "end loop;"),
        ):
            with self.subTest(site=site), tempfile.TemporaryDirectory() as scratch:
                statements = ["V:=1;", "N.Step;"]
                room = 4096 - len(spec + body % tuple(statements) + main)
                depth, padding = divmod(room, len(opening + closing))
                self.assertGreater(depth, 120)
                index = 0 if site == "action" else 1
                inner = statements[index]
                statements[index] = opening * depth + inner + closing * depth
                sources = Path(scratch)
                (sources / "p.ads").write_text(spec, encoding="ascii")
                (sources / "p.adb").write_text(body % tuple(statements), encoding="ascii")
                path = sources / "main.adb"
                path.write_text(main + " " * padding, encoding="ascii")
                self.assertEqual(sum(p.stat().st_size for p in sources.iterdir()), 4096)
                self.assert_run(self.compile(sources), b" 1\n")
                path.write_bytes(path.read_bytes() + b" ")
                rejected = invoke("check", path)
                self.assertEqual(rejected.returncode, 2, rejected.stdout)
                # An in-budget malformed prefix reaches deeper recursive
                # frames before the parser can discover the missing ends.
                depth, padding = divmod(room, len(opening))
                statements[index] = opening * depth + inner
                (sources / "p.adb").write_text(body % tuple(statements), encoding="ascii")
                path.write_text(main + " " * padding, encoding="ascii")
                self.assertEqual(sum(p.stat().st_size for p in sources.iterdir()), 4096)
                rejected = invoke("check", path)
                self.assertEqual(rejected.returncode, 2, rejected.stdout)

    @linux_stack(64)
    def test_deep_boolean_export_and_private_literal_at_source_limit(self) -> None:
        prefix = "package P is pragma SPARK_Mode(On);"
        obj = "protected N is procedure S;private B:Boolean:="
        body = ("package body P is pragma SPARK_Mode(On);protected body N is "
                "procedure S is begin B:=%s;end S;end N;end P;")
        main = "with P;procedure Main is pragma SPARK_Mode(On);begin P.N.S;end Main;"
        for site, declarations, value in (
            ("export", "K:constant Boolean:=%s;" + obj + "True", "K"),
            ("component", obj + "%s", "True"),
        ):
            with self.subTest(site=site), tempfile.TemporaryDirectory() as scratch:
                spec = prefix + declarations + ";end N;end P;"
                room = 4096 - len(spec % "True" + body % value + main)
                depth, padding = divmod(room, 2)
                self.assertGreater(depth, 1800)
                grouped = "(" * depth + "True" + ")" * depth
                sources = Path(scratch)
                (sources / "p.ads").write_text(spec % grouped, encoding="ascii")
                (sources / "p.adb").write_text(body % value, encoding="ascii")
                path = sources / "main.adb"
                path.write_text(main + " " * padding, encoding="ascii")
                self.assertEqual(sum(p.stat().st_size for p in sources.iterdir()), 4096)
                if site == "export":
                    self.assert_run(self.compile(sources), b"")
                    path.write_bytes(path.read_bytes() + b" ")
                # A component requires a literal even when a grouped constant
                # with the same value would be valid outside the object.
                rejected = invoke("check", path)
                self.assertEqual(rejected.returncode, 2, rejected.stdout)

    def test_mailbox_retains_first_offer_and_clears_in_one_action(self) -> None:
        self.compile_sample("protected_mailbox", b" 17\n 0\n")

    def test_mailbox_observes_the_selected_initializer_and_getter(self) -> None:
        for unit, original, replacement, expected in (
            ("channel.ads", "Full : Boolean := False;", "Full : Boolean := True;", b""),
            ("channel.adb", "return Full;", "return not Full;", b" 17\n"),
        ):
            with self.subTest(unit=unit), tempfile.TemporaryDirectory() as scratch:
                sources = shutil.copytree(ROOT / "samples/protected_mailbox", Path(scratch) / "units")
                changed = sources / unit
                text = changed.read_text()
                self.assertEqual(text.count(original), 1)
                changed.write_text(text.replace(original, replacement))
                self.assert_run(self.compile(sources), expected)

    def test_rosetta_singleton_shares_one_instance_across_both_call_paths(self) -> None:
        self.compile_sample("rosetta_singleton", b" 0\n 42\n-2147483648\n")

    def test_local_runtime_output_after_protected_calls_in_argument_shell(self) -> None:
        with tempfile.TemporaryDirectory() as scratch:
            sources = shutil.copytree(ROOT / "samples/protected_counter", Path(scratch) / "units")
            (sources / "main.adb").write_text(dedent("""\
                with Metering, Silver_Arguments, Silver_IO;
                procedure Main is
                   pragma SPARK_Mode (On);
                   Prefix : constant String := Silver_Arguments.First_Or_Default ("counter ");
                   Captured : Integer := 0;
                   function Is_Full (Value : in Integer) return Boolean is
                   begin
                      return Value = 2;
                   end Is_Full;
                   procedure Display (Value : in Integer) is
                   begin
                      if Is_Full (Value) then
                         Silver_IO.Put_Line ("full");
                      else
                         Silver_IO.Put_Line (Integer'Image (Value));
                      end if;
                   end Display;
                begin
                   if Silver_Arguments.Input_Is_Valid then
                      Metering.Twice;
                      Metering.Counter.Step;
                      Captured := Metering.Counter.Read;
                      Silver_IO.Put (Prefix);
                      Display (Captured);
                   else
                      Silver_Arguments.Reject;
                   end if;
                end Main;
                """), encoding="ascii")
            executable = self.compile(sources)
            self.assert_run(executable, b"counter full\n")
            self.assert_run(executable, b"snapshot full\n", "snapshot ")
            self.assert_run(executable, b"", "one", "two", status=1)
            reports = executable.parent.parent / "obj" / "gnatprove"
            ali = (reports / "main~1.ali").read_text(encoding="ascii")
            calls = {}
            for line in ali.splitlines():
                fields = line.split()
                if fields[:2] == ["GG", "EK_DIRECT_CALLS"]:
                    calls[fields[2]] = set(fields[4:])
            self.assertIn("main__display", calls["main"])
            self.assertEqual({name for name in calls["main"] if name.startswith("silver_io__")},
                             {"silver_io__put"})
            self.assertEqual(calls["main__display"], {"main__is_full", "silver_io__put_line"})
            self.assertEqual(calls["main__is_full"], set())

    def test_private_state_and_protected_operation_restrictions(self) -> None:
        cases = [
            ("main.adb", "Captured := Metering.Counter.Read;",
             "Captured := Metering.Counter.Value;"),
            ("main.adb", "Captured := Metering.Counter.Read;",
             "Captured := Metering.Counter.Read + 1;"),
            ("metering.adb", "return Value;", "Value := 0; return Value;"),
            ("metering.adb", "Value := Value + 1;", "Counter.Step;"),
            ("metering.adb", "Value := Value + 1;", "delay 0.01;"),
            ("metering.ads", "Value : Integer range 0 .. 2 := 0;",
             "Value : Integer range 0 .. 2;"),
        ]
        for filename, original, replacement in cases:
            with self.subTest(replacement=replacement), tempfile.TemporaryDirectory() as scratch:
                copied = shutil.copytree(ROOT / "samples/protected_counter", Path(scratch) / "units")
                edited = copied / filename
                source = edited.read_text()
                self.assertEqual(source.count(original), 1)
                edited.write_text(source.replace(original, replacement))
                checked = invoke("check", copied / "main.adb")
                self.assertEqual(checked.returncode, 2, checked.stdout)
