"""Protected scalar actions through the three-unit application entry point."""

from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

from tests.test_silver import ROOT, invoke


class ProtectedObjectTests(unittest.TestCase):
    def compile_sample(self, name: str, expected: bytes) -> None:
        sources = ROOT / "samples" / name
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
        result = subprocess.run([executable], capture_output=True, timeout=10, check=False)
        self.assertEqual((result.returncode, result.stdout, result.stderr), (0, expected, b""))

    def test_counter_saturates_across_wrapper_and_direct_calls(self) -> None:
        self.compile_sample("protected_counter", b" 2\n")

    def test_mailbox_retains_first_offer_and_clears_in_one_action(self) -> None:
        self.compile_sample("protected_mailbox", b" 17\n 0\n")

    def test_rosetta_singleton_shares_one_instance_across_both_call_paths(self) -> None:
        self.compile_sample("rosetta_singleton", b" 0\n 42\n-2147483648\n")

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
