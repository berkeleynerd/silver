"""Inject Linux system() failures at the real Silver driver's native boundary."""
from __future__ import annotations

import os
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
from tests.test_proof_outcomes import PROOF_FAILURE
from tests.test_silver import CANONICAL, HOST, ROOT


@unittest.skipUnless(sys.platform.startswith("linux"), "GNU linker wrapping on the Linux GNAT runtime")
class ProofLaunchTests(unittest.TestCase):
    def test_outer_system_errno_only_describes_failed_launch(self) -> None:
        with tempfile.TemporaryDirectory(prefix="silver-proof-launch-") as temporary:
            directory = Path(temporary).resolve()
            host = HostLayout(directory / "installation", HOST.key)
            host.root.mkdir()
            (host.root / "src").symlink_to(ROOT / "src", target_is_directory=True)
            for name in ("alire.toml", "proof/silver_proof_containers.gpr"):
                target = host.root / name
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / name, target)
            project = host.root / "silver.gpr"
            project.write_text((ROOT / "silver.gpr").read_text().replace(
                'for Main use ("silver.adb", "silver_image_adapter.adb");',
                'for Main use ("proof_launch.adb");'))
            prepare_context(host)

            # The Ada main calls the unmodified driver. GNU ld redirects only
            # this private executable's external system() references.
            (host.generated / "proof_launch.adb").write_text(textwrap.dedent('''\
                with Proof_Launch_Stub;
                pragma Elaborate_All (Proof_Launch_Stub);
                with Silver;

                procedure Proof_Launch is
                begin
                   Silver;
                end Proof_Launch;
                '''), encoding="ascii")
            (host.generated / "proof_launch_stub.ads").write_text(textwrap.dedent('''\
                with Interfaces.C.Strings;

                package Proof_Launch_Stub is
                   function System_Call (Command : Interfaces.C.Strings.chars_ptr) return Interfaces.C.int
                     with Export, Convention => C, External_Name => "__wrap_system";
                end Proof_Launch_Stub;
                '''), encoding="ascii")
            (host.generated / "proof_launch_stub.adb").write_text(textwrap.dedent('''\
                with Ada.Environment_Variables;
                with Ada.Text_IO;
                with Interfaces.C.Strings;

                package body Proof_Launch_Stub is
                   procedure Record_Command (Command : Interfaces.C.Strings.chars_ptr) is
                      use Ada.Text_IO;
                      Log : File_Type;
                   begin
                      Open (Log, Append_File, "system.log");
                      Put_Line (Log, Interfaces.C.Strings.Value (Command));
                      Close (Log);
                   end Record_Command;

                   function System_Call (Command : Interfaces.C.Strings.chars_ptr) return Interfaces.C.int is
                      use Ada.Environment_Variables;
                      use Interfaces.C;
                      procedure Set_Errno (Error : int)
                        with Import, Convention => C, External_Name => "__set_errno";
                      Raw_Status : constant int := int'Value (Value ("SILVER_FIXTURE_SYSTEM_STATUS"));
                      Error : constant int := int'Value (Value ("SILVER_FIXTURE_SYSTEM_ERRNO"));
                   begin
                      Record_Command (Command);
                      Set_Errno (Error);
                      return Raw_Status;
                   end System_Call;
                end Proof_Launch_Stub;
                '''), encoding="ascii")

            built = subprocess.run(
                alire_command(HOST, "exec", "--", "gprbuild", "-P", project, "-XSILVER_HOST=" + HOST.key,
                              "-p", "-j1", "proof_launch.adb", "-largs", "-Wl,--wrap=system"),
                cwd=HOST.context, env=tool_environment(HOST), capture_output=True, text=True, timeout=240)
            self.assertEqual(built.returncode, 0, built.stdout + built.stderr)

            cases = ((-1, 12, "Launch resource error: ENOMEM"),
                     (-1, 11, "Launch resource error: EAGAIN"),
                     (-1, 13, "Launch cause undetermined."),
                     (137 << 8, 12, "Proof command cause undetermined."))
            for status, errno, cause in cases:
                with self.subTest(status=status, errno=errno):
                    scenario = directory / f"case-{status}-{errno}"
                    scenario.mkdir()
                    self.check_launch(host, scenario, status, errno, cause)

    def check_launch(self, host: HostLayout, directory: Path, status: int, errno: int, cause: str) -> None:
        source = directory / "main.adb"
        source.write_bytes(CANONICAL)
        calls = directory / "system.log"
        calls.touch()
        before = set(host.artifacts.glob("program-*"))
        environment = dict(os.environ, SILVER_FIXTURE_SYSTEM_STATUS=str(status),
                           SILVER_FIXTURE_SYSTEM_ERRNO=str(errno))
        observed = subprocess.run([host.compiler / "bin/proof_launch", "run", source], cwd=directory,
                                  env=environment, capture_output=True, text=True, timeout=30)
        output = observed.stdout + observed.stderr
        lines = output.splitlines()
        self.assertEqual(observed.returncode, 3, output)
        self.assertIn(PROOF_FAILURE, lines)
        self.assertIn(f"Raw system status: {status}", lines)
        expected_cause = [cause]
        if status == -1:
            expected_cause.append(f"System errno: {errno}")
        self.assertCountEqual([line for line in lines if line.startswith(
            ("Launch resource error:", "Launch cause", "Proof command cause", "System errno:"))], expected_cause)
        self.assertNotIn("Executable:", output)
        self.assertNotIn("Execution completed successfully.", output)

        workspaces = set(host.artifacts.glob("program-*")) - before
        self.assertEqual(len(workspaces), 1, output)
        workspace, = workspaces
        system_calls = calls.read_text().splitlines()
        self.assertEqual(len(system_calls), 1, system_calls)
        arguments = shlex.split(system_calls[0])
        self.assertEqual(Path(arguments[arguments.index("--") + 1]).name, "gnatprove")
        self.assertEqual(Path(arguments[arguments.index("-P") + 1]), workspace / "program.gpr")
        self.assertIn(f"Verification workspace: {workspace}", lines)
        self.assertIn("Report main~1.spark: unavailable", lines)
        self.assertEqual((workspace / "main.adb").read_bytes(), CANONICAL)
        self.assertEqual(source.read_bytes(), CANONICAL)
        self.assertFalse((workspace / "bin/main").exists())


if __name__ == "__main__":
    unittest.main()
