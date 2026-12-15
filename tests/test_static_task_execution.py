"""Audit and observe persistent task executables built by the Silver driver."""
from __future__ import annotations

from contextlib import suppress
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time
import unittest

from scripts.check_evidence import audit_reports
from tests.test_silver import HOST, ROOT, invoke


def check_static_task_execution(test: unittest.TestCase, executable: Path,
                                sources: tuple[Path, Path, Path], *, workers: int,
                                stdout: str = "", stderr: str = "") -> None:
    """Audit the actual proof job and stop the actual executable at a deadline."""
    workspace = executable.parent.parent
    test.assertTrue(executable.is_file(), executable)
    imports = {"silver_output_libc", "silver_runtime"}
    units = {path.stem for path in sources} | {"silver_io", "silver_arguments"} | imports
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
        cases = ROOT / "docs/evidence/static-tasks-547-20261215/cases"
        for case, workers in (("single-production-io", 1), ("shared-production-io", 2)):
            with self.subTest(case=case):
                directory = cases / case / "src"
                originals = {name: (directory / name).read_bytes()
                             for name in ("main.adb", "protected_example.ads", "protected_example.adb")}
                source = directory / "main.adb"
                admission = invoke("check", source)
                self.assertEqual(admission.returncode, 0, admission.stdout)
                compilation = invoke("compile", source)
                self.assertEqual(compilation.returncode, 0, compilation.stdout)
                match = re.search(r"^Executable: (.+)$", compilation.stdout, re.MULTILINE)
                self.assertIsNotNone(match, compilation.stdout)
                executable = ROOT / Path(match.group(1))
                workspace = executable.parent.parent
                self.assertEqual(workspace.parent, HOST.artifacts)
                self.addCleanup(shutil.rmtree, workspace)
                for name, data in originals.items():
                    self.assertEqual((workspace / name).read_bytes(), data, name)
                self.assertEqual((workspace / "ravenscar.adc").read_bytes(),
                                 b"pragma Profile (Ravenscar);\n"
                                 b"pragma Partition_Elaboration_Policy (Sequential);\n")
                self.assertIn('for Global_Configuration_Pragmas use "ravenscar.adc";',
                              (workspace / "program.gpr").read_text())
                check_static_task_execution(self, executable, tuple(workspace / name for name in originals),
                                            workers=workers)
                for name, data in originals.items():
                    self.assertEqual((directory / name).read_bytes(), data, name)


if __name__ == "__main__":
    unittest.main()
