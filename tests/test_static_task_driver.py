"""The static-task driver requires worker evidence before build and publication."""
from __future__ import annotations

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import textwrap
import unittest

from scripts.bootstrap import prepare_context
from scripts.platforms import HostLayout, alire_command, tool_environment
from tests import entry_fixtures
from tests.test_protected_reports import CASES as FINITE_CASES, blob
from tests.test_silver import HOST, ROOT
from tests.test_static_task_evidence import MAIN, PACKAGE, UNIT, DEC, INC, P_CALL, change
from tests.test_static_task_reports import CASES, NONTERMINATION, report


class StaticTaskDriverTests(unittest.TestCase):
    def test_incomplete_worker_evidence_stops_before_build_and_publication(self) -> None:
        temporary = tempfile.TemporaryDirectory(prefix="silver-static-task-driver-")
        self.addCleanup(temporary.cleanup)
        directory = Path(temporary.name).resolve()
        host = HostLayout(directory / "installation", HOST.key)
        host.root.mkdir()
        (host.root / "src").symlink_to(ROOT / "src", target_is_directory=True)
        for name in ("alire.toml", "silver.gpr", "proof/silver_proof_containers.gpr"):
            target = host.root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, target)
        prepare_context(host)
        built = subprocess.run(
            alire_command(HOST, "exec", "--", "gprbuild", "-P", host.root / "silver.gpr",
                          "-XSILVER_HOST=" + HOST.key, "-p", "-j1", "silver.adb"),
            cwd=HOST.context, env=tool_environment(HOST), capture_output=True, text=True, timeout=240)
        self.assertEqual(built.returncode, 0, built.stdout + built.stderr)

        # Compile the unchanged driver with fixture-specific installation paths,
        # as in test_output_integrity. The fixture Alire replays only test reports.
        host.alr.parent.mkdir(parents=True, exist_ok=True)
        host.alr.write_text("#!" + sys.executable + "\n" + textwrap.dedent('''\
            from pathlib import Path
            import shutil
            import sys

            root = Path(__file__).resolve().parents[4]
            tool = Path(sys.argv[sys.argv.index("--") + 1]).name
            project = Path(sys.argv[sys.argv.index("-P") + 1])
            if not project.is_absolute() or not project.is_file():
                raise SystemExit("driver did not supply its snapshot project")
            workspace = project.parent
            if tool == "gnatprove":
                shutil.copytree(root / "reports", workspace / "obj/gnatprove")
                (root / "proof_completed").write_text(str(workspace))
            elif tool == "gprbuild":
                (root / "build_invoked").touch()
                executable = workspace / "bin/main"
                executable.parent.mkdir(parents=True)
                executable.write_text("#!/bin/sh\\nexit 0\\n")
                executable.chmod(0o755)
            else:
                raise SystemExit("unexpected external tool")
            '''))
        host.alr.chmod(0o755)

        author = directory / "author"
        shutil.copytree(CASES / "pair-production-io/src", author)
        reports = host.root / "reports"
        phase1 = reports / "phase1"
        phase1.mkdir(parents=True)
        for unit, rows in (("main", MAIN), (UNIT, PACKAGE)):
            for destination in (reports, phase1):
                (destination / f"{unit}~1.ali").write_text("\n".join(rows) + "\n", encoding="ascii")
        (reports / "main~1.spark").write_text(json.dumps(report(scope="main")), encoding="ascii")
        files = FINITE_CASES["production_empty"]["reports"]
        for unit in ("silver_io", "silver_output_libc", "silver_arguments", "silver_runtime"):
            filename = unit + ".spark"
            (reports / filename).write_bytes(blob(files[filename]))

        package_report = reports / f"{UNIT}~1.spark"
        package_report.write_text(json.dumps(report()), encoding="ascii")
        missing_witness = report()
        witness = next(record for record in missing_witness["proof"] if record["rule"] == NONTERMINATION)
        missing_witness["proof"].remove(witness)
        wrong_edge = change(PACKAGE, P_CALL, P_CALL.replace(INC, DEC))
        cases = (
            ("complete", None, "", None),
            ("missing worker witness", package_report, json.dumps(missing_witness),
             "Verification failure for admitted Silver: missing or incomplete package evidence."),
            ("mismatched indexed ALI", phase1 / f"{UNIT}~1.ali", "\n".join(wrong_edge) + "\n",
             "Verification failure for admitted Silver: incomplete task-call evidence."),
        )
        self.replay(host, directory, author, cases)

        # The second pass uses unmodified Linux producer bytes for an entry.
        # Removing a required entry claim or a queue row must stop publication,
        # even if the producer returned zero and both ALIs agree.
        shutil.rmtree(reports)
        entry_fixtures.reports("mailbox2", reports)
        entry_fixtures.original("mailbox2", author)
        data = json.loads(package_report.read_bytes())
        action, = (int(k) for k, v in data["entities"].items() if v["name"].endswith(".Gate.Take"))
        claim, = (r for r in data["assumptions"]
                  if r["claim"] == {"arg": action, "predicate": "CLAIM_AORTE"})
        data["assumptions"].remove(claim)
        self.replay(host, directory, author, (
            ("complete entry", None, "", None),
            ("missing entry safety claim", package_report, json.dumps(data),
             "Verification failure for admitted Silver: missing or incomplete package evidence."),
        ))
        for destination in (reports, phase1):
            path = destination / f"{UNIT}~1.ali"
            rows = path.read_bytes().splitlines(keepends=True)
            queue, = (row for row in rows if row.startswith(b"GG EK_MAX_QUEUE_LENGTH "))
            rows.remove(queue)
            path.write_bytes(b"".join(rows))
        self.replay(host, directory, author, (
            ("missing queue in both ALIs", None, "",
             "Verification failure for admitted Silver: incomplete task-call evidence."),
        ))

    def replay(self, host: HostLayout, directory: Path, author: Path, cases) -> None:
        proof = host.root / "proof_completed"
        build = host.root / "build_invoked"
        originals = {path.name: path.read_bytes() for path in author.iterdir()}
        for case, changed, replacement, diagnostic in cases:
            with self.subTest(case=case):
                proof.unlink(missing_ok=True)
                build.unlink(missing_ok=True)
                if changed is not None:
                    original = changed.read_bytes()
                    changed.write_text(replacement, encoding="ascii")
                try:
                    result = subprocess.run(
                        [host.compiler / "bin/silver", "compile", author / "main.adb"],
                        cwd=directory, capture_output=True, text=True, timeout=30)
                finally:
                    if changed is not None:
                        changed.write_bytes(original)
                output = result.stdout + result.stderr
                self.assertTrue(proof.is_file(), output)
                workspace = Path(proof.read_text())
                self.assertEqual(workspace.parent, host.artifacts)
                self.assertEqual({name: (workspace / name).read_bytes() for name in originals}, originals)
                self.assertEqual({name: (author / name).read_bytes() for name in originals}, originals)
                self.assertEqual(result.returncode, 0 if diagnostic is None else 3, output)
                self.assertEqual(build.is_file(), diagnostic is None, output)
                self.assertEqual((workspace / "bin/main").is_file(), diagnostic is None, output)
                self.assertEqual("Executable:" in output, diagnostic is None, output)
                if diagnostic is not None:
                    self.assertIn(diagnostic, output)


if __name__ == "__main__":
    unittest.main()
