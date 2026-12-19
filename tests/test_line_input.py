"""Compile original Silver sources and exercise the reader and its selected evidence."""
from contextlib import contextmanager
import json
import os
from pathlib import Path
import pty
import re
import select
import shutil
import subprocess
import sys
import tempfile
import termios
import unittest

from scripts.check_evidence import EvidenceError, audit_reports, input_inventory
from tests.test_input_profile import READ, program
from tests.test_silver import HOST, ROOT, invoke


def reader():
    # Inspect all 64 cells after failure and exact padding after a short success.
    arms = "".join(f'elsif Status = {n} then Silver_IO.Put_Line ("{n}");\n' for n in range(1, 7))
    return program(f"""
    for Turn in 1 .. 4 loop
       {READ}
       if Status = 0 then
          if N = 4 and then Line (1 .. 64) = "look{" " * 60}" then
             Silver_IO.Put_Line ("Hall");
          elsif N = 64 and then Line (1 .. 64) = "{"x" * 64}" then
             Silver_IO.Put_Line ("full");
          elsif N = 0 and then Line (1 .. 64) = "{" " * 64}" then
             Silver_IO.Put_Line ("empty");
          else
             Silver_IO.Put_Line ("ok");
          end if;
       elsif N /= 0 or else Line (1 .. 64) /= "{" " * 64}" then
          Silver_IO.Put_Line ("stale");
       {arms}
       end if;
    end loop;
    """)


def compile_original(case, source):
    with tempfile.TemporaryDirectory(prefix="input-original-") as folder:
        path = Path(folder, "commands.adb")
        path.write_bytes(source)
        result = invoke("compile", path, timeout=240)
        if result.returncode != 0:
            raise AssertionError(result.stdout)
        executable = ROOT / re.search(r"^Executable: (.+)$", result.stdout, re.MULTILINE)[1]
        job = executable.parent.parent
        if job.parent != HOST.artifacts or not job.name.startswith("program-"):
            raise AssertionError(f"unexpected job directory {job}")
        case.addClassCleanup(shutil.rmtree, job)
        if (job / "main.adb").read_bytes() != source or path.read_bytes() != source:
            raise AssertionError("Main snapshot and original bytes disagree")
        return executable


def audit(job):
    return audit_reports(job / "obj/gnatprove",
                         {"main", "silver_io", "silver_arguments", "silver_io-input",
                          "silver_output_libc", "silver_runtime", "silver_input_libc"},
                         {"silver_output_libc", "silver_runtime", "silver_input_libc"},
                         input_main=job / "main.adb")


@contextmanager
def replace_bytes(path, data):
    original = path.read_bytes()
    try:
        path.write_bytes(data)
        yield
    finally:
        path.write_bytes(original)


class LineInputTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        source = reader().replace("Silver_IO.Input.Read_Line", "Silver_IO.\n\rInput.\r\n\tRead_Line")
        cls.executable = compile_original(cls, source.encode("ascii"))
        cls.job = cls.executable.parent.parent
        cls.reports = cls.job / "obj/gnatprove"

    def expect(self, data, replies, status=0, *, stdin=None):
        result = subprocess.run([self.executable], input=data, stdin=stdin, capture_output=True, timeout=5)
        self.assertEqual(result.returncode, status, result.stderr)
        self.assertEqual(result.stderr, b"")
        self.assertEqual(result.stdout, "".join(item + "\n" for item in replies.split()).encode())

    def test_boundaries(self):
        self.expect(b"", "2 2 2 2")
        self.expect(b"\nlook\nlook \n", "empty Hall ok 2")
        self.expect(b"x" * 64 + b"\nlook\n", "full Hall 2 2")
        for size in (1, 63, 64, 65, 111, 112, 113, 512):
            data = b"x" * size
            with self.subTest(size=size):
                if size >= 112:
                    self.expect(data + b"\nlook\n", "4 4 4 4", 1)
                    self.expect(data, "4 4 4 4", 1)
                else:
                    self.expect(data, ("5" if size <= 64 else "1") + " 2 2 2")
                    if size != 64:
                        self.expect(data + b"\nlook\n", ("ok" if size < 64 else "1") + " Hall 2 2")
        for byte in (0, 9, 13, 31, 32, 126, 127, 128, 255):
            with self.subTest(byte=byte):
                self.expect(bytes([byte]) + b"\nlook\n", ("ok" if 32 <= byte <= 126 else "6") + " Hall 2 2")
        self.expect(b"\0" + b"x" * 64 + b"\nlook\n", "1 Hall 2 2")
        self.expect(b"\0", "5 2 2 2")

    def test_flush_before_next_read(self):
        with subprocess.Popen([self.executable], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, bufsize=0) as child:
            try:
                for command, reply in ((b"look\n", b"Hall\n"), (b"x\n", b"ok\n"), (b"look\n", b"Hall\n")):
                    child.stdin.write(command)
                    self.assertTrue(select.select([child.stdout], [], [], 5)[0])
                    self.assertEqual(child.stdout.readline(), reply)
                self.assertEqual(child.communicate(timeout=5), (b"2\n", b""))
                self.assertEqual(child.returncode, 0)
            finally:
                if child.poll() is None:
                    child.kill()

    @unittest.skipUnless(sys.platform.startswith("linux"), "Linux canonical terminal VEOF")
    def test_terminal_eof_during_discard(self):
        for size in (0, 4, 64, 65, 111):
            with self.subTest(size=size):
                master, slave = pty.openpty()
                try:
                    config = termios.tcgetattr(slave)
                    config[3] = (config[3] | termios.ICANON) & ~termios.ECHO
                    config[6][termios.VEOF] = b"\x04"
                    termios.tcsetattr(slave, termios.TCSANOW, config)
                    # VEOF after bytes first releases the pending bytes. The
                    # next VEOF returns zero, with another record still queued.
                    data = (b"x" * size + b"\x04" if size else b"") + b"\x04look\n"
                    self.assertEqual(os.write(master, data), len(data))
                    first = "2" if size == 0 else "5" if size <= 64 else "1"
                    self.expect(None, first + " 2 2 2", stdin=slave)
                    self.assertTrue(select.select([slave], [], [], 2)[0])
                    self.assertEqual(os.read(slave, 64), b"look\n")
                finally:
                    os.close(master)
                    os.close(slave)

    def test_read_error_including_after_prefix(self):
        for size in (0, 4, 70, 111):
            with self.subTest(size=size):
                read, write = os.pipe()
                try:
                    os.set_blocking(read, False)
                    if size:
                        self.assertEqual(os.write(write, b"x" * size), size)
                    self.expect(None, "3 3 3 3", 1, stdin=read)
                finally:
                    os.close(read)
                    os.close(write)

    @unittest.skipUnless(Path("/dev/full").exists(), "requires a failing output device")
    def test_failed_output_persists_across_input(self):
        with open("/dev/full", "wb") as sink:
            result = subprocess.run([self.executable], input=b"look\nlook\n", stdout=sink,
                                    stderr=subprocess.PIPE, timeout=5)
        self.assertEqual(result.returncode, 1, result.stderr)

    def test_call_positions_preserve_line_endings(self):
        source = self.job / "main.adb"
        original = source.read_bytes()
        self.assertIn(b"Silver_IO.\n\rInput.\r\n\tRead_Line", original)
        input_inventory(source, self.reports)
        # Swapping the first pair moves the read, even though the tokens agree.
        with replace_bytes(source, original.replace(b"\n\r", b"\r\n", 1)):
            with self.assertRaisesRegex(EvidenceError, "original call references disagree"):
                input_inventory(source, self.reports)

    def test_ali_calls_belong_to_the_declaring_file(self):
        path = self.reports / "main~1.ali"
        original = path.read_bytes()
        header = re.search(rb"(?m)^X \d+ silver_io-input\.ads\r?\n", original)[0]
        read = re.search(rb"(?m)^23U14\*Read_Line [^\n]*\n", original)[0]
        # Preserve the call and its exact Main coordinates in both phases,
        # but move its declaration into the preceding parent package.
        moved = original.replace(read, b"").replace(header, read + header)
        wrong_id = original.replace(header, b"X 0 silver_io-input.ads\n")
        for mutation, diagnostic in ((moved, "original call references disagree"),
                                     (wrong_id, "inconsistent ALI file section")):
            with self.subTest(diagnostic=diagnostic), replace_bytes(path, mutation), \
                    replace_bytes(self.reports / "phase1" / path.name, mutation):
                with self.assertRaisesRegex(EvidenceError, diagnostic):
                    input_inventory(self.job / "main.adb", self.reports)

    def test_selected_input_evidence(self):
        summary = audit(self.job)
        self.assertEqual(summary["units"], 7)
        self.assertEqual(summary["flow_checks"], 27)
        self.assertEqual(summary["proof_checks"], 64 + 4)
        for name in ("silver_io-input.ads", "silver_io-input.adb", "silver_input_libc.ads"):
            with self.subTest(name=name), replace_bytes(self.job / name, b"-- changed"):
                with self.assertRaises(EvidenceError):
                    audit(self.job)
        for name, mutate in (
            ("silver_io-input.spark", lambda d: d["proof"].pop()),
            ("silver_io-input.spark", lambda d: d["flow"].append(d["flow"][0])),
            ("silver_io-input.spark", lambda d: d["flow"][0].update(entity=2)),
            ("silver_io-input.spark", lambda d: d["proof"][0].update(check_col=1)),
            ("silver_io-input.spark", lambda d: d["assumptions"][0]["assumptions"].pop()),
            ("silver_input_libc.spark", lambda d: d["spark"].clear()),
            ("main~1.spark", lambda d: d["proof"].clear()),
            ("main~1.spark", lambda d: d["flow"][0].pop("unproved_status")),
            ("main~1.spark", lambda d: d["assumptions"][0]["assumptions"].pop()),
            ("main~1.spark", lambda d: d["proof"][0].update(line=1, check_line=1)),
        ):
            path = self.reports / name
            report = json.loads(path.read_bytes())
            mutate(report)
            with self.subTest(name=name), replace_bytes(path, json.dumps(report).encode()):
                with self.assertRaises(EvidenceError):
                    audit(self.job)
        for name in ("main.gnat-json", "phase1/main~1.ali"):
            with self.subTest(name=name), replace_bytes(self.reports / name, b"{}"):
                with self.assertRaises(EvidenceError):
                    audit(self.job)
        self.assertEqual(audit(self.job), summary)

    def test_full_source_and_eliminated_calls(self):
        # Two overwritten calls and a syntactically present, empty loop.
        # Exercise tabs, comment boundaries, mixed case and ghost-name collisions.
        text = program(f'{READ}{READ} for T in 1 .. 0 loop Silver_IO.Put_Line ("dead"); end loop;')
        text = text.replace("Active :", "Read_Line :").replace("begin ", "Put_Line : Boolean := False; begin ")
        text = text.replace("Line,", "STOP,").replace("Line :", "Stop :").replace("procedure Main", "procedure\tmAiN")
        text = text.replace("Silver_IO.Input.", "Silver_IO -- comment\r.Input.")
        text += "--" + "x" * (4094 - len(text))
        self.assertEqual(len(text), 4096)
        executable = compile_original(type(self), text.encode("ascii"))
        job = executable.parent.parent
        self.assertEqual(audit(job)["proof_checks"], 64)
        self.assertEqual(input_inventory(job / "main.adb", job / "obj/gnatprove")["slices"], set())
        with tempfile.TemporaryFile() as source:
            source.write(b"x" * 112 + b"look\n")
            source.seek(0)
            result = subprocess.run([executable], stdin=source, capture_output=True, timeout=5)
            self.assertEqual((result.returncode, result.stdout, result.stderr), (1, b"", b""))
            self.assertEqual(source.read(), b"look\n")
