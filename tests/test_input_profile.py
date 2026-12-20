"""Membership checks for the finite, single-unit line-input form."""
from pathlib import Path
import tempfile
import unittest

from tests.test_silver import invoke


HEADER = "with Silver_IO.Input; procedure Main is pragma SPARK_Mode (On); "
DECLARATIONS = (f'Line : String := "{" " * 64}"; N : Integer := 0; Status : Integer := 0; '
                'Active : Boolean := True; ')
READ = "Silver_IO.Input.Read_Line (Line, N, Status);"


def program(body=READ, declarations=DECLARATIONS):
    return HEADER + declarations + "begin " + body + " end Main;"


class InputProfileTests(unittest.TestCase):
    def check(self, source, expected):
        data = source.encode("ascii")
        with tempfile.TemporaryDirectory(prefix="silver-input-") as directory:
            path = Path(directory) / "author.adb"
            path.write_bytes(data)
            result = invoke("check", path)
            self.assertEqual(result.returncode, expected, result.stdout)
            self.assertEqual(path.read_bytes(), data)

    def test_ordered_reads_and_control(self):
        other = f'Other : String := "{"x" * 64}";'
        self.check(program(f'''
           {READ}
           for Turn in 0 .. 4096 loop
              if Active then
                 Silver_IO.Input.Read_Line (Other, Status, N);
                 if Turn = 2 and then N /= 0 then
                    Active := False;
                 elsif Status = 2 and then Other (1 .. 2) = "a""" then
                    Silver_IO.Put_Line ("--");
                 elsif not Active or else Line (1 .. 1) /= "X" then
                    null;
                 else
                    for J in 4 .. 3 loop
                       if Turn = 0 then {READ} end if;
                    end loop;
                 end if;
              end if;
           end loop;
           for TURN in 0 .. 0 loop null; end loop;
           {READ}
        ''', other + DECLARATIONS), 0)

    def test_original_bytes_and_capacity(self):
        quoted = '"' * 2 + "a" * 63
        spelling = program(f'for T in 2 .. 1 loop {READ} end loop; '
                           f'if Line (1 .. 64) = "{quoted}" then null; end if;').upper()
        source = spelling.replace("SILVER_IO.", "sIlVer_IO -- dot\r.\t")
        source += "--" + ("x" * (4096 - len(source) - 2))
        self.check(source, 0)
        self.check(source + "x", 2)
        self.check(source[:-1] + "\0", 2)

    def test_targets_and_declarations(self):
        for actuals in ("Line, N, n", "N, Line, Status", "Line, Active, N",
                        "Line (1 .. 64), N, Status", "Line, +N, Status", "Line, N",
                        "Line, N, Missing", "Line, N, Status, N", "Line => Line, N, Status"):
            with self.subTest(actuals=actuals):
                self.check(program(READ.replace("Line, N, Status", actuals)), 2)
        for item in ("N : Integer := 0;", "True : Integer := 0;", "Integer : Boolean := True;",
                     "Silver_IO : Boolean := True;", "Bad__Name : Boolean := True;"):
            with self.subTest(item=item):
                self.check(program(declarations=DECLARATIONS + item), 2)
        for old, new in (("String", "constant String"), ("Integer", "Integer range 0 .. 64"),
                         (" " * 64, " " * 63), (" " * 64, " " * 65), ("0", "00"), ("0", "4097")):
            with self.subTest(replacement=new):
                self.check(program(declarations=DECLARATIONS.replace(old, new, 1)), 2)

    def test_statement_placement_and_scope(self):
        for body in ("null;", 'Silver_IO.Put_Line ("No read");', "Read_Line (Line, N, Status);",
                     READ + 'Silver_IO.Put_Line (Line);', READ + " Active := N;",
                     f"for N in 1 .. 2 loop {READ} end loop;",
                     "for I in 1 .. 2 loop Silver_IO.Input.Read_Line (Line, N, I); end loop;",
                     f"for I in 1 .. 2 loop for i in 1 .. 2 loop {READ} end loop; end loop;",
                     f"for I in 1 .. 2 loop {READ} end loop; if i = 1 then null; end if;",
                     f"for I in 1 . . 2 loop {READ} end loop;",
                     f"if Active then {READ} else elsif Active then null; end if;",
                     f"if Active then {READ} else null; else null; end if;",
                     f"if Active then {READ} elsif Active then end if;",
                     f"if Active then {READ} end loop;", f"if Active then {READ}",
                     f"if Active then else {READ} end if;", READ + " for I in 1 .. 2 loop end loop;"):
            with self.subTest(body=body):
                self.check(program(body), 2)
        for test in ("Line", "N", "not N = 1", "N = 1 and Active", "Active or not Active",
                     "Active and then Active or else Active", "Active and then", "N / = 1",
                     'Line (0 .. 1) = "a"', 'Line (1 .. 0) = ""', 'Line (1 .. 2) = "a"',
                     'Line (1 .. N) = "a"',
                     f'Line (1 .. 65) = "{"x" * 65}"'):
            with self.subTest(test=test):
                self.check(program(f"if {test} then {READ} end if;"), 2)

    def test_literal_boundary(self):
        self.check(program(f'if Line (1 .. 1) = "[" then {READ} end if;'), 0)
        self.check(program(f'if Line (1 .. 1) = "["then {READ} end if;'), 2)

    def test_context_and_footer(self):
        for context in ("with Silver_IO;", "with Silver_IO.Input; with Silver_Arguments;",
                        "with Silver_IO.Input; use Silver_IO;", "with Silver_IO.Input, Silver_IO;"):
            with self.subTest(context=context):
                self.check(program().replace("with Silver_IO.Input;", context), 2)
        self.check(program() + " null;", 2)
        self.check(program().replace("end Main;", "end;"), 2)
        self.check(program().replace("Read_Line ", "Read_Line_Now "), 2)
