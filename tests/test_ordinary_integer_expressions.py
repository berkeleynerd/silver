"""Ada precedence, checked intermediates and ordinary Integer operator syntax."""
from __future__ import annotations

from pathlib import Path
import tempfile
import unittest

from tests import test_shared_bindings as shared

program = shared.program
output = shared.output


class OrdinaryIntegerExpressionTests(unittest.TestCase):
    check = shared.SharedBindingsTests.check
    compile = shared.SharedBindingsTests.compile
    run_program = shared.SharedBindingsTests.run_program

    def setUp(self) -> None:
        temporary = tempfile.TemporaryDirectory(prefix='silver ordinary expressions-')
        self.addCleanup(temporary.cleanup)
        self.source = Path(temporary.name).resolve() / 'operators.adb'

    def test_admission_precedence_and_association_singletons(self) -> None:
        for expression, value in (
            (b'10 - 3 - 2', 5), (b'10 - (3 - 2)', 9),
            (b'20 / 2 / 2', 5), (b'20 / (2 / 2)', 20),
            (b'2 + 3 * 4', 14), (b'(2 + 3) * 4', 20),
            (b'-5 mod 3', -2), (b'(-5) mod 3', 1),
            (b'-5 rem 3', -2), (b'abs (-5) + 2 * 3', 11),
            (b'2 * abs (-3)', 6), (b'+3 * 2 - 1', 5),
        ):
            with self.subTest(expression=expression):
                bound = str(value).encode()
                self.check(program(b'X:Integer range ' + bound + b'..' + bound
                                   + b':=' + expression + b';', b'null;'))

    def test_admission_checks_each_left_associated_intermediate(self) -> None:
        declarations = (b'A:Integer range -2..-1:=-1;'
                        b'B:Integer range 2147483646..2147483647:=2147483647;'
                        b'C:Integer range 0..1:=0;R:Integer:=0;')
        self.check(program(declarations, b'R:=A+B+C;'))
        self.check(program(declarations, b'R:=A+(B+C);'), 2)
        self.check(program(declarations, b'R:=B+C+A;'), 2)
        self.check(program(b'R:Integer:=0;', b'R:=2147483647+1-1;'), 2)

    def test_admission_sign_binds_after_first_whole_term(self) -> None:
        declarations = b'A:Integer:=-2147483648;R:Integer:=0;'
        self.check(program(declarations, b'R:=-A/2;'))
        self.check(program(declarations, b'R:=(-A)/2;'), 2)
        for expression in (b'1+-2', b'1*-2', b'abs -2', b'abs abs 2', b'--2\n',
                           b'2**3', b'1/=2', b'abs2', b'2mod 1'):
            with self.subTest(expression=expression):
                self.check(program(b'R:Integer:=' + expression + b';', b'null;'), 2)

    def test_admission_absolute_value_full_domain_and_minimum(self) -> None:
        for lower, upper, result_lower, result_upper in (
            (-5, -2, 2, 5), (-5, 3, 0, 5), (2, 5, 2, 5),
            (-2147483647, 0, 0, 2147483647),
        ):
            declarations = (f'A:Integer range {lower}..{upper}:={lower};'
                            f'R:Integer range {result_lower}..{result_upper}:={result_lower};').encode()
            self.check(program(declarations, b'R:=abs A;'))
        self.check(program(b'A:Integer:=-1;R:Integer:=0;', b'R:=abs A;'), 2)
        for expression in (b'abs (-2147483648)', b'-(-2147483648)',
                           b'+2147483648', b'-(2147483648)', b'abs 2147483648'):
            self.check(program(b'R:Integer:=' + expression + b';', b'null;'), 2)
        self.check(program(b'R:Integer:=-2147483648;', b'null;'))
        self.check(program(b'R:Integer:=(-2147483648)*0;', b'null;'))

    def test_admission_direct_minimum_must_complete_its_first_term(self) -> None:
        for expression, status in (
            (b'-2147483648 / 2', 2),
            (b'-2147483648 * 0', 2),
            (b'-2147483648 + 1', 0),
            (b'(-2147483648) / 2', 0),
        ):
            with self.subTest(expression=expression):
                self.check(program(b'R:Integer:=' + expression + b';', b'null;'), status)

    def test_admission_abs_tokens_staticness_and_budget(self) -> None:
        for expression in (b'AbS (-2)', b'abs-- comment\n(-2)', b'abs(2)'):
            self.check(program(b'K:constant Integer:=' + expression + b';'
                               b'R:Integer range 0..K:=0;', b'null;'))
        self.check(program(b'A:Integer:=-2;K:constant Integer:=abs A;'
                           b'R:Integer range 0..K:=0;', b'null;'), 2)
        declarations = b'Absent:constant Integer:=1;S:String:="abs + /";'
        unit = b'if abs Absent=1 then null;end if;'
        for count, status in ((63, 0), (64, 2)):
            self.check(program(declarations, b'-- abs + /\n' + unit * count), status)

    def test_admission_ordinary_operators_reach_existing_positions(self) -> None:
        declarations = (b'K:constant Integer:=1+1;'
                        b'A:array(1..2)of Integer:=(1+1,2*2);'
                        b'R:Integer range 0..10:=0;S:String:=Integer\'Image(1+1);')
        body = (b'R:=2+3*2;A(1+1):=R/2;'
                b'if R+1>2*2 then null;end if;'
                b'for I in 1+1..2*2 loop null;end loop;'
                + output(b"Integer'Image(A(1+1))&Integer'Image(abs (-2)+R)"))
        for arguments in (False, True):
            self.check(program(declarations, body, arguments=arguments))

    def test_admission_parentheses_near_source_limit(self) -> None:
        base = program(b'X:Integer:=1;', b'null;')
        depth = (4096 - len(base)) // 2
        source = program(b'X:Integer:=' + b'(' * depth + b'1' + b')' * depth + b';', b'null;')
        self.assertLessEqual(len(source), 4096)
        self.check(source)

    def test_native_dynamic_association_and_signed_term_meaning(self) -> None:
        declarations = (b'A:Integer range 0..10:=10;B:Integer range 2..3:=3;'
                        b'C:Integer range 2..2:=2;N:Integer range 1..5:=5;')
        values = (b'A-B-C', b'A-(B-C)', b'-N mod B', b'(-N) mod B', b'abs (-N)+2*3')
        body = output(b'&"/"&'.join(b"Integer'Image(" + value + b')' for value in values))
        executable, report = self.compile(program(declarations, body), 'static')
        self.run_program(executable, b' 5/ 9/-2/ 1/ 11\n')
        self.assertTrue(any(item['rule'] == 'operator-reassociation'
                            for item in report['warn_error']))


if __name__ == '__main__':
    unittest.main()
