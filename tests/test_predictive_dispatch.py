"""Call-free agreement controls for predictive scalar dispatch."""
from pathlib import Path
import tempfile
import unittest

from tests import test_shared_bindings as shared

program = shared.program


class PredictiveDispatchTests(unittest.TestCase):
    check = shared.SharedBindingsTests.check

    def setUp(self) -> None:
        temporary = tempfile.TemporaryDirectory(prefix='silver predictive dispatch-')
        self.addCleanup(temporary.cleanup)
        self.source = Path(temporary.name).resolve() / 'dispatch.adb'

    def test_grouped_typed_relations_and_boolean_operands(self) -> None:
        declarations = (b'A:array(1..2)of Boolean:=(True,False);'
                        b'I:array(1..2)of Integer:=(1,2);'
                        b'F:Boolean:=False;S:String:="ab";C:Character:=\'a\';')
        for condition in (
            b'((A((1))))', b'((A((1))))=False',
            b'((A(1)=A(2)))', b'((A(1) and then A(2)))=F',
            b'((I((1))))=1', b'((I(1)=I(2)))=F',
            b'((S((1))))=((C))', b'((S(1)=C))=F',
            b'((S((1)..(2))))=((S))', b'((S(1..2)=S))=F',
            b'((Integer\'Image(I(1))))=" 1"',
        ):
            with self.subTest(condition=condition):
                self.check(program(declarations, b'F:=' + condition + b';'))

    def test_group_scan_ignores_character_string_and_comment_delimiters(self) -> None:
        declarations = b'F:Boolean:=False;S:String:="ab";C:Character:=\'a\';'
        for condition in (
            b'((C=\'(\'))', b'((C=\')\'))', b'((C=\'"\'))', b"((C='''))",
            b'((S="(..) and then ="))', b'((S="x""(=)""y"))',
            b'((C -- ) = and then .. "\n))=\'a\'',
            b'((S(1 -- .. ) =\n)))=C',
            b'((S(1 -- )\n .. 2)))=S',
        ):
            with self.subTest(condition=condition):
                self.check(program(declarations, b'F:=' + condition + b';'))

    def test_postfix_payloads_do_not_become_outer_boolean_groups(self) -> None:
        declarations = (b'A:array(1..2)of Boolean:=(True,False);'
                        b'I:array(1..2)of Integer:=(1,2);'
                        b'F:Boolean:=False;S:String:="ab";C:Character:=\'a\';')
        for condition in (
            b'((A(1=1)))', b'((I(True)))=1', b'((S(1=1)))=C',
            b'((S(1..2)))=C', b'((S(1)))=S', b'((A(1)))=1',
            b'((I(1)))=F', b'((A(1..2)))',
            b'((Missing(1)))=F', b'((True(1)))=F',
            b'((A(1)', b'((S(1..)))=S', b'((C=', b'(()))',
        ):
            with self.subTest(condition=condition):
                self.check(program(declarations, b'F:=' + condition + b';'), 2)

    def test_grouping_retains_short_circuit_reached_flow(self) -> None:
        declarations = b'N:Integer range 0..1:=0;F:Boolean:=False;'
        for operator, status in ((b'and then', 0), (b'and', 2), (b'xor', 2)):
            condition = b'((N/=0)) ' + operator + b' ((1/N)=1)'
            with self.subTest(operator=operator):
                self.check(program(declarations, b'F:=' + condition + b';'), status)

    def test_boolean_and_integer_grouping_at_source_limit(self) -> None:
        for declarations, atom in ((b'F:Boolean:=False;', b'True'),
                                   (b'F:Boolean:=False;', b'1=1'),
                                   (b'F:Boolean:=False;I:Integer:=1;', b'I=1')):
            base = program(declarations, b'F:=' + atom + b';')
            depth = (4096 - len(base)) // 2
            source = program(declarations, b'F:=' + b'(' * depth + atom + b')' * depth + b';')
            self.check(source + b' ' * (4096 - len(source)))


if __name__ == '__main__':
    unittest.main()
