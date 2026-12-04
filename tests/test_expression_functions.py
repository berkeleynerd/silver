"""Actual Ada expression-function bodies retain existing signatures and domains."""
import json
import unittest

from tests import test_library_packages as packages
from tests import test_shared_bindings as shared

program = shared.program
output = shared.output


class ExpressionFunctionTests(unittest.TestCase):
    setUp = shared.SharedBindingsTests.setUp
    check = shared.SharedBindingsTests.check
    compile = shared.SharedBindingsTests.compile
    run_program = shared.SharedBindingsTests.run_program

    def test_admission_both_body_forms_and_nested_earlier_calls(self) -> None:
        definitions = (
            b'subtype Small is Integer range -10..10;subtype Product is Integer range -100..100;'
            b'function Id(X:in Small)return Small is(X);'
            b'function Multiply(Left:in Small;Right:in Small)return Product is(Left*Right);'
            b'function Nonzero(X:in Small)return Boolean is(X/=0);'
            b'function Nested(X:in Small)return Product is(Multiply(Id(X),Right=>Id(-2)));'
            b'function Ordinary(X:in Small)return Product is begin return Nested(X);end Ordinary;'
            b'R:Integer:=Ordinary(2);F:Boolean:=Nonzero(Id(1));')
        self.check(program(definitions, b'R:=Multiply(Id(2),Id(3));F:=Nonzero(Id(0));'))

    def test_admission_named_array_inputs_keep_full_component_domains(self) -> None:
        definitions = (
            b'subtype Small is Integer range -10..10;subtype Total is Integer range -20..20;'
            b'subtype Index is Integer range 1..2;type Pair is array(1..2)of Small;'
            b'function Pick(A:in Pair;I:in Index)return Small is(A(I));'
            b'function Sum(A:in Pair)return Total is(A(1)+Pick(A,2));'
            b'A:Pair:=(2,3);R:Integer:=0;')
        self.check(program(definitions, b'R:=Sum(A);R:=Pick(A,1);'))
        self.check(program(definitions.replace(b'I:in Index', b'I:in Integer'), b'null;'), 2)
        self.check(program(definitions.replace(b'return Total is(A(1)+', b'return Small is(A(1)+'), b'null;'), 2)

    def test_admission_unused_bodies_still_check_the_complete_domain(self) -> None:
        for definition in (
            b'function F(X:in Integer)return Integer is(X+1);',
            b'function F(X:in Integer)return Integer is(1/X);',
            b'function F(X:in Integer)return Integer is(abs X);',
            b'subtype Small is Integer range 0..9;function F(X:in Integer)return Small is(X);',
            b'function F(X:in Integer)return Integer is(F(X));',
            b'function F(X:in Integer)return Integer is(G(X));'
            b'function G(X:in Integer)return Integer is(X);',
        ):
            with self.subTest(definition=definition):
                self.check(program(definition, b'null;'), 2)
        self.check(program(b'subtype Small is Integer range 0..9;'
                           b'function F(X:in Small)return Integer is(X+1);', b'null;'))

    def test_admission_expression_body_does_not_expand_signature_or_capture_scope(self) -> None:
        for definition in (
            b'function F return Integer is(1);',
            b'function F()return Integer is(1);',
            b'function F(X:Integer)return Integer is(X);',
            b'function F(X:in Integer)return Integer is X;',
            b'function F(X:in Integer)return Boolean is(X);',
            b'function F(X:in Boolean)return Integer is(X);',
            b'K:Integer:=1;function F(X:in Integer)return Integer is(K);',
            b'function F(X:in Integer)return Integer is(X);end F;',
        ):
            with self.subTest(definition=definition):
                self.check(program(definition, b'null;'), 2)

    def test_native_expression_functions_and_array_arguments_preserve_original_source(self) -> None:
        definitions = (
            b'subtype Small is Integer range -10..10;subtype Total is Integer range -20..20;'
            b'subtype Index is Integer range 1..2;type Pair is array(1..2)of Small;'
            b'function Pick(A:in Pair;I:in Index)return Small is(A(I));'
            b'function Sum(A:in Pair)return Total is(A(1)+Pick(A,2));'
            b'function Nonzero(X:in Small)return Boolean is(X/=0);A:Pair:=(2,3);')
        body = (output(b"Integer'Image(Sum(A))")
                + b'if Nonzero(Pick(A,1)) then ' + output(b'"yes"') + b'end if;')
        executable, _ = self.compile(program(definitions, body), 'static',
                                     functions=('Pick', 'Sum', 'Nonzero'))
        self.run_program(executable, b' 5\nyes\n')


class PackageExpressionFunctionTests(unittest.TestCase):
    setUp = packages.LibraryPackageTests.setUp
    write = packages.LibraryPackageTests.write
    check = packages.LibraryPackageTests.check
    compile = packages.LibraryPackageTests.compile

    def test_admission_package_specifications_remain_signatures(self) -> None:
        specification = (b'package P is pragma SPARK_Mode(On);subtype Small is Integer range 0..9;'
                         b'function Read return Small;function Id(X:in Small)return Small;end P;')
        body = (b'package body P is pragma SPARK_Mode(On);Stored:Small:=3;'
                b'function Read return Small is(Stored);'
                b'function Id(X:in Small)return Small is(X);end P;')
        self.check(packages.main(b'R:P.Small:=0;', b'R:=P.Id(P.Read);'),
                   specification=specification, body=body)
        self.check(packages.main(), 2, specification=specification.replace(
            b'function Read return Small;', b'function Read return Small is(3);'), body=body)
        for changed in (body.replace(b'Id(X:in', b'Id(Y:in').replace(b'is(X)', b'is(Y)'),
                        body.replace(b'return Small is(X)', b'return Integer is(X)'),
                        body.replace(b'is(Stored)', b'is(Id(Stored))')):
            self.check(packages.main(), 2, specification=specification, body=changed)

    def test_native_package_operator_chains_and_unused_expression_body(self) -> None:
        specification = (
            b'package P is pragma SPARK_Mode(On);\n'
            b'subtype Small is Integer range 0..9;\n'
            b'C:constant Integer:=1+2+3;\n'
            b'function Ordinary(X:in Small)return Integer;\n'
            b'function Expression(X:in Small)return Integer;\n'
            b'function Dormant(X:in Integer)return Integer;\n'
            b'end P;')
        body = (
            b'package body P is pragma SPARK_Mode(On);\n'
            b'function Ordinary(X:in Small)return Integer is\n'
            b'begin return X+2-1;end Ordinary;\n'
            b'function Expression(X:in Small)return Integer is(X+2-1);\n'
            b'function Dormant(X:in Integer)return Integer is(0);\n'
            b'end P;')
        source = packages.main(statements=output(
            b"Integer'Image(P.C)&Integer'Image(P.Ordinary(3))&Integer'Image(P.Expression(3))"))
        package = {
            'name': 'P', 'functions': ('Ordinary', 'Expression', 'Dormant'),
            'procedures': {}, 'formals': {'Ordinary': (('X', 'in'),),
                                         'Expression': (('X', 'in'),),
                                         'Dormant': (('X', 'in'),)},
            'states': (), 'writes': {}, 'assigned': False,
        }
        self.check(source, specification=specification, body=body)
        workspace = self.compile(source, specification=specification, body=body,
                                 expected=b' 6 4 4\n', kind='static', package=package)
        report = json.loads((workspace / 'obj/gnatprove/p~1.spark').read_text())
        reassociation = [item for item in report['warn_error']
                         if item['rule'] == 'operator-reassociation']
        # The static specification chain folds; only the two body chains warn.
        self.assertEqual({(item['file'], item['line']) for item in reassociation},
                         {('p.adb', 3), ('p.adb', 4)})
        dormant = next(key for key, item in report['entities'].items()
                       if item['name'] == 'P.Dormant')
        self.assertEqual(report['spark'][dormant], 'all')
        termination = [item for item in report['flow']
                       if item.get('entity') == int(dormant)
                       and item.get('rule') == 'SUBPROGRAM_TERMINATION']
        self.assertEqual([(item['file'], item['line'], item['col']) for item in termination],
                         [('p.ads', 6, 10)])
        unused = [item for item in report['flow'] if item.get('rule') == 'UNUSED_VARIABLE']
        self.assertEqual([(item['entity'], item['file'], item['line'], item['col'],
                           item['message']['text']) for item in unused],
                         [(int(dormant), 'p.ads', 6, 18, 'unused variable "X"')])


    def test_native_package_expression_reads_capture_the_state_at_each_call(self) -> None:
        specification = (
            b'package P is pragma SPARK_Mode(On);subtype Small is Integer range 0..9;'
            b'subtype Total is Integer range 0..18;function Read return Small;'
            b'function Twice(X:in Small)return Total;function Snapshot return Total;'
            b'procedure Set_Value(Value:in Small);end P;')
        body = (
            b'package body P is pragma SPARK_Mode(On);Stored:Small:=3;'
            b'function Read return Small is(Stored);'
            b'function Twice(X:in Small)return Total is(X+X);'
            b'function Snapshot return Total is(Twice(Read));'
            b'procedure Set_Value(Value:in Small)is begin Stored:=Value;end Set_Value;end P;')
        source = packages.main(
            b'K:constant P.Total:=P.Snapshot;',
            b"P.Set_Value(7);Silver_IO.Put_Line(Integer'Image(K)&Integer'Image(P.Snapshot));")
        package = {
            'name': 'P', 'functions': ('Read', 'Twice', 'Snapshot'),
            'procedures': {'Set_Value': ()},
            'formals': {'Read': (), 'Twice': (('X', 'in'),), 'Snapshot': (),
                        'Set_Value': (('Value', 'in'),)},
            'states': ('Stored',), 'writes': {'Set_Value': ('Stored',)}, 'assigned': True,
        }
        self.compile(source, specification=specification, body=body,
                     expected=b' 6 14\n', package=package)


if __name__ == '__main__':
    unittest.main()
