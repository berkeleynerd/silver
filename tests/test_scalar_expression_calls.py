"""Typed nested calls retain domains, incoming flows and declaration identities."""
from pathlib import Path
import tempfile
import unittest

from tests import test_library_packages as packages
from tests import test_shared_bindings as shared

program = shared.program
output = shared.output
SCALARS = (
    b'subtype Small is Integer range -9..9;'
    b'subtype Index is Integer range 1..2;'
    b'function Id(X:in Small)return Small is begin return X;end Id;'
    b'function Index_Of(X:in Index)return Index is begin return X;end Index_Of;'
    b'function Flip(B:in Boolean)return Boolean is begin return not B;end Flip;')


class ScalarExpressionCallTests(unittest.TestCase):
    check = shared.SharedBindingsTests.check
    check_full_route = shared.SharedBindingsTests.check_full_route
    compile = shared.SharedBindingsTests.compile
    run_program = shared.SharedBindingsTests.run_program
    write = packages.LibraryPackageTests.write
    check_package = packages.LibraryPackageTests.check

    def setUp(self) -> None:
        temporary = tempfile.TemporaryDirectory(prefix='silver expression calls-')
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name).resolve()
        self.source = self.directory / 'calls.adb'
        self.specification = self.directory / 'p.ads'
        self.body = self.directory / 'p.adb'

    def test_calls_reach_typed_executable_positions_in_both_shells(self) -> None:
        declarations = SCALARS + (
            b'R:Integer:=0;B:Boolean:=False;S:String:="ab";C:Character:=\'a\';'
            b'A:array(1..2)of Small:=(1,2);'
            b'Flags:array(1..2)of Boolean:=(False,True);')
        statements = (
            b'R:=Id(2)+Id(3)*2;R:=-Id(2);R:=abs Id(-2);'
            b'B:=Flip(Flip(True));A(Index_Of(1)):=Id(3);'
            b'Flags(Index_Of(2)):=Flip(False);R:=Id(A(Index_Of(1)));'
            b'C:=S(Index_Of(2));S(Index_Of(1)):=C;S:=Integer\'Image(Id(3));'
            b'if Flip(False) and then Id(1)<Id(2) then null;end if;'
            b'if Integer\'Image(Id(2))=" 2" then null;end if;'
            b'for I in Index_Of(1)..Index_Of(2) loop R:=Id(1);end loop;'
            + output(b"Integer'Image(Id(Id(2)))"))
        for arguments in (False, True):
            with self.subTest(arguments=arguments):
                self.check(program(declarations, statements, arguments=arguments))

    def test_slice_endpoints_keep_conditional_staticness_restriction(self) -> None:
        declarations = SCALARS + b'S:String:="ab";'
        statement = output(b'S(Index_Of(1)..Index_Of(2))')
        self.check(program(declarations, statement))
        self.check(program(declarations, b'if True then ' + statement + b'end if;'), 2)
        self.check(program(declarations, statement, arguments=True), 2)
        declarations += b'B:Boolean:=False;'
        for relation, status in (
            (b'S(Index_Of(1)..2)=S and then True', 0),
            (b'True and then S(Index_Of(1)..2)=S', 2),
            (b'False or else S(1..Index_Of(2))=S', 2),
            (b'True and then S(1..2)=S', 0),
        ):
            with self.subTest(relation=relation):
                self.check(program(declarations, b'B:=' + relation + b';'), status)
        self.check(program(declarations, b'B:=True and then False;B:=S(1..Index_Of(2))=S;'))

    def test_string_comparisons_check_elaborating_concatenation_prefixes(self) -> None:
        for upper in (b'1', b'2147483647'):
            declarations = (b'subtype Index is Integer range 1..' + upper + b';'
                            b'function Id(X:in Index)return Index is begin return X;end Id;'
                            b'S:String:="x";T:String:="xx";')
            wide = upper != b'1'
            for operand, initializer_status in (
                (b'S(Id(1)..1)', 0),
                (b'T(Id(1)..2)', 0),
                (b'S(Id(1)..1)&"x"', 2 if wide else 0),
                (b'S(Id(1)..1)&(""&"x")', 2 if wide else 0),
                (b'S&(S(Id(1)..1)&"x")', 0),
                (b'S(Id(1)..0)&"x"', 0),
            ):
                relation = operand + b'=S;'
                with self.subTest(upper=upper, operand=operand, elaborating=True):
                    self.check(program(declarations + b'B:Boolean:=' + relation, b'null;'), initializer_status)
                with self.subTest(upper=upper, operand=operand, elaborating=False):
                    self.check(program(declarations + b'B:Boolean:=False;', b'B:=' + relation))

    def test_native_wide_slice_comparisons_preserve_concatenation_bounds(self) -> None:
        declarations = (
            b'subtype Index is Integer range 1..2147483647;'
            b'function Id(X:in Index)return Index is begin return X;end Id;'
            b'S:String:="x";B:Boolean:=S&(S(Id(1)..1)&"x")=S;'
            b'Initial:Boolean:=B;Null_Result:Boolean:=False;')
        # Evaluate the nonstatic slices outside conditional regions, then observe
        # the initializer, nonnull assignment and Integer'Last null-slice results.
        statements = (
            b'B:=S(Id(1)..1)&"x"=S;'
            b'Null_Result:=S(Id(2147483647)..1)&"x"=S;'
            b'if Initial then ' + output(b'"bad initializer"') + b'else '
            + output(b'"initializer"') + b'end if;'
            b'if B then ' + output(b'"bad assignment"') + b'else '
            + output(b'"assignment"') + b'end if;'
            b'if Null_Result then ' + output(b'"null"') + b'else '
            + output(b'"bad null"') + b'end if;')
        source = program(declarations, statements)
        self.check(source)
        executable, _ = self.compile(source, 'assigned', functions=('Id',),
                                     formals={'Id': (('X', 'in'),)})
        self.run_program(executable, b'initializer\nassignment\nnull\n')

    def test_text_comparisons_count_prefixes_and_keep_call_actuals_independent(self) -> None:
        declarations = (b'subtype One is Integer range 1..1;'
                        b'function F(X:in One)return One is begin return X;end F;'
                        b'S:String:="x";')
        index = b'1'
        for _ in range(62):
            index = b'(' + index + b'+0)'
        full = b'(' + index + b'+0)'
        for subscript, status in ((index, 0), (full, 2), (b'F(' + full + b')', 0)):
            with self.subTest(subscript=subscript):
                self.check(program(declarations, b"if S(" + subscript + b")='x' then null;end if;"), status)
        for padding, status in ((61, 0), (62, 2)):
            expression = b'&'.join([b'""'] * padding + [b'S(1..1)'])
            with self.subTest(padding=padding):
                self.check(program(declarations, b'if ' + expression + b'=S then null;end if;'), status)

    def test_local_return_guard_bound_and_output_prefix_calls(self) -> None:
        declarations = SCALARS + (
            b'function Wrap(X:in Small)return Small is begin return Id(Id(X));end Wrap;'
            b'procedure Fill(X:in Small;R:out Small;B:out Boolean)is begin '
            b'R:=Wrap(X);B:=Flip(False);'
            b'if Flip(False) then for I in Index_Of(1)..Index_Of(2) loop R:=Id(X);end loop;end if;'
            b'end Fill;R:Small:=0;B:Boolean:=False;')
        self.check(program(declarations, b'Fill(Id(2),R,B);'))
        invalid = declarations.replace(b'B:=Flip(False);', b'B:=Flip(R=2);', 1)
        self.check(program(invalid, b'null;'), 2)

    def test_calls_use_declared_results_instead_of_body_or_actual_values(self) -> None:
        self.check(program(SCALARS + b'R:Integer range 0..0:=0;', b'R:=Id(0);'), 2)
        self.check(program(SCALARS + b'R:Small:=0;', b'R:=Id(Id(0));'))
        self.check(program(SCALARS + b'R:Small:=0;', b'R:=Id(Id(1)+Id(2));'), 2)
        wide = b'function Zero(X:in Integer)return Integer is begin return 0;end Zero;'
        self.check(program(wide + b'R:Integer:=0;', b'R:=Zero(0)+1;'), 2)
        self.check(program(wide + b'R:Integer:=0;', b'R:=Zero(0);'))

    def test_boolean_call_exports_no_argument_refinement(self) -> None:
        declarations = (
            b'function Positive(X:in Integer)return Boolean is begin return X>0;end Positive;'
            b'X:Integer range -1..1:=1;R:Integer:=0;')
        self.check(program(declarations, b'if Positive(X) then R:=1/X;end if;'), 2)
        self.check(program(declarations, b'if X>0 then R:=1/X;end if;'))

    def test_short_circuit_refinement_stays_within_one_actual(self) -> None:
        declarations = SCALARS + b'X:Integer range 0..1:=0;B:Boolean:=False;'
        self.check(program(declarations, b'B:=Flip(X/=0 and then 1/X=1);'))
        self.check(program(declarations, b'B:=Flip(X/=0 and 1/X=1);'), 2)
        self.check(program(declarations, b'B:=Flip(X/=0) and then 1/X=1;'), 2)

    def test_sibling_actuals_share_incoming_flow_even_when_named(self) -> None:
        declarations = SCALARS + (
            b'function Pick(Gate:in Boolean;Value:in Small)return Small is '
            b'begin return Value;end Pick;N:Integer:=0;R:Small:=0;')
        for actuals in (
            b'N>=-9 and then N<=9,N',
            b'Gate=>N>=-9 and then N<=9,Value=>N',
            b'Value=>N,Gate=>N>=-9 and then N<=9',
        ):
            with self.subTest(actuals=actuals):
                self.check(program(declarations, b'R:=Id(Pick(' + actuals + b'));'), 2)
        self.check(program(declarations,
                           b'if N>=-9 and then N<=9 then R:=Pick(True,Id(N));end if;'))

    def test_nested_named_actuals_bind_labels_not_caller_objects(self) -> None:
        declarations = SCALARS + (
            b'function Pick(First:in Small;Second:in Small;Gate:in Boolean)return Small is '
            b'R:Small:=0;begin if Gate then R:=First;else R:=Second;end if;return R;end Pick;'
            b'First:Boolean:=False;Second:Boolean:=False;Gate:Integer:=0;R:Small:=0;')
        self.check(program(declarations,
                           b'R:=Pick(Gate=>Flip(False),Second=>Id(2),First=>Id(Id(1)));'))
        for actuals in (b'Id(1),First=>Id(2),Gate=>True',
                        b'First=>Id(1),Id(2),Gate=>True',
                        b'First=>Id(1),Second=>Id(2),Missing=>True'):
            self.check(program(declarations, b'R:=Pick(' + actuals + b');'), 2)

    def test_subscript_and_bound_modes_propagate_into_nested_actuals(self) -> None:
        declarations = SCALARS + b'A:constant array(1..2)of Index:=(1,2);R:Integer:=0;'
        self.check(program(declarations, b'R:=A(Index_Of(1));'))
        self.check(program(declarations, b'R:=A(Index_Of(A(1)));'), 2)
        self.check(program(declarations, b'for I in 1..Index_Of(A(1)) loop null;end loop;'), 2)
        mutable = declarations.replace(b'A:constant array', b'A:array')
        self.check(program(mutable, b'for I in 1..Index_Of(A(1)) loop null;end loop;'))

    def test_boolean_components_in_nested_actuals_keep_subscript_and_bound_modes(self) -> None:
        declarations = (
            b'subtype Index is Integer range 1..2;'
            b'function Choose(B:in Boolean)return Index is R:Index:=1;'
            b'begin if B then R:=2;end if;return R;end Choose;'
            b'IA:array(1..2)of Integer:=(1,2);'
            b'BA:array(1..2)of Boolean:=(False,True);'
            b'Const_BA:constant array(1..2)of Boolean:=(False,True);R:Integer:=0;')
        for statements, status in (
            (b'R:=IA(Choose(False));for I in 1..Choose(False) loop null;end loop;', 0),
            (b'R:=IA(Choose(BA(1)));', 2),
            (b'for I in 1..Choose(Const_BA(1)) loop null;end loop;', 2),
            (b'for I in 1..Choose(BA(1)) loop null;end loop;', 0),
        ):
            with self.subTest(statements=statements):
                self.check(program(declarations, statements), status)

    def test_native_named_array_actuals_in_subscripts_and_bounds_keep_unused_body(self) -> None:
        declarations = (
            b'\nsubtype Index is Integer range 1..2;\n'
            b'type Pair is array(1..2)of Index;\n'
            b'function First(X:in Pair)return Index is(X(1));\n'
            b'function Dormant(X:in Integer)return Integer is(0);\n'
            b'A:Pair:=(2,1);Const_A:constant Pair:=(2,1);R:Integer:=0;\n')
        statements = (b'R:=A(First(A));' + output(b"Integer'Image(R)")
                      + b'for I in 1..First(Const_A) loop '
                      + output(b"Integer'Image(I)") + b'end loop;')
        source = program(declarations, statements)
        self.check(source)
        executable, report = self.compile(
            source, 'assigned', functions=('First', 'Dormant'),
            formals={'First': (('X', 'in'),), 'Dormant': (('X', 'in'),)})
        self.run_program(executable, b' 1\n 1\n 2\n')
        dormant = next(key for key, item in report['entities'].items()
                       if item['name'] == 'Main.Dormant')
        self.assertEqual(report['spark'][dormant], 'all')
        termination = [item for item in report['flow']
                       if item.get('entity') == int(dormant)
                       and item.get('rule') == 'SUBPROGRAM_TERMINATION']
        self.assertEqual([(item['file'], item['line'], item['col']) for item in termination],
                         [('main.adb', 5, 10)])
        unused = [item for item in report['flow'] if item.get('rule') == 'UNUSED_VARIABLE']
        self.assertEqual([(item['entity'], item['file'], item['line'], item['col'],
                           item['message']['text']) for item in unused],
                         [(int(dormant), 'main.adb', 5, 18, 'unused variable "X"')])

    def test_nested_array_actuals_keep_nominal_type_identity(self) -> None:
        declarations = SCALARS + (
            b'type Pair is array(1..2)of Small;type Other is array(1..2)of Small;'
            b'function First(X:in Pair)return Small is begin return X(1);end First;'
            b'A:Pair:=(1,2);B:Other:=(1,2);R:Small:=0;')
        self.check(program(declarations, b'R:=Id(First(A));'))
        self.check(program(declarations, b'R:=Id(First(B));'), 2)

    def test_visible_objects_and_formals_hide_callable_heads(self) -> None:
        self.check(program(SCALARS + b'R:Small:=0;',
                           b'for Id in 1..2 loop R:=Id(1);end loop;'), 2)
        hidden = SCALARS + (
            b'function Wrap(Id:in Small)return Small is begin return Id(1);end Wrap;')
        self.check(program(hidden, b'null;'), 2)

    def test_nested_calls_have_no_separate_depth_limit(self) -> None:
        declarations = SCALARS + b'R:Small:=0;'
        base = program(declarations, b'R:=1;')
        depth = (4096 - len(base)) // 4
        source = program(declarations, b'R:=' + b'Id(' * depth + b'1' + b')' * depth + b';')
        self.assertGreater(depth, 64)
        self.assertLessEqual(len(source), 4096)
        self.check(source)

    def test_typed_dispatch_handles_alternating_grouped_and_character_calls(self) -> None:
        declarations = SCALARS + (
            b'function Int_Of(B:in Boolean)return Small is R:Small:=0;'
            b'begin if B then R:=1;end if;return R;end Int_Of;'
            b'function Bool_Of(X:in Small)return Boolean is begin return X=1;end Bool_Of;'
            b'function Choose_Index(B:in Boolean)return Index is R:Index:=1;'
            b'begin if B then R:=2;end if;return R;end Choose_Index;'
            b'S:String:="ab";B:Boolean:=False;')
        for depth in (8, 16, 32):
            alternating = grouped = character = b'True'
            for _ in range(depth):
                alternating = b'Bool_Of(Int_Of(' + alternating + b'))'
                grouped = b'Int_Of((' + grouped + b'))=1'
                character = b'S(Choose_Index(' + character + b'))=\'a\''
            for expression in (alternating, grouped, character):
                with self.subTest(depth=depth, expression=expression[:32]):
                    source = program(declarations, b'B:=' + expression + b';')
                    self.assertLessEqual(len(source), 4096)
                    self.check(source)

    def test_writable_targets_are_distinct_independently_of_reads(self) -> None:
        declarations = SCALARS + (
            b'procedure Both(A:in out Small;B:in out Small)is begin A:=1;B:=2;end Both;'
            b'X:Small:=0;Y:Small:=0;')
        for actuals in (b'X,X', b'A=>X,B=>X', b'X,B=>X'):
            self.check(program(declarations, b'Both(' + actuals + b');'), 2)
        self.check(program(declarations, b'Both(B=>Y,A=>X);'))

    def test_alias_checks_include_nested_reads_but_exclude_labels(self) -> None:
        declarations = SCALARS + (
            b'procedure Set(Value:in Small;Target:out Small)is begin Target:=Value;end Set;'
            b'X:Small:=0;Y:Small:=0;')
        self.check(program(declarations, b'Set(Target=>X,Value=>Id(Id(X)));'), 2)
        self.check(program(declarations, b'Set(Target=>X,Value=>Id(Id(Y)));'))
        label = SCALARS + (
            b'procedure Set(X:in Small;Target:out Small)is begin Target:=X;end Set;'
            b'X:Small:=0;Y:Small:=0;')
        self.check(program(label, b'Set(Target=>X,X=>Id(Y));'))

    def test_image_and_boolean_reads_participate_in_alias_checks(self) -> None:
        declarations = SCALARS + (
            b'procedure Set(Gate:in Boolean;Target:out Small)is begin Target:=1;end Set;'
            b'X:Small:=0;Y:Small:=0;')
        self.check(program(declarations, b'Set(Integer\'Image(Id(X))=" 1",X);'), 2)
        self.check(program(declarations, b'Set(Integer\'Image(Id(Y))=" 1",X);'))

    def test_package_boolean_reads_survive_dead_arms_and_empty_loops(self) -> None:
        specification = (b'package P is pragma SPARK_Mode(On);'
                         b'procedure Get(Flag:out Boolean);procedure Run;end P;')
        for get_body in (
            b'Flag:=not Ready;',
            b'Flag:=False and then Ready;',
            b'Flag:=False;if Ready then null;end if;',
            b'Flag:=False;for I in 2..1 loop if Ready then null;end if;end loop;',
        ):
            body = (b'package body P is pragma SPARK_Mode(On);'
                    b'Ready:Boolean:=False;Other:Boolean:=False;'
                    b'procedure Get(Flag:out Boolean)is begin ' + get_body + b'end Get;'
                    b'procedure Run is begin Get(Ready);end Run;end P;')
            with self.subTest(get_body=get_body):
                self.check_package(packages.main(statements=b'P.Run;'), 2,
                                   specification=specification, body=body)
                self.check_package(packages.main(statements=b'P.Run;'),
                                   specification=specification,
                                   body=body.replace(b'Get(Ready);', b'Get(Other);'))

    def test_package_zero_formal_nested_calls_preserve_hidden_reads(self) -> None:
        specification = (b'package P is pragma SPARK_Mode(On);subtype Small is Integer range 0..9;'
                         b'function Read return Small;function Echo(X:in Small)return Small;'
                         b'procedure Update(Arg:in Small);procedure Run;end P;')
        body = (b'package body P is pragma SPARK_Mode(On);Stored:Small:=0;'
                b'function Read return Small is begin return Stored;end Read;'
                b'function Echo(X:in Small)return Small is begin return X;end Echo;'
                b'procedure Update(Arg:in Small)is begin Stored:=Arg;end Update;'
                b'procedure Run is begin Update(Echo(Read));end Run;end P;')
        # Silver preserves its conservative May_Write versus actual-read rule.
        self.check_package(packages.main(statements=b'P.Run;'), 2,
                           specification=specification, body=body)
        safe = body.replace(b'Update(Echo(Read));', b'Update(Echo(1));')
        self.check_package(packages.main(b'R:P.Small:=0;', b'R:=P.Echo(P.Read);'),
                           specification=specification, body=safe)
        self.check_package(packages.main(statements=b'P.Update(P.Echo(P.Read));'), 2,
                           specification=specification, body=safe)
        self.check_package(packages.main(b'R:P.Small:=0;', b'R:=P.Read();'), 2,
                           specification=specification, body=safe)

    def test_native_nested_calls_keep_observable_values_and_original_source(self) -> None:
        declarations = SCALARS + b'R:Integer:=0;'
        statements = (b'R:=Id(2)+Id(3)*2;'
                      + output(b"Integer'Image(R)&\"/\"&Integer'Image(Id(Id(-2)))")
                      + b'if Flip(Flip(True)) then ' + output(b'"true"') + b'end if;')
        self.check_full_route(program(declarations, statements), kind='assigned',
                              functions=('Id', 'Index_Of', 'Flip'),
                              runs=(((), b' 8/-2\ntrue\n', 0),))


if __name__ == '__main__':
    unittest.main()
