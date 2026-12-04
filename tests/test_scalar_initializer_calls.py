"""Ordered call initializers keep abstract intervals separate from runtime snapshots."""
import unittest

from tests import test_library_packages as packages
from tests import test_shared_bindings as shared

program = shared.program
output = shared.output
FUNCTIONS = (
    b'subtype Small is Integer range -10..10;'
    b'subtype Two is Integer range 2..2;'
    b'function Id(X:in Small)return Small is begin return X;end Id;'
    b'function Exact(X:in Small)return Two is begin return 2;end Exact;'
    b'function Flip(X:in Boolean)return Boolean is begin return not X;end Flip;')


class ScalarCallInitializerTests(unittest.TestCase):
    setUp = shared.SharedBindingsTests.setUp
    check = shared.SharedBindingsTests.check
    compile = shared.SharedBindingsTests.compile
    run_program = shared.SharedBindingsTests.run_program

    def test_admission_ordered_integer_boolean_copies(self) -> None:
        declarations = FUNCTIONS + (
            b'K:constant Integer:=Id(2);B:Boolean:=Flip(K>0);'
            b'Copy:constant Integer:=K;Other:Boolean:=Flip(B);R:Integer:=Copy;')
        self.check(program(declarations, b'if K>0 then R:=1/K;end if;'))
        for suffix in (
            b'K:constant Integer:=Id(2);R:Integer range 2..2:=K;',
            b'K:constant Integer:=Id(2);R:Integer:=1/K;',
            b'K:Integer:=Id(K);', b'B:Boolean:=Flip(B);',
            b'K:Integer:=Id(Later);Later:Small:=2;',
        ):
            with self.subTest(suffix=suffix):
                self.check(program(FUNCTIONS + suffix, b'null;'), 2)

    def test_admission_per_cell_intervals_keep_unaffected_exact_cells(self) -> None:
        declarations = FUNCTIONS + (
            b'A:constant array(1..2)of Integer:=(Id(2),3);'
            b'B:array(1..2)of Boolean:=(Flip(True),A(2)=3);'
            b'Exact_Copy:Integer range 3..3:=A(2);'
            b'Interval_Copy:Integer range -10..10:=A(1);')
        self.check(program(declarations, b'null;'))
        self.check(program(declarations + b'Wrong:Integer range 2..2:=A(1);', b'null;'), 2)
        self.check(program(FUNCTIONS + b'A:array(1..2)of Integer:=(Id(2),3);'
                           b'C:Integer range 3..3:=A(2);', b'A(2):=4;'))

    def test_admission_named_array_initializer_actual_with_singleton_cells(self) -> None:
        declarations = (b'type One is array(1..1)of Integer;'
                        b'type Other is array(1..1)of Integer;'
                        b'function First(X:in One)return Integer is(X(1));')
        for actual_type, expected in ((b'One', 0), (b'Other', 2)):
            with self.subTest(actual_type=actual_type):
                self.check(program(declarations + b'A:' + actual_type + b':=(1=>1);'
                                   b'R:Integer:=First(A);', b'null;'), expected)

    def test_admission_call_staticness_and_fixed_string_shape(self) -> None:
        self.check(program(FUNCTIONS + b'K:constant Integer:=Exact(1);'
                           b'S:String:=Integer\'Image(K);C:Character:=S(K);', b'null;'))
        self.check(program(FUNCTIONS + b'S:String:=Integer\'Image(Exact(Id(1)));', b'null;'))
        for suffix in (
            b'K:constant Integer:=Exact(1);subtype Index is Integer range 1..K;',
            b'K:constant Integer:=Exact(1);A:array(1..K)of Integer:=(1,2);',
            b'K:constant Integer:=Id(1);S:String:=Integer\'Image(K);',
            b'S:String:="ab";C:Character:=S(Id(1));',
        ):
            with self.subTest(suffix=suffix):
                self.check(program(FUNCTIONS + suffix, b'null;'), 2)

    def test_admission_immutable_interval_guards_preserve_convex_limits(self) -> None:
        declarations = FUNCTIONS + b'K:constant Integer:=Id(2);R:Integer:=0;'
        self.check(program(declarations, b'if K>0 then R:=1/K;end if;'))
        self.check(program(declarations, b'if K<0 then R:=1/K;end if;'))
        self.check(program(declarations, b'if K/=0 then R:=1/K;end if;'), 2)
        self.check(program(declarations, b'K:=2;'), 2)
        self.check(program(declarations, b'if K>0 then null;end if;R:=1/K;'), 2)
        nonnegative = (b'subtype Natural_Small is Integer range 0..10;'
                       b'function Copy(X:in Natural_Small)return Natural_Small is '
                       b'begin return X;end Copy;K:constant Integer:=Copy(2);R:Integer:=0;')
        self.check(program(nonnegative, b'if K/=0 then R:=1/K;end if;'))

    def test_admission_closed_local_initializers_keep_existing_visibility(self) -> None:
        self.check(program(FUNCTIONS + b'function Local(X:in Small)return Small is '
                           b'K:constant Integer:=Id(2);begin return K;end Local;', b'null;'))
        for initializer in (b'Id(X)', b'Id(Id(X))', b'Id(Outer)'):
            definitions = FUNCTIONS + b'Outer:Small:=2;function Local(X:in Small)return Small is '
            definitions += b'K:constant Integer:=' + initializer + b';begin return K;end Local;'
            self.check(program(definitions, b'null;'), 2)
        # A later unavailable formal still hides an earlier function in this initializer frame.
        self.check(program(FUNCTIONS + b'function Local(Id:in Small)return Small is '
                           b'K:constant Integer:=Id(2);begin return K;end Local;', b'null;'), 2)

    def test_admission_closed_local_immutable_intervals_refine_in_guards(self) -> None:
        prefix = (FUNCTIONS + b'function Local(X:in Small)return Integer is '
                  b'K:constant Integer:=Id(2);R:Integer:=0;begin ')
        suffix = b'return R;end Local;'
        for body in (b'if K>0 then R:=1/K;end if;', b'if K<0 then R:=1/K;end if;'):
            self.check(program(prefix + body + suffix, b'null;'))
        for body in (
            b'R:=1/K;',
            b'if K/=0 then R:=1/K;end if;',
            b'if K>0 then null;end if;R:=1/K;',
            b'K:=2;',
        ):
            with self.subTest(body=body):
                self.check(program(prefix + body + suffix, b'null;'), 2)

    def test_native_call_values_and_array_copies_are_snapshots(self) -> None:
        declarations = FUNCTIONS + (
            b'X:Small:=2;K:constant Integer:=Id(X);Copy:Integer:=K;'
            b'A:array(1..2)of Integer:=(Id(X),3);Old:Integer:=A(1);'
            b'F:Boolean:=Flip(False);G:Boolean:=Flip(F);')
        body = (b'X:=7;A(1):=9;'
                + output(b"Integer'Image(K)&Integer'Image(Copy)&Integer'Image(Old)&Integer'Image(A(1))")
                + b'if F and not G then ' + output(b'"snapshot"') + b'end if;')
        executable, _ = self.compile(program(declarations, body), 'assigned',
                                     functions=('Id', 'Exact', 'Flip'))
        self.run_program(executable, b' 2 2 2 9\nsnapshot\n')

    def test_native_guarded_snapshot_and_mixed_text_calls(self) -> None:
        declarations = (
            b'subtype Candidate is Integer range 1..5;'
            b'subtype Index is Integer range 1..3;'
            b'function Id(X:in Candidate)return Candidate is begin return X;end Id;'
            b'function Position(X:in Index)return Index is begin return X;end Position;'
            b'K:constant Integer:=Id(2);S:String:="abc";')
        # The call gives K the interval 1..5, even with literal actual 2.
        guarded = b"if K<=3 and then S(K)='b' then " + output(b'"guarded"') + b'end if;'
        mixed = (b"if Integer'Image(Position(3))=\" 3\" and then S(Position(1))='a' then "
                 + output(b'"mixed"') + b'end if;')
        self.check(program(declarations, guarded.replace(b'and then', b'and')), 2)
        self.check(program(declarations, b"if S(K)='b' then null;end if;"), 2)
        executable, _ = self.compile(program(declarations, guarded + mixed), 'static',
                                     functions=('Id', 'Position'))
        self.run_program(executable, b'guarded\nmixed\n')


class PackageInitializerCallTests(unittest.TestCase):
    setUp = packages.LibraryPackageTests.setUp
    write = packages.LibraryPackageTests.write
    check = packages.LibraryPackageTests.check
    compile = packages.LibraryPackageTests.compile

    def test_admission_package_initializer_intervals_refine_in_guards(self) -> None:
        specification = (
            b'package P is pragma SPARK_Mode(On);subtype Small is Integer range 0..9;'
            b'function Read return Small;function Identity(Stored:in Small)return Small;'
            b'function Checked(X:in Small)return Integer;end P;')
        declarations = (
            b'package body P is pragma SPARK_Mode(On);Stored:Small:=3;'
            b'function Read return Small is begin return Stored;end Read;'
            b'function Identity(Stored:in Small)return Small is begin return Stored;end Identity;')
        for initializer in (b'Identity(Stored=>X)', b'Identity(Stored=>Stored)', b'Read'):
            prefix = (b'function Checked(X:in Small)return Integer is '
                      b'K:constant Integer:=' + initializer + b';R:Integer:=0;begin ')
            suffix = b'return R;end Checked;'
            for statements in (b'if K>0 then R:=1/K;end if;',
                               b'if K/=0 then R:=1/K;end if;'):
                changed = declarations + prefix + statements + suffix + b'end P;'
                self.check(packages.main(), specification=specification, body=changed)
            for statements in (b'R:=1/K;', b'if K>0 then null;end if;R:=1/K;', b'K:=1;'):
                changed = declarations + prefix + statements + suffix + b'end P;'
                with self.subTest(initializer=initializer, statements=statements):
                    self.check(packages.main(), 2, specification=specification, body=changed)

    def test_native_package_call_initializers_capture_fresh_invocation_values(self) -> None:
        specification = (
            b'package P is pragma SPARK_Mode(On);subtype Small is Integer range 0..9;'
            b'subtype Total is Integer range 0..18;function Read return Small;'
            b'function Id(X:in Small)return Small;function Capture(X:in Small)return Total;'
            b'procedure Set_Value(Value:in Small);end P;')
        body = (
            b'package body P is pragma SPARK_Mode(On);Stored:Small:=3;'
            b'function Read return Small is begin return Stored;end Read;'
            b'function Id(X:in Small)return Small is begin return X;end Id;'
            b'function Capture(X:in Small)return Total is Saved:Small:=Id(Read);'
            b'Formal_Copy:constant Small:=Id(X);Captured_Copy:constant Small:=Id(Stored);'
            b'begin if X>0 then Saved:=Formal_Copy;end if;'
            b'return Saved+Captured_Copy;end Capture;'
            b'procedure Set_Value(Value:in Small)is begin Stored:=Value;end Set_Value;end P;')
        source = packages.main(
            b'Initial:constant P.Small:=P.Read;Captured:constant P.Total:=P.Capture(2);',
            b'P.Set_Value(7);Silver_IO.Put_Line('
            b"Integer'Image(Initial)&Integer'Image(Captured)&"
            b"Integer'Image(P.Capture(0))&Integer'Image(P.Capture(2)));")
        package = {
            'name': 'P', 'functions': ('Read', 'Id', 'Capture'),
            'procedures': {'Set_Value': ()},
            'formals': {'Read': (), 'Id': (('X', 'in'),), 'Capture': (('X', 'in'),),
                        'Set_Value': (('Value', 'in'),)},
            'states': ('Stored',), 'writes': {'Set_Value': ('Stored',)}, 'assigned': True,
        }
        self.check(source, specification=specification, body=body)
        self.compile(source, specification=specification, body=body,
                     expected=b' 3 5 14 9\n', package=package)


if __name__ == '__main__':
    unittest.main()
