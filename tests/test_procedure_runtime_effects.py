"""Procedure extraction preserves original calls, output and returning rejection."""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

from scripts.check_evidence import EvidenceError, audit_reports
from tests import test_library_packages as packages
from tests import test_partial_output as partial
from tests import test_shared_bindings as shared
from tests.test_procedure_runtime_reports import RUNTIME_UNITS, reassigned_advisory
from tests.test_silver import HOST, ROOT, invoke


VALID = b'Silver_Arguments.Input_Is_Valid'
REJECT = b'Silver_Arguments.Reject;'
INVALID_RUNS = ((b'one', b'two'), (b'x' * 4097,), (b'\x80',), (b'line\nbreak',))


def main(declarations: bytes, statements: bytes, *, arguments: bool = False,
         acquire: bool = True, package: bool = False, use: bool = False) -> bytes:
    """Write the shell explicitly; these tests must exercise unguarded calls too."""
    context = b'with P;' if package else b''
    context += b'with Silver_IO;'
    initializer = b''
    if arguments:
        context += b'with Silver_Arguments;'
        if acquire:
            initializer = (b'Input:constant String:='
                           b'Silver_Arguments.First_Or_Default("old");')
    if use:
        context += b'use Silver_IO;'
        if arguments:
            context += b'use Silver_Arguments;'
    return (context + b'procedure Main is pragma SPARK_Mode(On);'
            + initializer + declarations + b'begin ' + statements + b'end Main;')


class ProcedureRuntimeEffectsTests(unittest.TestCase):
    check = shared.SharedBindingsTests.check
    write = packages.LibraryPackageTests.write
    check_package = packages.LibraryPackageTests.check
    run_program = shared.SharedBindingsTests.run_program
    failure_shim = partial.PartialOutputTests.failure_shim

    def setUp(self) -> None:
        temporary = tempfile.TemporaryDirectory(prefix='silver procedure effects-')
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name).resolve()
        self.source = self.directory / 'effects.adb'
        self.specification = self.directory / 'p.ads'
        self.body = self.directory / 'p.adb'
        retained = os.environ.get('SILVER_PROCEDURE_EFFECTS_EVIDENCE')
        self.retained_evidence = Path(retained).resolve() if retained else None
        if self.retained_evidence is not None and not self.retained_evidence.is_dir():
            raise RuntimeError('SILVER_PROCEDURE_EFFECTS_EVIDENCE must name an existing directory')

    def retain_or_remove_workspace(self, workspace: Path) -> None:
        if self.retained_evidence is not None:
            destination = self.retained_evidence / workspace.name
            # Copy after execution. A retention failure leaves the original intact.
            shutil.copytree(workspace, destination)
            (destination / 'test-identity.txt').write_text(self.id() + '\n')
            print(f'Procedure effects retained workspace: {destination}', flush=True)
        shutil.rmtree(workspace)

    def compile_original(self, source: bytes, *, kind: str = 'static',
                         functions: tuple[str, ...] = (),
                         procedures: dict[str, tuple[str, ...]] | None = None,
                         formals: dict[str, tuple[tuple[str, str], ...]] | None = None,
                         package: tuple[bytes, bytes, dict] | None = None,
                         runtime: dict | None = None) -> Path:
        """Audit all original units, including unused routines, before execution."""
        originals = {'main.adb': source}
        self.source.write_bytes(source)
        options = {}
        if runtime is not None:
            options['application_runtime'] = runtime
        if package is not None:
            specification, body, inventory = package
            self.specification.write_bytes(specification)
            self.body.write_bytes(body)
            originals.update({'p.ads': specification, 'p.adb': body})
            options.update(application_package=inventory, indexed_packages=True)
        compiled = invoke('compile', self.source)
        self.assertEqual(compiled.returncode, 0, compiled.stdout)
        matched = re.search(r'^Executable: (.+)$', compiled.stdout, re.MULTILINE)
        self.assertIsNotNone(matched, compiled.stdout)
        executable = Path(matched.group(1))
        if not executable.is_absolute():
            executable = ROOT / executable
        workspace = executable.parent.parent
        self.assertEqual(workspace.parent, HOST.artifacts)
        print(f'Procedure effects compile workspace: {workspace}', flush=True)
        self.addCleanup(self.retain_or_remove_workspace, workspace)
        for name, data in originals.items():
            self.assertEqual((workspace / name).read_bytes(), data)
        reports = list(workspace.rglob('gnatprove.sarif'))
        self.assertEqual(len(reports), 1)
        units = {'main', 'silver_io', 'silver_output_libc', 'silver_arguments', 'silver_runtime'}
        if package is not None:
            units.add('p')
        audit_reports(reports[0].parent, units, {'silver_output_libc', 'silver_runtime'},
                      application_kind=kind, application_functions=functions,
                      application_procedures=procedures or {},
                      application_formals=formals or {}, indexed_main=True, **options)
        self.assertEqual(self.source.read_bytes(), source)
        return executable

    def assert_invalid_arguments(self, executable: Path) -> None:
        for arguments in INVALID_RUNS:
            with self.subTest(invalid_arguments=tuple(len(value) for value in arguments)):
                self.run_program(executable, b'', arguments, 1)

    def test_zero_and_input_only_signatures_keep_ada_call_syntax(self) -> None:
        declarations = (
            b'subtype Small is Integer range 0..9;'
            b'type Vector is array(1..2)of Small;'
            b'procedure Empty is begin null;end Empty;'
            b'procedure Show(N:in Small;B:in Boolean)is begin '
            b'if B then Silver_IO.Put_Line(Item=>("["&Integer\'Image(N)&"]"));end if;end Show;'
            b'procedure Array_Show(A:in Vector)is begin '
            b'for I in A\'Range loop Show(B=>True,N=>A(I));end loop;end Array_Show;'
            b'Values:constant Vector:=(2,3);')
        self.check(main(declarations, b'eMPTY;Show(1,True);Array_Show(Values);'))
        for call in (b'Empty();', b'Empty(1);', b'Show;', b'Show();',
                     b'Show(1);', b'Show(1,True,False);', b'Show(B=>True,1);'):
            with self.subTest(call=call):
                self.check(main(declarations, call), 2)
        for declaration in (b'procedure P()is begin null;end P;',
                            b'procedure P is begin end P;',
                            b'procedure P(N:Integer)is begin null;end P;',
                            b'procedure P(N:in Integer:=0)is begin null;end P;'):
            with self.subTest(declaration=declaration):
                self.check(main(declaration, b'null;'), 2)

    def test_output_expressions_keep_complete_domains_and_closed_frames(self) -> None:
        safe = (b'subtype Small is Integer range 0..9;'
                b'procedure Show(N:in Small)is begin '
                b'Silver_IO.Put_Line("["&Integer\'Image(N+1)&"]");end Show;')
        self.check(main(safe, b'null;'))
        # A fitting actual cannot rescue an unused/unsafe full-domain body.
        unsafe = safe.replace(b'N:in Small', b'N:in Integer')
        for statement in (b'null;', b'Show(0);'):
            self.check(main(unsafe, statement), 2)
        guarded = (b'procedure Show(N:in Integer)is begin '
                   b'if N>0 then Silver_IO.Put_Line(Integer\'Image(1/N));end if;end Show;')
        self.check(main(guarded, b'null;'))
        self.check(main(guarded.replace(b'if N>0 then ', b'').replace(b'end if;', b''),
                        b'null;'), 2)
        for declaration in (
            b'Outer:String:="x";procedure P is begin Silver_IO.Put(Outer);end P;',
            b'procedure P is S:String:="x";begin Silver_IO.Put(S);end P;',
            b'procedure P is C:Character:=\'x\';begin null;end P;',
            b'procedure P is A:array(1..1)of Integer:=(1=>0);begin null;end P;',
            b'procedure P is begin return;end P;',
        ):
            with self.subTest(declaration=declaration):
                self.check(main(declaration, b'null;'), 2)

    def test_runtime_operations_remain_outside_pure_and_closed_regions(self) -> None:
        for declarations in (
            b'function F(B:in Boolean)return Boolean is begin return Silver_Arguments.Input_Is_Valid;end F;',
            b'procedure P is B:Boolean:=Silver_Arguments.Input_Is_Valid;begin null;end P;',
            b'procedure P(B:out Boolean)is begin B:=Silver_Arguments.Input_Is_Valid;end P;',
            b'procedure P is S:String:=Silver_Arguments.First_Or_Default("x");begin null;end P;',
        ):
            with self.subTest(declarations=declarations):
                self.check(main(declarations, REJECT, arguments=True), 2)
        after_prefix = (b'procedure P(B:out Boolean)is begin B:=False;'
                        b'B:=Silver_Arguments.Input_Is_Valid;Silver_Arguments.Reject;end P;'
                        b'B:Boolean:=False;')
        self.check(main(after_prefix, b'P(B);', arguments=True))

    def test_call_site_validity_can_guard_an_unconditional_printer(self) -> None:
        printer = b'procedure Show is begin Silver_IO.Put_Line("shown");end Show;'
        self.check(main(printer, b'Show;'))
        guarded = b'if ' + VALID + b' then Show;else ' + REJECT + b'end if;'
        self.check(main(printer, guarded, arguments=True))
        self.check(main(printer, b'Show;' + REJECT, arguments=True), 2)
        self.check(main(printer, REJECT + b'Show;', arguments=True), 2)

    def test_procedure_checks_its_own_validity_and_rejection(self) -> None:
        safe = (b'procedure Show is begin if ' + VALID
                + b' then Silver_IO.Put_Line("valid");else ' + REJECT + b'end if;end Show;')
        self.check(main(safe, b'Show;', arguments=True))
        self.check(main(safe.replace(b'else ' + REJECT, b'else null;'), b'Show;',
                        arguments=True), 2)
        self.check(main(safe + b'procedure Wrapper is begin Show;end Wrapper;',
                        b'Wrapper;', arguments=True))
        # Declaring this body alone does not create a Main call dependency.
        self.check(main(safe, b'null;', arguments=True, acquire=False))

    def test_reject_returns_and_never_grants_validity(self) -> None:
        for body in (REJECT + b'Silver_IO.Put_Line("bad");',
                     b'if not ' + VALID + b' then ' + REJECT + b'end if;'
                     b'Silver_IO.Put_Line("bad");',
                     REJECT + b'Silver_IO.Put("");'):
            with self.subTest(body=body):
                declaration = b'procedure P is begin ' + body + b'end P;'
                self.check(main(declaration, b'P;', arguments=True), 2)
        continuation = (b'procedure P is begin ' + REJECT + b'if ' + VALID
                        + b' then Silver_IO.Put_Line("continued");end if;end P;')
        self.check(main(continuation, b'P;', arguments=True))
        self.check(main(continuation.replace(REJECT, REJECT + b'Return;'), b'P;',
                        arguments=True), 2)

    def test_boolean_actuals_and_copyback_carry_no_validity_relation(self) -> None:
        formal = (b'procedure P(Flag:in Boolean)is begin if Flag then '
                  b'Silver_IO.Put_Line("bad");else ' + REJECT + b'end if;end P;')
        self.check(main(formal, b'P(' + VALID + b');', arguments=True), 2)
        self.check(main(formal, b'if ' + VALID + b' then P(True);else ' + REJECT
                        + b'end if;', arguments=True))
        result = (b'procedure P(Flag:out Boolean)is begin Flag:=False;'
                  b'Flag:=' + VALID + b';if not ' + VALID + b' then ' + REJECT
                  + b'end if;end P;Flag:Boolean:=False;')
        self.check(main(result, b'P(Flag);if Flag then Silver_IO.Put_Line("bad");end if;',
                        arguments=True), 2)
        self.check(main(result, b'P(Flag);if ' + VALID
                        + b' then Silver_IO.Put_Line("safe");end if;', arguments=True))

    def test_empty_and_possible_loops_compose_output_and_rejection(self) -> None:
        definitely_rejects = (b'procedure P is begin for I in 1..1 loop '
                              + REJECT + b'end loop;end P;')
        self.check(main(definitely_rejects, b'P;', arguments=True))
        self.check(main(definitely_rejects.replace(b'1..1', b'2..1'), b'P;', arguments=True), 2)
        possible = (b'subtype Bound is Integer range 0..1;'
                    b'procedure P(N:in Bound)is begin for I in 1..N loop '
                    + REJECT + b'end loop;end P;')
        self.check(main(possible, b'P(0);', arguments=True), 2)
        self.check(main(possible, b'P(0);' + REJECT, arguments=True))
        prints = possible.replace(REJECT, b'Silver_IO.Put("");')
        self.check(main(prints, b'P(1);' + REJECT, arguments=True), 2)
        empty_print = b'procedure P is begin for I in 2..1 loop Silver_IO.Put("");end loop;end P;'
        self.check(main(empty_print, b'P;' + REJECT, arguments=True))
        conditional = (b'procedure P(Flag:in Boolean)is begin if Flag then '
                       + REJECT + b'else null;end if;end P;')
        self.check(main(conditional, b'P(False);', arguments=True), 2)
        both = conditional.replace(b'else null;', b'else ' + REJECT)
        self.check(main(both, b'P(False);', arguments=True))

    def test_main_rooted_syntactic_dependencies_require_written_acquisition(self) -> None:
        dependent = (b'procedure Query is begin if ' + VALID + b' then null;else '
                     + REJECT + b'end if;end Query;')
        for nested in (b'Query;', b'if False then Query;end if;',
                       b'for I in 2..1 loop Query;end loop;'):
            wrapper = dependent + b'procedure Wrapper is begin ' + nested + b'end Wrapper;'
            with self.subTest(nested=nested):
                self.check(main(wrapper, b'null;', arguments=True, acquire=False))
                self.check(main(wrapper, b'Wrapper;', arguments=True, acquire=False), 2)
                self.check(main(wrapper, b'Wrapper;' + REJECT, arguments=True))
        self.check(main(b'procedure Plain is begin null;end Plain;', b'Plain;',
                        arguments=True, acquire=False))
        self.check(main(b'', b'null;', arguments=True, acquire=False))

    def test_hiding_in_local_procedures_does_not_resolve_runtime_names(self) -> None:
        visible = (b'procedure P is begin if Input_Is_Valid then Put_Line("ok");'
                   b'else Reject;end if;end P;')
        self.check(main(visible, b'P;', arguments=True, use=True))
        for declaration in (
            visible.replace(b'P is', b'P(Input_Is_Valid:in Boolean)is'),
            visible.replace(b'P is begin', b'P is Input_Is_Valid:Boolean:=False;begin'),
            b'procedure Input_Is_Valid is begin if Input_Is_Valid then null;end if;end Input_Is_Valid;',
            b'procedure Reject is begin Reject;end Reject;',
            b'procedure Put_Line is begin Put_Line("bad");end Put_Line;',
            b'procedure P is begin for Put_Line in 1..1 loop Put_Line("bad");end loop;end P;',
            b'Input_Is_Valid:Boolean:=False;' + visible,
        ):
            with self.subTest(declaration=declaration):
                call = b'P(True);' if b'P(Input_Is_Valid' in declaration else b'P;'
                if b'procedure P ' not in declaration and b'procedure P(' not in declaration:
                    call = b'null;'
                self.check(main(declaration, call, arguments=True, use=True), 2)
        qualified = visible.replace(b'Input_Is_Valid', VALID).replace(
            b'Put_Line(', b'Silver_IO.Put_Line(').replace(b'else Reject;', b'else ' + REJECT)
        self.check(main(b'Input_Is_Valid:Boolean:=False;' + qualified, b'P;',
                        arguments=True, use=True))

    def test_nested_validity_query_remains_a_source_dependency(self) -> None:
        functions = (b'subtype Small is Integer range 0..1;'
                     b'function Choose(Flag:in Boolean)return Small is Result:Small:=0;begin '
                     b'if Flag then Result:=1;end if;return Result;end Choose;')
        for statement in (b'N:=Choose(' + VALID + b');',
                          b'for I in 1..Choose(' + VALID + b') loop null;end loop;',
                          b'Silver_IO.Put(Integer\'Image(Choose(' + VALID + b')));'):
            declaration = functions + b'procedure Probe is N:Small:=0;begin ' + statement + b'end Probe;'
            with self.subTest(statement=statement):
                self.check(main(declaration, b'null;', arguments=True, acquire=False))
                self.check(main(declaration, b'Probe;', arguments=True, acquire=False), 2)
                self.check(main(declaration, b'if ' + VALID + b' then Probe;else '
                                + REJECT + b'end if;', arguments=True))

    def test_new_signatures_preserve_earlier_only_topology(self) -> None:
        earlier = b'procedure Earlier is begin null;end Earlier;'
        later = b'procedure Later is begin Earlier;end Later;'
        self.check(main(earlier + later, b'Later;'))
        for declarations in (later + earlier,
                             b'procedure P is begin P;end P;',
                             b'procedure P is begin if False then P;end if;end P;'):
            self.check(main(declarations, b'null;'), 2)
        specification = b'package P is pragma SPARK_Mode(On);procedure Noop;end P;'
        body = b'package body P is pragma SPARK_Mode(On);procedure Noop is begin null;end Noop;end P;'
        local = b'procedure Local is begin P.Noop;end Local;'
        self.check_package(main(local, b'Local;', package=True), 2,
                           specification=specification, body=body)

    def test_dense_short_procedures_reach_the_existing_source_boundary(self) -> None:
        names = [bytes([letter]) for letter in range(ord('A'), ord('Z') + 1)]
        names += [bytes([letter]) + str(digit).encode()
                  for letter in range(ord('A'), ord('Z') + 1) for digit in range(10)]
        declarations = b''
        count = 0
        last = b'A'
        for name in names:
            called = b'null' if count == 0 else b'A'
            declaration = b'procedure ' + name + b' is begin ' + called + b';end ' + name + b';'
            if len(main(declarations + declaration, name + b';')) > 4096:
                break
            declarations += declaration
            last = name
            count += 1
        # Exceed the former 4096/32 = 128-slot table before reaching source size.
        self.assertGreater(count, 128)
        source = main(declarations, last + b';')
        source += b' ' * (4096 - len(source))
        self.check(source)
        self.check(source + b' ', 2)

    def test_package_output_uses_its_own_original_context_and_visible_state(self) -> None:
        specification = (b'package P is pragma SPARK_Mode(On);'
                         b'subtype Small is Integer range 0..9;'
                         b'procedure Show;procedure Again;end P;')
        body = (b'with Silver_IO;use Silver_IO;package body P is pragma SPARK_Mode(On);'
                b'Stored:Small:=2;procedure Show is begin '
                b'Put_Line(Item=>Integer\'Image(Stored));end Show;'
                b'procedure Again is begin Show;Show;end Again;end P;')
        source = main(b'', b'P.Again;', package=True)
        self.check_package(source, specification=specification, body=body)
        self.check_package(source.replace(b'with Silver_IO;', b''),
                           specification=specification, body=body)
        for hidden_context in (body.replace(b'with Silver_IO;use Silver_IO;', b''),
                               body.replace(b'use Silver_IO;', b'')):
            self.check_package(source, 2, specification=specification, body=hidden_context)
        # Body context clauses do not make names visible in Main.
        self.check_package(source.replace(b'with Silver_IO;', b'').replace(b'P.Again;', b'Put_Line("x");'),
                           2, specification=specification, body=body)

    def test_package_later_signatures_and_hidden_prefixes_block_runtime_fallback(self) -> None:
        specification = (b'package P is pragma SPARK_Mode(On);procedure First;'
                         b'procedure Put_Line(N:in Integer);end P;')
        body = (b'with Silver_IO;use Silver_IO;package body P is pragma SPARK_Mode(On);'
                b'procedure First is begin Silver_IO.Put_Line("ok");end First;'
                b'procedure Put_Line(N:in Integer)is begin null;end Put_Line;end P;')
        self.check_package(main(b'', b'P.First;', package=True),
                           specification=specification, body=body)
        self.check_package(main(b'', b'P.First;', package=True), 2,
                           specification=specification,
                           body=body.replace(b'Silver_IO.Put_Line("ok")', b'Put_Line("ok")'))
        for hiding in (b'procedure First(Silver_IO:in Integer)is begin Silver_IO.Put_Line("bad");end First;',
                       b'procedure First is Silver_IO:Integer:=0;begin Silver_IO.Put_Line("bad");end First;',
                       b'procedure First is begin for Silver_IO in 1..1 loop Silver_IO.Put_Line("bad");end loop;end First;'):
            spec = b'package P is pragma SPARK_Mode(On);procedure First;end P;'
            if b'First(Silver_IO' in hiding:
                spec = spec.replace(b'procedure First;', b'procedure First(Silver_IO:in Integer);')
            self.check_package(main(b'', b'null;', package=True), 2, specification=spec,
                               body=b'with Silver_IO;package body P is pragma SPARK_Mode(On);'
                               + hiding + b'end P;')

    def test_shadowed_argument_package_cannot_resolve_a_qualified_query(self) -> None:
        for shadow, prefix in (
                (b'Silver_Arguments:in Integer', b''),
                (b'', b'Silver_Arguments:Integer:=0;')):
            parameters = b'(' + shadow + b')' if shadow else b''
            specification = (b'package P is pragma SPARK_Mode(On);procedure Probe'
                             + parameters + b';end P;')
            body = (b'with Silver_Arguments;package body P is pragma SPARK_Mode(On);'
                    b'procedure Probe' + parameters + b' is ' + prefix
                    + b'begin if Silver_Arguments.Input_Is_Valid then null;end if;end Probe;end P;')
            self.check_package(main(b'', b'null;', package=True), 2,
                               specification=specification, body=body)

    def test_package_query_dependency_is_transitive_and_main_rooted(self) -> None:
        specification = (b'package P is pragma SPARK_Mode(On);'
                         b'procedure Query;procedure Wrapper;end P;')
        body = (b'with Silver_Arguments;package body P is pragma SPARK_Mode(On);'
                b'procedure Query is begin if ' + VALID + b' then null;else ' + REJECT
                + b'end if;end Query;procedure Wrapper is begin '
                b'for I in 2..1 loop Query;end loop;end Wrapper;end P;')
        self.check_package(main(b'', b'null;', package=True), specification=specification, body=body)
        self.check_package(main(b'', b'P.Wrapper;', package=True), 2,
                           specification=specification, body=body)
        self.check_package(main(b'', b'P.Wrapper;' + REJECT, package=True, arguments=True),
                           specification=specification, body=body)
        self.check_package(main(b'', b'null;', package=True), 2, specification=specification,
                           body=body.replace(b'with Silver_Arguments;', b''))

    def test_native_writable_copy_back_names_match_real_scalar_destinations(self) -> None:
        declarations = (b'Written_Count:Integer:=0;Succeeded:Boolean:=False;'
                        b'function Identity(N:in Integer)return Integer is begin return N;end Identity;'
                        b'procedure Earlier is begin null;end Earlier;'
                        b'procedure Fill(Count:out Integer;Ready:out Boolean)is '
                        b'begin Count:=7;Ready:=True;end Fill;')
        statements = (b'Fill(Written_Count,Succeeded);Fill(Written_Count,Succeeded);'
                      b'if Succeeded then Silver_IO.Put_Line(Integer\'Image(Written_Count));end if;')
        procedures = {'Earlier': (), 'Fill': ('Count', 'Ready')}
        formals = {'Identity': (('N', 'in'),), 'Earlier': (),
                   'Fill': (('Count', 'out'), ('Ready', 'out'))}
        runtime = {'owner': ('Put_Line',), 'procedures': {'Earlier': (), 'Fill': ()},
                   'may_output': (), 'io_loaded': True}
        executable = self.compile_original(main(declarations, statements), kind='assigned',
            functions=('Identity',), procedures=procedures, formals=formals, runtime=runtime)
        self.run_program(executable, b' 7\n')
        report, = (executable.parent.parent / 'obj' / 'gnatprove').glob('main*.spark')
        data = json.loads(report.read_bytes())
        owners = {int(key): item['name'] for key, item in data['entities'].items()}
        messages = {item['message']['text'] for item in data['flow']
                    if item['rule'] == 'INEFFECTIVE' and item['how_proved'] == 'flow'
                    and owners[item['entity']] == 'Main'}
        for name in ('Written_Count', 'Succeeded'):
            with self.subTest(destination=name):
                self.assertIn(f'"{name}" is set by "Fill" but not used after the call', messages)

        message = '"Written_Count" is set by "Fill" but not used after the call'
        for owner in ('Main.Identity', 'Main.Earlier', 'Main.Fill'):
            with self.subTest(owner=owner), reassigned_advisory(report.parent, 'main', message, owner) as (path, _):
                with self.assertRaisesRegex(EvidenceError, 'unexpected flow diagnostic'):
                    audit_reports(path, RUNTIME_UNITS | {'main'}, {'silver_output_libc', 'silver_runtime'},
                        application_kind='assigned', application_functions=('Identity',),
                        application_procedures=procedures, application_formals=formals,
                        application_runtime=runtime, indexed_main=True)

    def test_native_zero_output_calls_and_repeated_output_keep_event_order(self) -> None:
        declarations = (b'procedure Empty is begin null;end Empty;'
                        b'procedure Show(N:in Integer)is begin '
                        b'Silver_IO.Put("["&Integer\'Image(N)&"]");end Show;'
                        b'procedure Twice(N:in Integer)is begin Empty;Show(N);Show(N);end Twice;'
                        b'procedure Unused(N:in Integer)is begin if N>0 then '
                        b'Silver_IO.Put_Line(Integer\'Image(1/N));end if;end Unused;')
        executable = self.compile_original(main(declarations,
                                               b'Empty;Twice(2);Empty;Silver_IO.Put_Line("tail");'),
                                           procedures={'Empty': (), 'Show': (), 'Twice': (), 'Unused': ()},
                                           formals={'Empty': (), 'Show': (('N', 'in'),),
                                                    'Twice': (('N', 'in'),), 'Unused': (('N', 'in'),)},
                                           runtime={'owner': ('Put_Line',),
                                                    'procedures': {'Empty': (), 'Show': ('Put',),
                                                                   'Twice': (), 'Unused': ('Put_Line',)},
                                                    'may_output': ('Show', 'Twice', 'Unused'),
                                                    'io_loaded': True})
        self.run_program(executable, b'[ 2][ 2]tail\n')
        # A static program keeps the existing raw-argument behavior.
        self.run_program(executable, b'[ 2][ 2]tail\n', (b'one', b'two'))

    def test_native_nested_world_dependent_calls_and_returning_reject(self) -> None:
        declarations = (
            b'subtype Small is Integer range 0..9;'
            b'procedure Choose(Value:out Small;Flag:out Boolean)is begin '
            b'Value:=0;Flag:=False;if ' + VALID
            + b' then Value:=1;Flag:=True;else ' + REJECT + b'Value:=2;end if;end Choose;'
            b'procedure Wrapper(Value:out Small;Flag:out Boolean)is begin '
            b'Value:=0;Flag:=False;Choose(Value,Flag);'
            b'if Value<9 then Value:=Value+1;end if;end Wrapper;'
            b'procedure Finish(Value:in out Small)is begin ' + REJECT
            + b'Value:=7;end Finish;Value:Small:=0;Flag:Boolean:=False;')
        source = main(declarations, b'Wrapper(Value,Flag);if ' + VALID
                      + b' then if Flag then Silver_IO.Put_Line(Integer\'Image(Value));end if;'
                      b'Finish(Value);Silver_IO.Put_Line(Integer\'Image(Value));end if;', arguments=True)
        executable = self.compile_original(
            source, kind='selected',
            procedures={'Choose': ('Value', 'Flag'), 'Wrapper': ('Value', 'Flag'), 'Finish': ()},
            formals={'Choose': (('Value', 'out'), ('Flag', 'out')),
                     'Wrapper': (('Value', 'out'), ('Flag', 'out')),
                     'Finish': (('Value', 'in out'),)},
            runtime={'owner': ('First_Or_Default', 'Input_Is_Valid', 'Put_Line'),
                     'procedures': {'Choose': ('Input_Is_Valid', 'Reject'),
                                    'Wrapper': (), 'Finish': ('Reject',)},
                     'may_output': (), 'io_loaded': True})
        for arguments in ((), (b'',), (b'abc',), (b'x' * 4096,)):
            self.run_program(executable, b' 2\n 7\n', arguments, 1)
        self.assert_invalid_arguments(executable)

    def test_native_empty_output_counts_and_failure_status_stays_failed(self) -> None:
        declaration = b'procedure Empty_Put is begin Silver_IO.Put("");end Empty_Put;'
        executable = self.compile_original(main(declaration, b'Empty_Put;Silver_IO.Put_Line("later");'),
                                           procedures={'Empty_Put': ()}, formals={'Empty_Put': ()},
                                           runtime={'owner': ('Put_Line',),
                                                    'procedures': {'Empty_Put': ('Put',)},
                                                    'may_output': ('Empty_Put',), 'io_loaded': True})
        self.run_program(executable, b'later\n')
        if not HOST.key.startswith('linux-'):
            return
        with self.failure_shim().open('rb') as preload:
            environment = dict(os.environ, LD_PRELOAD=f'/proc/self/fd/{preload.fileno()}',
                               FAIL_FLUSH='1')
            execution = subprocess.run([str(executable)], env=environment,
                                       pass_fds=(preload.fileno(),), capture_output=True, timeout=10)
            self.assertEqual((execution.returncode, execution.stdout, execution.stderr),
                             (1, b'later\n', b''))

    def test_native_package_state_output_and_rejection_share_one_invocation(self) -> None:
        specification = (b'package P is pragma SPARK_Mode(On);'
                         b'subtype Small is Integer range 0..9;'
                         b'procedure Choose(Value:out Small);procedure Wrapper(Value:out Small);'
                         b'function Read return Small;end P;')
        body = (b'with Silver_IO,Silver_Arguments;package body P is pragma SPARK_Mode(On);'
                b'Stored:Small:=0;procedure Choose(Value:out Small)is begin Value:=0;'
                b'if ' + VALID + b' then Stored:=3;Value:=Stored;'
                b'Silver_IO.Put("chosen");else ' + REJECT + b'Stored:=4;Value:=Stored;end if;end Choose;'
                b'procedure Wrapper(Value:out Small)is begin Value:=0;Choose(Value);'
                b'if ' + VALID + b' then Silver_IO.Put_Line(Integer\'Image(Value));end if;end Wrapper;'
                b'function Read return Small is begin return Stored;end Read;end P;')
        inventory = {'name': 'P', 'functions': ('Read',),
                     'procedures': {'Choose': ('Value',), 'Wrapper': ('Value',)},
                     'formals': {'Choose': (('Value', 'out'),), 'Wrapper': (('Value', 'out'),), 'Read': ()},
                     'states': ('Stored',), 'writes': {'Choose': ('Stored',), 'Wrapper': ('Stored',)},
                     'assigned': True,
                     'runtime': {'owner': (),
                                 'procedures': {'Choose': ('Input_Is_Valid', 'Put', 'Reject'),
                                                'Wrapper': ('Input_Is_Valid', 'Put_Line')},
                                 'may_output': ('Choose', 'Wrapper'), 'io_loaded': True}}
        source = main(b'Value:P.Small:=0;', b'P.Wrapper(Value);if ' + VALID
                      + b' then Silver_IO.Put_Line(Integer\'Image(P.Read));end if;',
                      arguments=True, package=True)
        executable = self.compile_original(source, kind='selected',
                                           package=(specification, body, inventory),
                                           runtime={'owner': ('First_Or_Default', 'Input_Is_Valid', 'Put_Line'),
                                                    'procedures': {}, 'may_output': (), 'io_loaded': True})
        for arguments in ((), (b'',), (b'abc',), (b'x' * 4096,)):
            self.run_program(executable, b'chosen 3\n 3\n', arguments)
        self.assert_invalid_arguments(executable)

    def test_native_tutorial_helpers_and_returning_reject(self) -> None:
        tutorial = (ROOT / 'docs' / 'tutorial.md').read_bytes()

        def lesson(filename: bytes) -> bytes:
            marker = b'cat > "$silver_lessons/' + filename + b'" <<\'ADA\'\n'
            self.assertEqual(tutorial.count(marker), 1)
            return tutorial.split(marker, 1)[1].split(b'\nADA\n', 1)[0] + b'\n'

        helpers = self.compile_original(
            lesson(b'helpers.adb'),
            procedures={'Show': (), 'Heading': ()},
            formals={'Show': (('Value', 'in'),), 'Heading': ()},
            runtime={'owner': (),
                     'procedures': {'Show': ('Put_Line',), 'Heading': ('Put_Line',)},
                     'may_output': ('Show', 'Heading'), 'io_loaded': True})
        self.run_program(helpers, b'Two values\nValue: 3\nValue:-4\n')

        source = lesson(b'helper-input.adb')
        guarded = self.compile_original(
            source, kind='argument', procedures={'Report': ()}, formals={'Report': ()},
            runtime={'owner': ('First_Or_Default', 'Input_Is_Valid', 'Put_Line'),
                     'procedures': {'Report': ('Input_Is_Valid', 'Put_Line', 'Reject')},
                     'may_output': ('Report',), 'io_loaded': True})
        for arguments in ((), (b'Ada',)):
            self.run_program(guarded, b'Input accepted\nMain continues\n', arguments)
        self.assert_invalid_arguments(guarded)
        # Returning Reject cannot protect an unconditional later output.
        guarded_continuation = (b'   if Silver_Arguments.Input_Is_Valid then\n'
                                b'      Silver_IO.Put_Line ("Main continues");\n'
                                b'   end if;')
        self.assertIn(guarded_continuation, source)
        self.check(source.replace(guarded_continuation,
                                  b'   Silver_IO.Put_Line ("Main continues");'), 2)

    def test_native_refactored_rosetta_samples_preserve_complete_outputs(self) -> None:
        multiplication = b'    ' + b''.join(f'{number:4d}'.encode() for number in range(1, 13)) + b'\n'
        for row in range(1, 13):
            multiplication += f'{row:4d}'.encode()
            multiplication += b''.join(b'    ' if column < row else f'{row * column:4d}'.encode()
                                       for column in range(1, 13)) + b'\n'
        tau = b''.join(f' {number}: {sum(number % divisor == 0 for divisor in range(1, number + 1))}\n'.encode()
                       for number in range(1, 101))
        logical = b''
        for first, second in ((False, False), (False, True), (True, False), (True, True)):
            logical += (f'A={str(first).lower()} B={str(second).lower()} '
                        f'and={str(first and second).lower()} or={str(first or second).lower()} '
                        f'not A={str(not first).lower()} xor={str(first != second).lower()}\n').encode()
        cases = (
            ('rosetta_multiplication_tables.adb', multiplication, (),
             {'Show': (), 'End_Row': ()}, {'Show': (('Value', 'in'),), 'End_Row': ()},
             {'owner': ('Put',), 'procedures': {'Show': ('Put',), 'End_Row': ('Put_Line',)},
              'may_output': ('Show', 'End_Row'), 'io_loaded': True}),
            ('rosetta_tau_function.adb', tau, ('Tau',), {'Show': ()},
             {'Tau': (('N', 'in'),), 'Show': (('N', 'in'),)},
             {'owner': (), 'procedures': {'Show': ('Put_Line',)},
              'may_output': ('Show',), 'io_loaded': True}),
            ('rosetta_logical_operations.adb', logical, (),
             {'Show_Boolean': (), 'Logical_Operations': ()},
             {'Show_Boolean': (('Value', 'in'),), 'Logical_Operations': (('A', 'in'), ('B', 'in'))},
             {'owner': (), 'procedures': {'Show_Boolean': ('Put',), 'Logical_Operations': ('Put', 'Put_Line')},
              'may_output': ('Show_Boolean', 'Logical_Operations'), 'io_loaded': True}),
        )
        for filename, expected, functions, procedures, formals, runtime in cases:
            with self.subTest(sample=filename):
                executable = self.compile_original((ROOT / 'samples' / filename).read_bytes(),
                                                   kind='assigned' if filename == 'rosetta_tau_function.adb' else 'static',
                                                   functions=functions, procedures=procedures, formals=formals,
                                                   runtime=runtime)
                self.run_program(executable, expected)


if __name__ == '__main__':
    unittest.main()
