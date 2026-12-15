"""Admission controls for original protected declarations, operations and callers."""
from pathlib import Path
import subprocess
import tempfile
import unittest

from scripts.platforms import alire_command, tool_environment
from tests.test_library_packages import main
from tests.test_silver import HOST, ROOT, invoke


SPEC = (b"package P is pragma SPARK_Mode(On);subtype Small is Integer range 0..2;"
        b"protected Box is procedure Step;procedure Set(V:in Integer;Ready:out Boolean);"
        b"function Read return Small;function Full return Boolean;"
        b"private N:Small:=0;Flag:Boolean:=False;end Box;"
        b"procedure Read(R:out Small);procedure Again(R:out Small);end P;")
BODY = (b"package body P is pragma SPARK_Mode(On);protected body Box is "
        b"procedure Step is begin if N<2 then N:=N+1;end if;end Step;"
        b"procedure Set(V:in Integer;Ready:out Boolean)is begin Ready:=not Flag;"
        b"if not Flag then if V>=0 and then V<=2 then N:=V;Flag:=True;end if;end if;end Set;"
        b"function Read return Small is begin return N;end Read;"
        b"function Full return Boolean is begin return Flag;end Full;end Box;"
        b"procedure Read(R:out Small)is begin R:=Box.Read;end Read;"
        b"procedure Again(R:out Small)is begin R:=0;Read(R);end Again;end P;")
DECLARATIONS = b"X:P.Small:=0;B:Boolean:=False;"
STATEMENTS = (b"P.Box.Step;P.Box.Set(Ready=>B,V=>2);"
              b"X:=P.Box.Read;B:=P.Box.Full;P.Read(X);P.Again(X);")


class ProtectedObjectReaderTests(unittest.TestCase):
    def check(self, accepted=True, *, specification=SPEC, body=BODY,
              statements=STATEMENTS, declarations=DECLARATIONS, arguments=False):
        with tempfile.TemporaryDirectory(prefix="silver-protected-reader-") as temporary:
            directory = Path(temporary)
            (directory / "p.ads").write_bytes(specification)
            (directory / "p.adb").write_bytes(body)
            application = directory / "main.adb"
            source = main(declarations, statements)
            application.write_bytes((b"with Silver_Arguments;" if arguments else b"") + source)
            result = invoke("check", application)
            self.assertEqual(result.returncode, 0 if accepted else 2, result.stdout)
            if not accepted:
                self.assertIn("outside the Silver catalogue", result.stdout)

    def test_protected_member_scope_and_shadowing(self):
        # Keep declarations, completions and uses consistent for each collision.
        for name in (b"p", b"bOx"):
            with self.subTest(operation=name):
                self.check(False, specification=SPEC.replace(b"Step", name),
                           body=BODY.replace(b"Step", name), statements=STATEMENTS.replace(b"Step", name))
            with self.subTest(cell=name):
                self.check(False, specification=SPEC.replace(b"Flag", name), body=BODY.replace(b"Flag", name))
        for name, accepted in ((b"p", False), (b"N", True)):
            with self.subTest(formal=name):
                self.check(accepted, specification=SPEC.replace(b"Ready", name),
                           body=BODY.replace(b"Ready", name).replace(b"then N:=V;", b"then null;"),
                           statements=STATEMENTS.replace(b"Ready", name))
            with self.subTest(local=name):
                self.check(accepted, body=BODY.replace(b"return Boolean is begin return Flag;",
                    b"return Boolean is " + name + b":Boolean:=Flag;begin return " + name + b";"))

        self.check(specification=SPEC.replace(b"protected Box", b"Limit:constant Small:=2;protected Box"),
                   body=BODY.replace(b"if N<2", b"if N<Limit"))
        self.check(specification=SPEC.replace(b"protected Box",
                   b"Step:constant Integer:=0;subtype Flag is Integer range 0..1;protected Box"))
        self.check(body=BODY.replace(b"end Box;procedure Read", b"end Box;N:Small:=0;procedure Read")
                   .replace(b"R:=0;Read(R);", b"R:=N;Read(R);"))

    def test_selected_scopes_named_actuals_and_ordinary_wrappers(self):
        self.check()
        self.check(statements=b"null;")
        self.check(specification=SPEC.replace(b"N:Small:=0;", b"N:Small:=2;")
                   .replace(b"Flag:Boolean:=False;", b"Flag:Boolean:=tRuE;"))
        self.check(specification=SPEC.replace(b"N:Small:=0;",
                                              b"Low:Integer:=-2147483648;High:Integer:=+2147483647;N:Small:=0;"))
        self.check(body=BODY.replace(b"end Box;procedure Read",
                                     b"end Box;Local:Integer:=0;procedure Read")
                   .replace(b"R:=0;Read(R);", b"R:=0;Local:=Local;Read(R);"))
        self.check(body=BODY.replace(b"Full return Boolean is begin return Flag;",
                                     b"Full return Boolean is Flag:Boolean:=True;begin Flag:=False;return Flag;"))

    def test_object_identity_scalar_initialization_and_visibility(self):
        for wrong in (b"N:Small;", b"N:Small:=3;", b"N:Small:=1+1;",
                      b"N:Small:=P.Box.Read;", b"N:constant Small:=0;"):
            with self.subTest(declaration=wrong):
                self.check(False, specification=SPEC.replace(b"N:Small:=0;", wrong))
        for wrong in (b"Flag:Boolean;", b"Flag:Boolean:=not False;", b"N:Boolean:=False;"):
            with self.subTest(declaration=wrong):
                self.check(False, specification=SPEC.replace(b"Flag:Boolean:=False;", wrong))
        self.check(False, specification=SPEC.replace(b"end Box;", b"end P;"))
        self.check(False, body=BODY.replace(b"protected body Box", b"protected body Other"))
        self.check(False, body=BODY.replace(b"end Box;", b"end P;"))
        self.check(False, body=BODY.replace(b"function Full return Boolean", b"function Is_Full return Boolean"))
        self.check(False, body=BODY.replace(b"R:=Box.Read;", b"R:=N;"))
        self.check(False, statements=b"X:=P.Box.N;")
        self.check(False, statements=b"X:=P.Other.Read;")
        self.check(False, statements=b"P.Box.Flag:=True;")
        self.check(False, body=BODY.replace(b"end Box;procedure Read", b"end Box;Hidden:Small:=0;procedure Read")
                   .replace(b"return N;", b"return Hidden;"))

    def test_singleton_and_ordered_completions(self):
        read = b"function Read return Small is begin return N;end Read;"
        full = b"function Full return Boolean is begin return Flag;end Full;"
        for replacement in (full, read + full + full, full + read):
            with self.subTest(completions=replacement):
                self.check(False, body=BODY.replace(read + full, replacement))
        second = b"protected Other is procedure Act;private V:Integer:=0;end Other;"
        extra = b"protected body Other is procedure Act is begin V:=1;end Act;end Other;"
        self.check(False, specification=SPEC.replace(b"end Box;", b"end Box;" + second),
                   body=BODY.replace(b"end Box;", b"end Box;" + extra))

    def test_component_boolean_literal_visibility_at_each_declaration(self):
        spec = (b"package P is pragma SPARK_Mode(On);%sprotected Box is "
                b"function Get return Boolean;private %send Box;end P;")
        body = (b"package body P is pragma SPARK_Mode(On);protected body Box is "
                b"function Get return Boolean is begin return Flag;end Get;end Box;end P;")
        for literal, other in ((b"tRuE", b"False"), (b"fAlSe", b"True")):
            flag = b"Flag:Boolean:=" + literal + b";"
            shadow = literal.upper() + b":Boolean:=" + other + b";"
            export = literal.upper() + b":constant Boolean:=" + other + b";"
            for accepted, exports, cells in (
                (True, b"", flag),
                (True, b"", flag + shadow),
                (True, export, b"Flag:Boolean:=" + other + b";"),
                (False, b"", shadow + flag),
                (False, export, flag),
                (False, b"", literal + b":Integer:=0;" + flag),
                (False, b"subtype " + literal + b" is Integer range 0..1;", flag),
            ):
                with self.subTest(exports=exports, cells=cells):
                    self.check(accepted, specification=spec % (exports, cells), body=body,
                               declarations=b"B:Boolean:=False;", statements=b"B:=P.Box.Get;")

        # The private declarations hide both exported names. The last
        # initializer sees the earlier private Boolean and bounded Integer.
        exports = b"N:constant Integer:=9;Flag:constant Boolean:=True;"
        prefix = b"Earlier:Boolean:=True;N:Integer range 0..2:=1;"
        for accepted, last in (
            (True, b"Flag:Boolean:=False;"),
            (False, b"Flag:Boolean:=Earlier;"),
            (False, b"Flag:Boolean:=N=1;"),
            (False, b"Flag:Boolean:=False "),
        ):
            with self.subTest(last=last):
                self.check(accepted, specification=spec % (exports, prefix + last), body=body,
                           declarations=b"B:Boolean:=False;", statements=b"B:=P.Box.Get;")

    def test_call_free_full_domain_actions(self):
        for wrong in (b"N:=N+1;", b"Box.Step;", b"Step;", b"P.Box.Step;",
                      b"if False then Step;end if;",
                      b"for I in 1..0 loop null;end loop;"):
            with self.subTest(statement=wrong):
                self.check(False, body=BODY.replace(b"if N<2 then N:=N+1;end if;", wrong))
        self.check(False, body=BODY.replace(b"begin return N;", b"begin N:=0;return N;"))
        self.check(False, body=BODY.replace(b"Full return Boolean is begin return Flag;end Full;",
                                           b"Full return Boolean is (Flag);"))
        self.check(False, body=b"with Silver_IO;" + BODY.replace(b"N:=N+1;", b'Silver_IO.Put_Line("x");'))
        self.check(False, body=BODY.replace(b"Ready:=not Flag;", b"Ready:=Ready;"))
        self.check(False, body=BODY.replace(b"R:=Box.Read;", b"R:=Box.Read+1;"))

    def test_volatile_results_and_closed_call_sites(self):
        for wrong in (b"if P.Box.Full then null;end if;", b"X:=P.Box.Read+1;",
                      b"X:=(P.Box.Read);", b"P.Box.Set(P.Box.Read,B);",
                      b"P.Box.Set(Ready=>B,V=>B);", b"P.Box.Set(V=>2,V=>1);",
                      b"P.Box.Read;", b"P.Box.Step();", b"X:=P.Read;"):
            with self.subTest(statement=wrong):
                self.check(False, statements=wrong)
        self.check(False, declarations=b"X:P.Small:=P.Box.Read;", statements=b"null;")
        self.check(False, declarations=b"procedure Local is begin P.Box.Step;end Local;",
                   statements=b"Local;")
        self.check(False, body=BODY.replace(b"procedure Again(R:out Small)is begin R:=0;Read(R);",
                                           b"procedure Again(R:out Small)is Box:Integer:=0;begin R:=0;Box.Step;"))

    def test_indirect_output_wrapper_and_ordinary_call_order(self):
        spec = SPEC.replace(b"end Box;procedure Read", b"end Box;procedure Emit;procedure Read")
        body = b"with Silver_IO;" + BODY.replace(
            b"end Box;procedure Read",
            b'end Box;procedure Emit is begin Silver_IO.Put_Line("x");end Emit;procedure Read')
        self.check(specification=spec, body=body, statements=b"P.Emit;")
        self.check(False, specification=spec, body=body.replace(b"if N<2 then", b"Emit;if N<2 then"),
                   statements=b"P.Emit;")

    def test_quiet_actions_do_not_establish_invalid_input_rejection(self):
        spec = (b"package P is pragma SPARK_Mode(On);protected Box is procedure Idle;"
                b"private N:Integer:=0;end Box;procedure Pass;procedure Quiet;"
                b"procedure Deny;procedure Emit;end P;")
        body = (b"with Silver_Arguments,Silver_IO;package body P is pragma SPARK_Mode(On);"
                b"protected body Box is procedure Idle is begin null;end Idle;end Box;"
                b"procedure Pass is begin Box.Idle;end Pass;"
                b"procedure Quiet is begin null;end Quiet;"
                b"procedure Deny is begin Silver_Arguments.Reject;end Deny;"
                b'procedure Emit is begin Silver_IO.Put_Line("x");end Emit;end P;')
        declarations = b'Message:constant String:=Silver_Arguments.First_Or_Default("");'
        cases = [
            (False, b"P.Box.Idle;"),
            (False, b"P.Pass;"),
            (False, b"P.Quiet;"),
            (True, b"P.Box.Idle;Silver_Arguments.Reject;"),
            (True, b"if Silver_Arguments.Input_Is_Valid then P.Box.Idle;"
                   b"else Silver_Arguments.Reject;end if;"),
            (True, b"P.Deny;"),
            (True, b"P.Box.Idle;P.Deny;"),
            (False, b"P.Emit;P.Deny;"),
            (True, b"if Silver_Arguments.Input_Is_Valid then P.Emit;else P.Deny;end if;"),
        ]
        for accepted, statements in cases:
            with self.subTest(statements=statements):
                self.check(accepted, specification=spec, body=body, arguments=True,
                           declarations=declarations, statements=statements)
        self.check(specification=spec, body=body, declarations=b"", statements=b"P.Box.Idle;")

    def test_getter_result_stays_fresh_after_a_guard_on_an_earlier_read(self):
        spec = (b"package P is pragma SPARK_Mode(On);protected Box is function Read return Integer;"
                b"private N:Integer:=0;end Box;end P;")
        body = (b"package body P is pragma SPARK_Mode(On);protected body Box is "
                b"function Read return Integer is begin return N;end Read;end Box;end P;")
        declarations = b"Old:Integer:=0;Next_Value:Integer:=0;"
        self.check(specification=spec, body=body, declarations=declarations,
                   statements=b"Old:=P.Box.Read;if Old<2147483647 then Next_Value:=Old+1;end if;")
        self.check(False, specification=spec, body=body, declarations=declarations,
                   statements=b"Old:=P.Box.Read;if Old<2147483647 then Next_Value:=P.Box.Read;"
                              b"Next_Value:=Next_Value+1;end if;")

    def test_in_out_copy_back_and_qualified_named_aliases(self):
        spec = (b"package P is pragma SPARK_Mode(On);protected Box is "
                b"procedure Copy(A:in Integer;B:in out Integer);private N:Integer:=0;end Box;end P;")
        body = (b"package body P is pragma SPARK_Mode(On);protected body Box is "
                b"procedure Copy(A:in Integer;B:in out Integer)is begin N:=B;B:=A;end Copy;end Box;end P;")
        decl = b"A:Integer:=0;B:Integer:=1;Narrow:Integer range 0..1:=0;"
        self.check(specification=spec, body=body, declarations=decl, statements=b"P.Box.Copy(B=>B,A=>A);")
        self.check(False, specification=spec, body=body, declarations=decl, statements=b"P.Box.Copy(B=>B,A=>B);")
        self.check(False, specification=spec, body=body, declarations=decl, statements=b"P.Box.Copy(A,Narrow);")
        spec = spec.replace(b"A:in Integer", b"A:out Integer")
        body = body.replace(b"A:in Integer", b"A:out Integer").replace(b"N:=B;B:=A;", b"A:=N;B:=N;")
        self.check(specification=spec, body=body, declarations=decl, statements=b"P.Box.Copy(A,B);")
        self.check(False, specification=spec, body=body, declarations=decl, statements=b"P.Box.Copy(A,A);")

    def test_ordinary_functions_cannot_acquire_even_with_a_scalar_assignment(self):
        spec = SPEC.replace(b"end Box;procedure Read", b"end Box;function Probe return Small;procedure Read")
        body = BODY.replace(b"end Box;procedure Read",
                            b"end Box;function Probe return Small is V:Small:=0;begin V:=2;return V;"
                            b"end Probe;procedure Read")
        self.check(specification=spec, body=body, statements=b"X:=P.Probe;")
        self.check(False, specification=spec, body=body.replace(b"begin V:=2;", b"begin V:=Box.Read;"),
                   statements=b"X:=P.Probe;")


class ProtectedCallGraphTests(unittest.TestCase):
    def test_original_call_owners_and_resolved_direct_edges(self):
        specification = (
            b"package P is pragma SPARK_Mode(On);"
            b"protected Box is procedure Step;function Read return Integer;"
            b"private N:Integer:=0;end Box;"
            b"function Read return Integer;function Echo(V:in Integer)return Integer;"
            b"function Wrap return Integer;procedure Step;procedure Dead;"
            b"procedure Fetch(V:out Integer);function Flag return Boolean;procedure Initialize;end P;"
        )
        body = (
            b"package body P is pragma SPARK_Mode(On);protected body Box is "
            b"procedure Step is begin N:=0;end Step;function Read return Integer is begin return N;end Read;end Box;"
            b"function Read return Integer is (7);function Echo(V:in Integer)return Integer is (V);"
            b"function Wrap return Integer is (Echo(Read));procedure Step is begin Box.Step;end Step;"
            b"procedure Dead is begin if False then Step;end if;end Dead;"
            b"procedure Fetch(V:out Integer)is begin V:=Box.Read;end Fetch;"
            b"function Flag return Boolean is (True);procedure Initialize is X:Integer:=Read;begin null;end Initialize;end P;"
        )
        # IDs follow the source declarations. The protected operations own 1, 2.
        package_edges = {1: [], 2: [], 3: [], 4: [], 5: [3, 4],
                         6: [1], 7: [6], 8: [2], 9: [], 10: [3]}
        cases = [
            (main(), []),
            (main(b"X:Integer:=P.Wrap;", b"P.Fetch(X);"), [5, 8]),
            (main(b"X:Integer:=0;", b"if False then P.Dead;P.Box.Step;end if;X:=P.Box.Read;"), [1, 2, 7]),
            (main(b"procedure Local is begin null;end Local;", b"Local;"), []),
            (main(statements=b"if False and then P.Flag then P.Step;end if;"
                             b"for I in 2..1 loop P.Dead;end loop;"), [6, 7, 9]),
            (main(statements=b"Silver_IO.Put_Line(Integer'Image(P.Echo(P.Read)));"), [3, 4]),
            (main(b"A:array(1..2)of Integer:=(P.Echo(1),P.Read);"
                  b"B:array(1..2)of Boolean:=(P.Flag,False);"), [3, 4, 9]),
        ]
        with tempfile.TemporaryDirectory(prefix="silver-protected-calls-") as temporary:
            directory = Path(temporary)
            project = directory / "probe.gpr"
            project.write_text(f'''with "{ROOT / 'silver.gpr'}";
project Probe is
   for Source_Dirs use ("{ROOT / 'tests'}");
   for Object_Dir use "obj";
   for Exec_Dir use ".";
   for Main use ("protected_call_graph_probe.adb");
   package Compiler is
      for Default_Switches ("Ada") use ("-gnat2022", "-gnata", "-gnato");
   end Compiler;
end Probe;
''')
            build = subprocess.run(alire_command(HOST, "exec", "--", "gprbuild", "-P", project,
                                                 "-j1", "-p", "-XSILVER_HOST=" + HOST.key),
                                   cwd=HOST.context, env=tool_environment(HOST),
                                   capture_output=True, text=True, timeout=120)
            self.assertEqual(build.returncode, 0, build.stdout + build.stderr)
            for source, main_edges in cases:
                with self.subTest(main_source=source):
                    result = subprocess.run([directory / "protected_call_graph_probe", specification, body, source],
                                            capture_output=True, text=True, timeout=120)
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    rows = [list(map(int, line.split())) for line in result.stdout.splitlines()]
                    self.assertEqual(rows, [[owner, *callees] for owner, callees in
                                            {0: main_edges, **package_edges}.items()])
