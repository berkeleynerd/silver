"""Admission controls for original protected declarations, operations and callers."""
from pathlib import Path
import tempfile
import unittest

from tests.test_library_packages import main
from tests.test_silver import invoke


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
              statements=STATEMENTS, declarations=DECLARATIONS):
        with tempfile.TemporaryDirectory(prefix="silver-protected-reader-") as temporary:
            directory = Path(temporary)
            (directory / "p.ads").write_bytes(specification)
            (directory / "p.adb").write_bytes(body)
            application = directory / "main.adb"
            application.write_bytes(main(declarations, statements))
            result = invoke("check", application)
            self.assertEqual(result.returncode, 0 if accepted else 2, result.stdout)
            if not accepted:
                self.assertIn("outside the Silver catalogue", result.stdout)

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
