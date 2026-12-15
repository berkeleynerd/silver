"""Exercise the standalone task suffix reader with original source offsets."""

from pathlib import Path
import subprocess
import tempfile
import unittest

from scripts.platforms import alire_command, native_layout, tool_environment


SPEC_PREFIX = """package Task_Package is
   protected Box is
      procedure Step;
      procedure Reset;
      function Read return Integer;
      procedure Set (V : in Integer);
      procedure Take (V : out Integer);
      procedure Change (V : in out Integer);
   private
      Value : Integer := 0;
   end Box;
"""
BODY_PREFIX = """package body Task_Package is
   protected body Box is
      procedure Step is begin null; end Step;
      procedure Reset is begin Value := 0; end Reset;
      function Read return Integer is begin return Value; end Read;
      procedure Set (V : in Integer) is begin Value := V; end Set;
      procedure Take (V : out Integer) is begin V := Value; end Take;
      procedure Change (V : in out Integer) is begin V := Value; end Change;
   end Box;
"""
FOOTER = "end Task_Package;"
DECLARATION = "task Worker;\n"
TASK_BODY = "task body Worker is begin loop Box.Step; end loop; end Worker;\n"


def span(source, spelling, start):
    first = source.index(spelling, start - 1) + 1
    return first, first + len(spelling)


def worker_row(*fields):
    return "WORKER " + " ".join(map(str, fields))


class StaticTaskReaderTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build = tempfile.TemporaryDirectory(prefix="silver-static-task-reader-")
        cls.addClassCleanup(build.cleanup)
        directory = Path(build.name)
        host = native_layout()
        project = directory / "probe.gpr"
        project.write_text(f'''with "{host.root / 'silver.gpr'}";
project Probe is
   for Source_Dirs use ("{host.root / 'tests'}");
   for Object_Dir use "obj";
   for Exec_Dir use ".";
   for Main use ("static_task_probe.adb");
   package Compiler is
      for Default_Switches ("Ada") use ("-gnat2022", "-gnata", "-gnato");
   end Compiler;
end Probe;
''')
        compiled = subprocess.run(
            alire_command(host, "exec", "--", "gprbuild", "-P", project,
                          "-j1", "-p", "-XSILVER_HOST=" + host.key),
            cwd=host.context, env=tool_environment(host), capture_output=True,
            text=True, timeout=240,
        )
        if compiled.returncode:
            raise AssertionError(compiled.stdout + compiled.stderr)
        cls.probe = directory / "static_task_probe"

    def observe(self, specification, body, control="Complete"):
        result = subprocess.run(
            [self.probe, SPEC_PREFIX + specification, BODY_PREFIX + body,
             str(len(SPEC_PREFIX) + 1), str(len(BODY_PREFIX) + 1), control],
            capture_output=True, text=True, timeout=30,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return result.stdout.splitlines()

    def assert_workers(self, specification, body, workers):
        spec_source = SPEC_PREFIX + specification
        body_source = spec_source + BODY_PREFIX + body
        declaration_start = len(SPEC_PREFIX) + 1
        completion_start = len(spec_source) + len(BODY_PREFIX) + 1
        declarations = [f"DECLARATIONS {len(workers)}"]
        completions = [f"COMPLETIONS {len(workers)}"]
        for declaration, completion, closing, receiver, operation, target in workers:
            declared = span(spec_source, declaration, declaration_start)
            completed = span(body_source, completion, completion_start)
            selected = span(body_source, receiver, completed[1])
            called = span(body_source, operation, selected[1])
            closed = span(body_source, closing, called[1])
            declarations.append(worker_row(*declared, 0, 0, 0, 0, 0, 0, 0, 0, 0))
            completions.append(worker_row(*declared, *completed, *closed, *selected, *called, target))
            declaration_start = declared[1]
            completion_start = closed[1]
        self.assertEqual(self.observe(specification, body), declarations + completions)

    def assert_bad_specification(self, specification, control="Complete"):
        self.assertEqual(self.observe(specification, TASK_BODY + FOOTER, control),
                         ["DECLARATIONS 0", "COMPLETIONS 0"])

    def assert_bad_body(self, body, declarations=DECLARATION, count=1, control="Complete"):
        observed = self.observe(declarations + FOOTER, body, control)
        self.assertEqual(observed[0], f"DECLARATIONS {count}", observed)
        self.assertEqual(observed[count + 1:], ["COMPLETIONS 0"], observed)

    def test_one_worker(self):
        self.assert_workers(DECLARATION + FOOTER, TASK_BODY + FOOTER,
                            [("Worker", "Worker", "Worker", "Box", "Step", 1)])

    def test_two_workers_share_a_target(self):
        self.assert_workers(
            DECLARATION + "task Second;\n" + FOOTER,
            TASK_BODY + TASK_BODY.replace("Worker", "Second") + FOOTER,
            [("Worker", "Worker", "Worker", "Box", "Step", 1),
             ("Second", "Second", "Second", "Box", "Step", 1)],
        )

    def test_two_workers_keep_their_order_and_distinct_targets(self):
        self.assert_workers(
            DECLARATION + "task Second;\n" + FOOTER,
            TASK_BODY.replace("Step", "Reset") + TASK_BODY.replace("Worker", "Second") + FOOTER,
            [("Worker", "Worker", "Worker", "Box", "Reset", 2),
             ("Second", "Second", "Second", "Box", "Step", 1)],
        )

    def test_mixed_case_and_trivia_preserve_original_spans(self):
        specification = (
            "-- task Ignored;\r\nTaSk-- declaration\n\tWorker_1 -- terminator\r\n;\n"
            "eNd-- footer\n tAsK_pAcKaGe; -- eof"
        )
        body = (
            "tAsK-- body heading\r\nbOdY wOrKeR_1 iS bEgIn LoOp\n"
            "-- Box.Reset;\n bOx -- receiver\r\n . -- selector\n sTeP\t;"
            " eNd LoOp; eNd WORKER_1;\r\n END task_package;-- eof"
        )
        self.assert_workers(specification, body,
                            [("Worker_1", "wOrKeR_1", "WORKER_1", "bOx", "sTeP", 1)])

    def test_forbidden_and_malformed_worker_names(self):
        for name in ("tAsK_pAcKaGe", "bOx", "BoOlEaN", "Integer", "TRUE", "False",
                     "lOoP", "String", "Silver_IO", "1Worker", "_Worker", "Worker_", "Bad__Name"):
            with self.subTest(name=name):
                self.assert_bad_specification(f"task {name};\n" + FOOTER)

    def test_duplicate_workers_are_rejected_case_insensitively(self):
        for name in ("Worker", "wOrKeR"):
            with self.subTest(name=name):
                self.assert_bad_specification(DECLARATION + f"task {name};\n" + FOOTER)

    def test_unsupported_declarations(self):
        for declarations in (
            "", "task Worker", "task type Worker;", "task Worker (V : Integer);",
            "task Worker with Priority => 1;", "task Worker is entry Start; end Worker;",
            "task Worker is end Worker;", DECLARATION + "procedure Ordinary;",
            DECLARATION + "private task Second;", DECLARATION + "task Second; task Third;",
        ):
            with self.subTest(declarations=declarations):
                self.assert_bad_specification(declarations + "\n" + FOOTER)

    def test_declarations_exclude_exports_and_ordinary_routines(self):
        for control in ("Visible_Export", "Ordinary_Routine"):
            with self.subTest(control=control):
                self.assert_bad_specification(DECLARATION + FOOTER, control)

    def test_completion_names_and_source_order(self):
        second_body = TASK_BODY.replace("Worker", "Second")
        for body in (second_body + TASK_BODY, TASK_BODY + TASK_BODY, TASK_BODY,
                     TASK_BODY + second_body.replace("end Second", "end Worker"),
                     TASK_BODY + second_body.replace("body Second", "body Other")):
            with self.subTest(body=body):
                self.assert_bad_body(body + FOOTER, DECLARATION + "task Second;\n", 2)
        for body in ("", TASK_BODY.replace("body Worker", "body Other"),
                     TASK_BODY.replace("end Worker;", "end Other;"), TASK_BODY + second_body):
            with self.subTest(body=body):
                self.assert_bad_body(body + FOOTER)

    def test_completions_require_completed_protected_body_and_no_body_state(self):
        for control in ("Incomplete_Body", "Body_State"):
            with self.subTest(control=control):
                self.assert_bad_body(TASK_BODY + FOOTER, control=control)

    def test_reject_wrong_receiver_or_target(self):
        for call in ("Other.Step", "Task_Package.Box.Step", "Step", "Box.Unknown", "Box.Read",
                     "Box.Set", "Box.Take", "Box.Change", "Box.Set (1)", "Box.Step ()"):
            with self.subTest(call=call):
                self.assert_bad_body(TASK_BODY.replace("Box.Step", call) + FOOTER)

    def test_reject_task_locals_and_other_statements(self):
        for original, replacement in (
            ("is begin", "is Local : Integer := 0; begin"),
            ("begin loop", "begin null; loop"),
            ("begin loop", "begin while True loop"),
            ("begin loop", "begin Again : loop"),
            ("Box.Step;", ""),
            ("Box.Step;", "Box.Step; Box.Reset;"),
            ("Box.Step;", "Box.Step; exit;"),
            ("Box.Step;", "delay 1.0; Box.Step;"),
            ("end loop;", "end loop; null;"),
            ("end loop;", "end loop; exception when others => null;"),
            ("task body", "task"),
        ):
            with self.subTest(replacement=replacement):
                self.assert_bad_body(TASK_BODY.replace(original, replacement) + FOOTER)

    def test_premature_end(self):
        for specification in ("", "task", "task Worker", DECLARATION, DECLARATION + "end Task_Package"):
            with self.subTest(specification=specification):
                self.assert_bad_specification(specification)
        for body in ("", "task", "task body", "task body Worker is begin loop",
                     "task body Worker is begin loop Box.",
                     TASK_BODY.split("end loop", 1)[0], TASK_BODY.split("end Worker", 1)[0], TASK_BODY):
            with self.subTest(body=body):
                self.assert_bad_body(body)

    def test_malformed_footer_and_trailing_tokens(self):
        for footer in ("end;", "end Other;", "end Task_Package", "end Task_Package -- ;",
                       FOOTER + ";", FOOTER + " task Third;", FOOTER + "\n-- ok\npragma SPARK_Mode (On);"):
            with self.subTest(footer=footer):
                self.assert_bad_specification(DECLARATION + footer)
                self.assert_bad_body(TASK_BODY + footer)

    def test_comment_and_token_boundaries(self):
        for declaration in ("taskWorker;", "task2 Worker;", "ta-- comment\nsk Worker;",
                            "task Worker-- ; end Task_Package;"):
            with self.subTest(declaration=declaration):
                self.assert_bad_specification(declaration + FOOTER)
        for original, replacement in (("task body", "taskbody"), ("body Worker", "body_Worker"),
                                      ("is begin", "isbegin"), ("begin loop", "beginloop"),
                                      ("Box.Step", "Box..Step"), ("Box.Step", "Box.St-- comment\nep"),
                                      ("Box.Step", "Box.Step2"), ("end loop", "endloop"),
                                      ("end Worker;", "endWorker;"), ("Box.Step;", "Box.Step-- ;")):
            with self.subTest(replacement=replacement):
                self.assert_bad_body(TASK_BODY.replace(original, replacement) + FOOTER)


if __name__ == "__main__":
    unittest.main()
