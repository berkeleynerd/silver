"""Exercise task inventory through the complete original application units."""

from dataclasses import dataclass, replace
from pathlib import Path
import subprocess
import tempfile
import unittest

from tests import mailbox_fixtures, periodic_fixtures, scalar_worker_fixtures
from scripts.platforms import alire_command, native_layout, tool_environment


FOOTER = "end Protected_Example;\n"
PRAGMA = "   pragma SPARK_Mode (On);\n"
MAIN = "with Protected_Example;\nprocedure Main is\n" + PRAGMA + "begin\n   null;\nend Main;\n"
INCREMENT = """      procedure Increment is
      begin
         if Value < 100 then
            Value := Value + 1;
         end if;
      end Increment;
"""
DECREMENT = """      procedure Decrement is
      begin
         if Value > 0 then
            Value := Value - 1;
         end if;
      end Decrement;
"""


@dataclass(frozen=True)
class Sources:
    specification: str
    body: str
    main: str = MAIN

    def change(self, unit, original, replacement):
        source = getattr(self, unit)
        if source.count(original) != 1:
            raise AssertionError(f"{original!r} must occur once in {unit}")
        return replace(self, **{unit: source.replace(original, replacement)})


def task_body(worker, receiver, operation):
    return (f"   task body {worker} is\n   begin\n      loop\n"
            f"         {receiver}.{operation};\n      end loop;\n   end {worker};\n")


def counter_sources(*calls, decrement=False):
    specification = (
        "package Protected_Example is\n" + PRAGMA +
        "   protected Counter is\n      procedure Increment;\n" +
        ("      procedure Decrement;\n" if decrement else "") +
        "   private\n      Value : Integer range 0 .. 100 := 0;\n   end Counter;\n" +
        "".join(f"   task {worker};\n" for worker, _ in calls) + FOOTER
    )
    body = ("package body Protected_Example is\n" + PRAGMA + "   protected body Counter is\n"
            + INCREMENT + (DECREMENT if decrement else "") + "   end Counter;\n"
            + "".join(task_body(worker, "Counter", operation) for worker, operation in calls) + FOOTER)
    return Sources(specification, body)


# These four bundles retain the producer fixtures' exact bytes, including trivia.
SINGLE = counter_sources(("Producer", "Increment"))
PAIR = counter_sources(("Producer", "Increment"), ("Consumer", "Decrement"), decrement=True)
SHARED = counter_sources(("Producer", "Increment"), ("Other", "Increment"))
ENTRY = (PAIR.change("specification", "procedure Decrement;", "entry Decrement;")
         .change("specification", "   end Counter;", "      Ready : Boolean := False;\n   end Counter;")
         .change("body", "procedure Decrement is", "entry Decrement when Ready is")
         .change("body", "      end Increment;", "         Ready := True;\n      end Increment;")
         .change("body", "      end Decrement;", "         Ready := False;\n      end Decrement;"))
CHECKPOINT = Sources(
    """package Protected_Example is
   pragma SPARK_Mode (On);
   protected Checkpoint is
      procedure Step_A;
      procedure Step_B;
   private
      A_Ready : Boolean := False;
      B_Ready : Boolean := False;
      A_Part  : Boolean := False;
      B_Part  : Boolean := False;
   end Checkpoint;

   task Worker_A;
   task Worker_B;
end Protected_Example;
""",
    """package body Protected_Example is
   pragma SPARK_Mode (On);
   protected body Checkpoint is
      procedure Step_A is
      begin
         if not A_Ready then
            A_Part := not A_Part;
            if B_Ready then
               B_Ready := False;
            else
               A_Ready := True;
            end if;
         end if;
      end Step_A;

      procedure Step_B is
      begin
         if not B_Ready then
            B_Part := not B_Part;
            if A_Ready then
               A_Ready := False;
            else
               B_Ready := True;
            end if;
         end if;
      end Step_B;
   end Checkpoint;

""" + task_body("Worker_A", "Checkpoint", "Step_A") + "\n"
    + task_body("Worker_B", "Checkpoint", "Step_B") + FOOTER,
)


def with_getter(sources):
    return sources.change("specification", "   private\n",
                          "      function Read return Integer;\n   private\n").change(
        "body", "   end Counter;\n",
        "      function Read return Integer is begin return Value; end Read;\n   end Counter;\n",
    )


def getter_wrapper(sources):
    signature = "   procedure Read_Twice (First : out Integer; Second : out Integer)"
    return with_getter(sources).change("specification", FOOTER, signature + ";\n" + FOOTER).change(
        "body", FOOTER, signature + " is\n   begin\n"
        "      First := Counter.Read;\n      Second := Counter.Read;\n   end Read_Twice;\n" + FOOTER,
    ).change("main", "begin\n   null;", "   First : Integer := 0;\n   Second : Integer := 0;\n"
             "begin\n   Protected_Example.Read_Twice (First, Second);")


def site(source, prefix, name, *, offset=0, start=0):
    first = source.lower().index((prefix + name).lower(), start) + len(prefix) + offset + 1
    return first, first + len(name)


def row(*fields):
    return " ".join(map(str, fields))


class StaticTaskInventoryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build = tempfile.TemporaryDirectory(prefix="silver-static-task-inventory-")
        cls.addClassCleanup(build.cleanup)
        directory = Path(build.name)
        host = native_layout()
        project = directory / "probe.gpr"
        project.write_text(f'''with "{host.root / 'silver.gpr'}";
project Probe is
   for Source_Dirs use ("{host.root / 'tests'}");
   for Object_Dir use "obj";
   for Exec_Dir use ".";
   for Main use ("static_task_inventory_probe.adb");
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
        cls.probe = directory / "static_task_inventory_probe"

    def observe(self, sources, *options):
        result = subprocess.run(
            [self.probe, sources.specification, sources.body, sources.main, *options],
            capture_output=True, text=True, timeout=30,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return result.stdout.splitlines()

    def assert_inventory(self, sources, receiver, states, operations, workers, *, entry=None):
        spec, body, main = sources.specification, sources.body, sources.main
        body_offset = len(spec)
        expected = [row("TASKS", len(workers)),
                    row("MAIN", *site(main, "procedure ", "Main", offset=body_offset + len(body))),
                    row("PROTECTED", *site(spec, "protected ", receiver),
                        *site(body, "protected body ", receiver, offset=body_offset), states)]
        for index, operation in enumerate(operations, 1):
            prefix = "entry " if operation == entry else "procedure "
            expected.append(row("OPERATION", index, *site(spec, prefix, operation),
                                *site(body, prefix, operation, offset=body_offset)))
        for index, (worker, target) in enumerate(workers, 1):
            operation = operations[target - 1]
            declaration = site(spec, "task ", worker)
            completion = site(body, "task body ", worker, offset=body_offset)
            start = completion[1] - body_offset - 1
            closing = site(body, "end ", worker, offset=body_offset, start=start)
            selected = site(body, "         ", receiver, offset=body_offset, start=start)
            called = site(body, receiver + ".", operation, offset=body_offset, start=start)
            expected.append(row("WORKER", index, *declaration, *completion, *closing, *selected, *called, target))
        self.assertEqual(self.observe(sources), expected)

    def assert_rejected(self, sources):
        self.assertEqual(self.observe(sources), ["TASKS 0"])

    def test_scalar_worker_sites(self):
        for case in scalar_worker_fixtures.RECORDS:
            spec, body, main = scalar_worker_fixtures.units(case)
            with self.subTest(case=case):
                source = Sources(spec, body, main)
                observed = self.observe(source)
                self.assertEqual(observed[0], "TASKS 2")
                self.assertEqual([r.split()[-1] for r in observed if r.startswith("WORKER")],
                                 ["1", "2"] if case == "feeder" else ["2", "1"])
                start = body.index("task body Worker")
                offsets = []
                for token in ("Request", "Candidate", "Request", "Candidate", "Decode",
                              "Request", "Gate", "Claim", "Candidate"):
                    pos = body.index(token, start)
                    start = pos + len(token)
                    offsets.extend((len(spec) + pos + 1, len(spec) + start + 1))
                self.assertIn(row("SCALAR", *offsets), observed)
                renamed = [unit.replace("Worker", "Processor").replace("Gate", "Mailbox")
                           .replace("Decode", "Translate").replace("Request", "Input_Code")
                           .replace("Candidate", "Player_Id").replace("Claim", "Publish")
                           .replace("Take", "Receive").replace("Feeder", "Source_Task")
                           for unit in (spec, body, main)]
                renamed[1] = renamed[1].replace("Translate (Input_Code);", "tRaNsLaTe (input_CODE);")
                self.assertEqual(self.observe(Sources(*renamed))[0], "TASKS 2")

    def test_scalar_worker_rejections(self):
        source = Sources(*scalar_worker_fixtures.units("feeder"))
        for old, new in (
            ("Request : Integer;", "Request : Integer range 0 .. 10;"),
            ("Candidate : Integer;", "Candidate : Integer := 0;"),
            ("Request : Integer;", "Candidate : Integer;"),
            ("Command := Code;", "null;"),
            ("Command := Code;", "if Pending then Command := Code; end if;"),
            ("Gate.Take (Request);", "Gate.Take (Candidate);"),
            ("Candidate := Decode (Request);", "Candidate := Decode (Candidate);"),
            ("Candidate := Decode (Request);", "Request := Decode (Request);"),
            ("Candidate := Decode (Request);", "Candidate := Request;"),
            ("Gate.Claim (Candidate);", "Gate.Claim (Request);"),
            ("Gate.Claim (Candidate);", "Gate.Offer;"),
            ("Gate.Offer;", "Gate.Take (Request);"),
            ("Gate.Offer;", "delay 0.1; Gate.Offer;"),
            ("return Result;", "return Command + 1;"),
            ("return Result;", "return Code;"),
            ("return Result;", "Gate.Offer; return Result;"),
            ("return Result;", "return Decode (Command);"),
            ("return Result;", "for I in 1 .. 2 loop Result := I; end loop; return Result;"),
            ("when Pending is", "when Command is"),
            ("end Worker;", "end Feeder;"),
        ):
            with self.subTest(change=new):
                self.assert_rejected(source.change("body", old, new))
        for name in ("Decode", "Gate", "Worker", "Feeder", "Protected_Example", "Candidate"):
            with self.subTest(local=name):
                self.assert_rejected(replace(source, body=source.body.replace("Request", name)))
        for name in ("Pending", "pending"):
            spec, body, main = scalar_worker_fixtures.units("feeder")
            self.assert_rejected(Sources(spec.replace("Command : out", name + " : out"),
                                         body.replace("Command : out", name + " : out")
                                         .replace("Command := Code", name + " := Code"), main))
        self.assert_rejected(source.change("main", "null;", "Protected_Example.Gate.Offer;"))

    def test_periodic_offsets_and_period_bounds(self):
        for case in periodic_fixtures.ACCEPTED:
            main, spec, body = (data.decode("ascii") for data in periodic_fixtures.originals(case).values())
            sources = Sources(spec, body, main)
            original = spec + body
            period = int(body.split("Milliseconds (")[1].split(")")[0])
            sites = [original.rindex(".", 0, original.index("Milliseconds")),
                     original.index("-", original.index("Time_Last")),
                     original.index(".Seconds"), original.index("- Period"), original.index("+", original.index("then", original.index("Time_Last")))]
            with self.subTest(case=case):
                result = self.observe(sources)
                self.assertEqual(result[0], "TASKS 1")
                self.assertEqual(result[-1], row("PERIOD", period, *(site + 1 for site in sites)))

    def test_periodic_mailbox_roles(self):
        for order in mailbox_fixtures.ORDERS:
            spec, body, main = mailbox_fixtures.units(order)
            source = Sources(spec, body, main)
            with self.subTest(order=order):
                result = self.observe(source)
                self.assertEqual(result[0], "TASKS 2")
                self.assertEqual([r.split()[0] for r in result[-3:]],
                                 ["WORKER", "PERIOD", "WORKER"] if order == "producer" else
                                 ["WORKER", "WORKER", "PERIOD"])
                self.assertEqual([r.split()[-1] for r in result if r.startswith("WORKER")],
                                 ["1", "2"] if order == "producer" else ["2", "1"])
                swapped = body.replace("Gate.Signal;", "Gate.Temp;").replace(
                    "Gate.Take;", "Gate.Signal;").replace("Gate.Temp;", "Gate.Take;")
                self.assert_rejected(Sources(spec, swapped, main))
                for name in ("Ada", "Next", "Period"):
                    self.assert_rejected(Sources(spec.replace("Consumer", name),
                                                 body.replace("Consumer", name), main))
                self.assert_rejected(source.change("body", "15811200", "15811199"))
                self.assert_rejected(source.change("body", "Gate.Take;", "Gate.Signal;"))
                self.assert_rejected(source.change("body", "delay until Next;", ""))
                self.assert_rejected(source.change("body", "with Ada.Real_Time;", ""))

    def test_periodic_refusals(self):
        main, spec, body = (data.decode("ascii") for data in periodic_fixtures.originals().values())
        source = Sources(spec, body, main)
        for literal in ("0", "-1", "+1", "01", "1_0", "1.0", "1E2", "Other", "2147483648", "99999999999"):
            with self.subTest(literal=literal):
                self.assert_rejected(source.change("body", "Milliseconds (100)", f"Milliseconds ({literal})"))
        for old, new in (
            ("with Ada.Real_Time;", ""), ("with Ada.Real_Time;", "with Ada.Calendar;"),
            ("use type Ada.Real_Time.Time;", "use Ada.Real_Time;"), ("constant ", ""),
            ("Time_Span", "Time"), ("Milliseconds", "Seconds"), ("Clock;", "Time_Last;"),
            (" <= ", " < "), (" - Period then", " then"), ("15811200", "15811199"),
            (" - Ada.Real_Time.Seconds (15811200)", ""), ("Next + Period", "Ada.Real_Time.Clock + Period"),
            ("delay until Next;", "delay 0.1;"), ("delay until Next;", "delay until Ada.Real_Time.Time_Last;"),
            ("delay until Next;", ""), ("Gate.Signal;", "Gate.Signal; Gate.Signal;"),
            ("Pending := not Pending;", "delay until Ada.Real_Time.Clock;"),
            ("end if;", "else Next := Ada.Real_Time.Clock; end if;"),
            ("delay until Next;\n            Gate.Signal;", "Gate.Signal; delay until Next;"),
        ):
            with self.subTest(old=old, new=new):
                self.assert_rejected(source.change("body", old, new))
        for old in ("Protected_Example", "Producer", "Gate"):
            for new in ("AdA", "Period", "Next"):
                with self.subTest(old=old, new=new):
                    self.assert_rejected(Sources(*(s.replace(old, new) for s in (spec, body, main))))

    def test_guarded_entry_original_positions_and_unique_caller(self):
        swapped = ENTRY.change("specification", "task Producer;\n   task Consumer;",
                               "task Consumer;\n   task Producer;").change(
            "body", task_body("Producer", "Counter", "Increment") + task_body("Consumer", "Counter", "Decrement"),
            task_body("Consumer", "Counter", "Decrement") + task_body("Producer", "Counter", "Increment"))
        for sources, callers in (
            (ENTRY, (("Producer", 1), ("Consumer", 2))),
            (swapped.change("body", "when Ready", "WhEn -- guard\n         rEaDy"),
             (("Consumer", 2), ("Producer", 1))),
        ):
            self.assert_inventory(sources, "Counter", 2, ("Increment", "Decrement"), callers, entry="Decrement")

    def test_entry_rejects_unbound_or_compound_barriers(self):
        for clause in ("", "when", "when Value", "when Missing", "when True", "when not Ready",
                       "when Ready or Ready", "when (Ready)", "when Counter.Ready"):
            with self.subTest(clause=clause):
                self.assert_rejected(ENTRY.change("body", "when Ready", clause))

    def test_entry_rejects_mismatched_headers_and_extra_call_paths(self):
        for unit, old, new in (
            ("specification", "entry Decrement;", "procedure Decrement;"),
            ("body", "entry Decrement when Ready is", "procedure Decrement is"),
            ("specification", "procedure Increment;", "entry Increment;"),
            ("body", "procedure Increment is", "entry Increment when Ready is"),
            ("body", "Counter.Increment;", "Counter.Decrement;"),
            ("body", "Counter.Decrement;", "Counter.Increment;"),
            ("body", "Counter.Increment;", "Counter.Increment; Counter.Decrement;"),
            ("body", "Ready := True;", "Decrement; Ready := True;"),
            ("body", "Ready := False;", "Counter.Increment;"),
            ("main", "null;", "Protected_Example.Counter.Decrement;"),
            ("body", "   task body Producer", "   procedure Relay is begin Counter.Decrement; end Relay;\n"
                                              "   task body Producer"),
        ):
            with self.subTest(unit=unit, replacement=new):
                self.assert_rejected(ENTRY.change(unit, old, new))

    def test_three_producer_topologies(self):
        for name, sources, operations, workers in (
            ("single", SINGLE, ("Increment",), (("Producer", 1),)),
            ("pair", PAIR, ("Increment", "Decrement"), (("Producer", 1), ("Consumer", 2))),
            ("shared", SHARED, ("Increment",), (("Producer", 1), ("Other", 1))),
        ):
            with self.subTest(case=name):
                self.assert_inventory(sources, "Counter", 1, operations, workers)

    def test_checkpoint_candidate(self):
        self.assert_inventory(CHECKPOINT, "Checkpoint", 4, ("Step_A", "Step_B"),
                              (("Worker_A", 1), ("Worker_B", 2)))

    def test_case_and_unit_local_eof_comments_preserve_offsets(self):
        sources = Sources(
            SINGLE.specification.replace("Producer", "pRoDuCeR") + "-- spec EOF",
            SINGLE.body.replace("Counter.Increment", "cOuNtEr.iNcReMeNt") + "-- body EOF",
            MAIN.replace("Main", "maIN").replace("Protected_Example", "protected_example") + "-- Main EOF",
        )
        self.assert_inventory(sources, "Counter", 1, ("Increment",), (("Producer", 1),))

    def test_ordinary_wrapper_rejected_in_each_package_unit(self):
        self.assert_rejected(SINGLE.change("specification", "   task Producer;",
                                           "   procedure Advance;\n   task Producer;"))
        self.assert_rejected(SINGLE.change("body", "   task body Producer is",
                                           "   procedure Advance is begin Counter.Increment; end Advance;\n"
                                           "   task body Producer is"))

    def test_two_getter_output_prefix_is_excluded_with_tasks(self):
        writer = INCREMENT.replace("         if Value < 100 then\n            Value := Value + 1;\n"
                                   "         end if;", "         Value := 1;")
        finite = getter_wrapper(counter_sources().change("body", INCREMENT, writer))
        concurrent = getter_wrapper(SINGLE.change("body", INCREMENT, writer))
        self.assertEqual(self.observe(finite, "finite"), ["FINITE TRUE", "MAIN ACQUISITION TRUE", "MAIN CALLS 3"])
        # The writer may run between the two reads if Main can enter the wrapper.
        self.assert_rejected(concurrent)
        self.assert_rejected(replace(concurrent, main=MAIN))

    def test_package_declaration_and_state_boundaries(self):
        for unit, anchor, replacement in (
            ("specification", "   protected Counter is",
             "   Limit : constant Integer := 100;\n   protected Counter is"),
            ("specification", FOOTER, "private\n   Hidden : Boolean := False;\n" + FOOTER),
            ("specification", "100 := 0;", "100 := 101;"),
            ("body", "   protected body", "   Hidden : Integer := 0;\n   protected body"),
            ("body", "   task body", "   Hidden : Integer := 0;\n   task body"),
        ):
            with self.subTest(unit=unit, replacement=replacement):
                self.assert_rejected(SINGLE.change(unit, anchor, replacement))

    def test_task_parts_must_follow_the_protected_parts(self):
        early = SINGLE.change("specification", "   task Producer;\n", "")
        self.assert_rejected(early.change("specification", "   protected Counter is",
                                          "   task Producer;\n   protected Counter is"))
        worker = task_body("Producer", "Counter", "Increment")
        early = SINGLE.change("body", worker, "")
        self.assert_rejected(early.change("body", "   protected body", worker + "   protected body"))

    def test_worker_statement_and_target_boundaries(self):
        for anchor, replacement in (
            ("   task body Producer is\n", "   task body Producer is\n      Local : Integer := 0;\n"),
            ("      end loop;", "         exit;\n      end loop;"),
            ("      end loop;", "      end loop;\n      null;"),
            ("Counter.Increment;", "Counter.Unknown;"),
            ("Counter.Increment;", "Other.Increment;"),
            ("Counter.Increment;", "Counter.Increment ();"),
        ):
            with self.subTest(replacement=replacement):
                self.assert_rejected(SINGLE.change("body", anchor, replacement))
        self.assert_rejected(with_getter(SINGLE).change("body", "Counter.Increment;", "Counter.Read;"))
        self.assert_rejected(PAIR.change("body", "Counter.Decrement;", "Counter.Increment;"))

    def test_exact_context_and_spark_pragma_in_every_unit(self):
        for unit in ("specification", "body", "main"):
            with self.subTest(unit=unit):
                self.assert_rejected(replace(SINGLE, **{unit: "with Silver_IO;\n" + getattr(SINGLE, unit)}))
                self.assert_rejected(SINGLE.change(unit, PRAGMA, ""))
        self.assert_rejected(SINGLE.change("main", "with Protected_Example;", "with Other;"))
        self.assert_rejected(SINGLE.change("main", "with Protected_Example;",
                                           "with Protected_Example;\nwith Protected_Example;"))

    def test_main_must_be_null_and_cannot_call_the_protected_object(self):
        for anchor, replacement in (
            ("procedure Main", "procedure Other"),
            ("   null;", "   null;\n   null;"),
            ("   null;", "   Protected_Example.Counter.Increment;"),
            ("begin\n   null;", "   Value : Integer := 0;\nbegin\n   null;"),
            ("begin\n   null;", "   procedure Run is begin Protected_Example.Counter.Increment; end Run;\n"
             "begin\n   Run;"),
        ):
            with self.subTest(replacement=replacement):
                self.assert_rejected(SINGLE.change("main", anchor, replacement))

    def test_worker_declaration_completion_and_token_boundaries(self):
        for unit, anchor, replacement in (
            ("specification", "   task Other;\n", ""),
            ("specification", "task Other;", "task pRoducer;"),
            ("specification", "task Other;", "taskOther;"),
            ("body", task_body("Other", "Counter", "Increment"), ""),
            ("body", "task body Other is", "task body Unknown is"),
            ("body", "task body Other is", "task body Producer is"),
            ("body", "task body Other is", "task bodyOther is"),
            ("body", "   end Other;", "   end Producer;"),
        ):
            with self.subTest(unit=unit, replacement=replacement):
                self.assert_rejected(SHARED.change(unit, anchor, replacement))

    def test_each_original_unit_owns_its_footer_and_eof(self):
        for unit, footer in (("specification", FOOTER), ("body", FOOTER), ("main", "end Main;\n")):
            with self.subTest(unit=unit):
                self.assert_rejected(SINGLE.change(unit, footer, "end Other;\n"))
                self.assert_rejected(SINGLE.change(unit, footer, footer + "null;\n"))
        # Move each split without changing the complete pool's bytes.
        self.assert_rejected(Sources(SINGLE.specification.removesuffix(FOOTER), FOOTER + SINGLE.body))
        self.assert_rejected(replace(SINGLE, body=SINGLE.body.removesuffix(FOOTER), main=FOOTER + MAIN))

    def test_finite_route_excludes_entry_headers(self):
        # With no task declarations or bodies, a procedure-shaped completion
        # could otherwise slip through the earlier finite analysis.
        plain = (counter_sources(decrement=True)
                 .change("specification", "   end Counter;", "      Ready : Boolean := True;\n   end Counter;")
                 .change("main", "   null;", "   Protected_Example.Counter.Decrement;"))
        wrapped = (plain.change("specification", FOOTER, "   procedure Step;\n" + FOOTER)
                   .change("body", FOOTER, "   procedure Step is begin Counter.Decrement; end Step;\n" + FOOTER)
                   .change("main", "Protected_Example.Counter.Decrement;", "Protected_Example.Step;"))
        for control in (plain, wrapped):
            self.assertEqual(self.observe(control, "finite")[0], "FINITE TRUE")
            for spec, body in ((True, True), (True, False), (False, True)):
                candidate = control
                if spec:
                    candidate = candidate.change("specification", "procedure Decrement;", "entry Decrement;")
                if body:
                    candidate = candidate.change("body", "procedure Decrement is", "entry Decrement when Ready is")
                with self.subTest(wrapper=control is wrapped, specification=spec, completion=body):
                    self.assertEqual(self.observe(candidate, "finite"), ["FINITE FALSE"])
                    self.assert_rejected(candidate)

    def test_finite_protected_call_remains_accepted_only_by_finite_analysis(self):
        finite = counter_sources().change("main", "   null;", "   Protected_Example.Counter.Increment;")
        self.assertEqual(self.observe(finite, "finite"), ["FINITE TRUE", "MAIN ACQUISITION TRUE", "MAIN CALLS 1"])
        self.assert_rejected(finite)
        self.assertEqual(self.observe(SINGLE, "finite"), ["FINITE FALSE"])


if __name__ == "__main__":
    unittest.main()
