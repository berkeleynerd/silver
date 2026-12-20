with SPARK.Big_Integers;
with Silver_Input_Reports;
with Silver_Static_Task_Reports;
with Silver_Names;
with Silver_Report_Observations;
with Silver_Report_Projection_Observations;
with Silver_Report_Observation_Windows;

package body Silver_Library_Reports with SPARK_Mode => On is
   use SPARK.Big_Integers;
   use type Procedure_Bindings.Parameter_Mode;
   use type Application_Metadata.Report_Scope;
   use type Application_Metadata.Packages.Routine_Kind;
   use type Application_Metadata.Packages.Name_Span;
   use type Application_Metadata.Ceiling_Assessment;
   package Names renames Silver_Names;
   package Reader renames Silver_Input_Reports;
   package Task_Reports renames Silver_Static_Task_Reports;
   use type Task_Reports.Owner;
   use type Task_Reports.Action_Effects;
   use type Names.Operation_Kind;
   package Packages renames Application_Metadata.Packages;
   package Observations renames Silver_Report_Observations;
   use type Observations.Nesting;
   use type Observations.Member;
   type Audit_Kind is
     (IO_Body, Libc_Interface, Argument_Body, Argv_Interface, Reader_Body, Input_Libc_Interface,
      Static_Main, Static_Eliminated, Argument_Main, Argument_Eliminated,
      Assigned_Main, Assigned_Eliminated, Selected_Main, Selected_Eliminated,
      Input_Eliminated, Read_Only_Main, Reply_Only_Main, Read_Reply_Main);
   subtype Application_Audit is Audit_Kind range Static_Main .. Read_Reply_Main;
   subtype Input_Audit is Audit_Kind range Input_Eliminated .. Read_Reply_Main;

   --  GNATprove can omit either callee after static elimination. Check a
   --  single retained set consistently across the entity map and claims.
   function Read_Retained (Kind : Audit_Kind) return Boolean is
     (Kind in Read_Only_Main | Read_Reply_Main);
   function Reply_Retained (Kind : Audit_Kind) return Boolean is
     (Kind in Reply_Only_Main | Read_Reply_Main);

   function Input_Context
     (Kind : Application_Kind; Functions : Function_Metadata; Procedures : Procedure_Metadata;
      Context : Application_Context) return Boolean is
     (Kind = Assigned_Output and then not Context.Enabled
      and then Context.Scope = Application_Metadata.Main_Report and then Context.IO_Loaded
      and then Context.Workers.Count = 0 and then Functions.Count = 0 and then Procedures.Count = 0
      and then Context.Protected_Object = Packages.No_Name
      and then (for all Op in Names.Operation_Kind =>
        Context.Direct_Uses (Op) = Context.Owner_Direct_Uses (Op)
        and then (if Op /= Names.Output_Call then not Context.Direct_Uses (Op))));

   function Audit_Of (Kind : Application_Kind; Eliminated : Boolean) return Application_Audit is
     (case Kind is
        when Static_Output => (if Eliminated then Static_Eliminated else Static_Main),
        when Argument_Output => (if Eliminated then Argument_Eliminated else Argument_Main),
        when Assigned_Output => (if Eliminated then Assigned_Eliminated else Assigned_Main),
        when Selected_Output => (if Eliminated then Selected_Eliminated else Selected_Main));

   function Audit_Of (Kind : Report_Kind) return Audit_Kind is
     (case Kind is
        when Library_Body => IO_Body,
        when Imported_Interface => Libc_Interface,
        when Arguments_Body => Argument_Body,
        when Runtime_Interface => Argv_Interface,
        when Input_Body => Reader_Body,
        when Input_Interface => Input_Libc_Interface);

   Atom_Silver_IO_Input : constant String := "Silver_IO.Input";
   Atom_Silver_IO_Input_Read_Line : constant String := "Silver_IO.Input.Read_Line";
   Atom_Silver_Input_Libc : constant String := "Silver_Input_Libc";
   Atom_Silver_Input_Libc_Read_Byte : constant String := "Silver_Input_Libc.Read_Byte";
   Atom_silver_io_input_ads : constant String := "silver_io-input.ads";
   Read_Line_Name : constant String := "Read_Line";
   Atom_silver_input_libc_ads : constant String := "silver_input_libc.ads";
   Atom_Empty : constant String := "";
   Name_Separator : constant String := ".";
   Initialization_Prefix : constant String := """initialization of \""";
   Initialization_Suffix : constant String := "\"" has no effect""";
   Atom_imprecise_image : constant String := "imprecise-image";
   Atom_image_message : constant String := "references to the \""Image\"" attribute are handled in an imprecise way, so nothing will be known about the evaluation of the attribute reference apart from a bound on its length [imprecise-image]";
   Atom_image_message_lower : constant String := "references to the \""image\"" attribute are handled in an imprecise way, so nothing will be known about the evaluation of the attribute reference apart from a bound on its length [imprecise-image]";
   Atom_image_message_upper : constant String := "references to the \""IMAGE\"" attribute are handled in an imprecise way, so nothing will be known about the evaluation of the attribute reference apart from a bound on its length [imprecise-image]";
   Atom_array_initialization : constant String := "array-initialization";
   Atom_operator_reassociation : constant String := "operator-reassociation";
   Atom_operator_reassociation_message : constant String :=
     "possible reassociation due to missing parentheses [operator-reassociation]";
   Atom_array_initialization_message : constant String := "initialization of an array in FOR loop is handled imprecisely [array-initialization]";
   Atom_unknown : constant String := "unknown";
   Unused_Formal_Prefix : constant String := """unused variable \""";
   Unused_Formal_Suffix : constant String := "\""""";
   Procedure_Output_Prefix : constant String := """\""";
   Procedure_Output_Middle : constant String := "\"" is set by \""";
   Procedure_Output_Suffix : constant String := "\"" but not used after the call""";
   Atom_UNUSED_VARIABLE : constant String := "UNUSED_VARIABLE";
   Atom_INOUT_ONLY_READ : constant String := "INOUT_ONLY_READ";
   Atom_UNUSED_INITIAL_VALUE : constant String := "UNUSED_INITIAL_VALUE";
   Atom_INEFFECTIVE : constant String := "INEFFECTIVE";
   Atom_DEAD_CODE : constant String := "DEAD_CODE";
   Atom_statement_no_effect : constant String := "statement has no effect";
   Atom_statement_unreachable : constant String := "this statement is never reached";
   Atom_warning : constant String := "warning";
   Atom_unused_assignment : constant String := "unused assignment";
   Put_Name : constant String := "Put";
   Put_Line_Name : constant String := "Put_Line";
   Atom_CLAIM_AORTE : constant String := "CLAIM_AORTE";
   Atom_CLAIM_EFFECTS : constant String := "CLAIM_EFFECTS";
   Atom_CLAIM_POST : constant String := "CLAIM_POST";
   Atom_PROGRESS_PROOF : constant String := "PROGRESS_PROOF";
   Atom_STOP_REASON_NONE : constant String := "STOP_REASON_NONE";
   Atom_Silver_Arguments : constant String := "Silver_Arguments";
   Atom_Silver_Arguments_First_Or_Default : constant String := "Silver_Arguments.First_Or_Default";
   Atom_Silver_Arguments_Input_Is_Valid : constant String := "Silver_Arguments.Input_Is_Valid";
   Atom_Silver_Arguments_Is_Message : constant String := "Silver_Arguments.Is_Message";
   Atom_Silver_Arguments_Reject : constant String := "Silver_Arguments.Reject";
   Atom_Time_Add : constant String := "Ada.Real_Time.\""+\""";
   Atom_Time_Subtract : constant String := "Ada.Real_Time.\""-\""";
   Atom_Time_Clock : constant String := "Ada.Real_Time.Clock";
   Atom_Time_Milliseconds : constant String := "Ada.Real_Time.Milliseconds";
   Atom_Time_Seconds : constant String := "Ada.Real_Time.Seconds";
   Atom_Time_Range : constant String := "range check proved";
   Atom_Silver_IO : constant String := "Silver_IO";
   Atom_Silver_IO_Put_Line : constant String := "Silver_IO.Put_Line";
   Atom_Silver_IO_Put : constant String := "Silver_IO.Put";
   Atom_Silver_Output_Libc : constant String := "Silver_Output_Libc";
   Atom_Silver_Output_Libc_Flush : constant String := "Silver_Output_Libc.Flush";
   Atom_Silver_Output_Libc_Put_Byte : constant String := "Silver_Output_Libc.Put_Byte";
   Atom_Silver_Output_Libc_Set_Exit_Status : constant String := "Silver_Output_Libc.Set_Exit_Status";
   Atom_Silver_Runtime : constant String := "Silver_Runtime";
   Atom_Silver_Runtime_Argument : constant String := "Silver_Runtime.Argument";
   Atom_Silver_Runtime_Argument_Count : constant String := "Silver_Runtime.Argument_Count";
   Atom_Silver_Runtime_Set_Exit_Status : constant String := "Silver_Runtime.Set_Exit_Status";
   Atom_VC_POSTCONDITION : constant String := "VC_POSTCONDITION";
   Atom_VC_RANGE_CHECK : constant String := "VC_RANGE_CHECK";
   Atom_VC_LENGTH_CHECK : constant String := "VC_LENGTH_CHECK";
   Atom_VC_OVERFLOW_CHECK : constant String := "VC_OVERFLOW_CHECK";
   Atom_VC_DIVISION_CHECK : constant String := "VC_DIVISION_CHECK";
   Atom_VC_INDEX_CHECK : constant String := "VC_INDEX_CHECK";
   Atom_all : constant String := "all";
   Atom_info : constant String := "info";
   Atom_VC_Ceiling : constant String := "VC_CEILING_PRIORITY_PROTOCOL";
   Atom_VC_Task_Termination : constant String := "VC_TASK_TERMINATION";
   Atom_Nontermination : constant String := "nontermination of task proved";
   Atom_UNINITIALIZED : constant String := "UNINITIALIZED";
   Atom_SUBPROGRAM_TERMINATION : constant String := "SUBPROGRAM_TERMINATION";
   Atom_main_adb : constant String := "main.adb";
   Atom_prover : constant String := "prover";
   Atom_silver_arguments_adb : constant String := "silver_arguments.adb";
   Atom_silver_arguments_ads : constant String := "silver_arguments.ads";
   Atom_silver_io_adb : constant String := "silver_io.adb";
   Atom_silver_io_ads : constant String := "silver_io.ads";
   Atom_silver_output_libc_ads : constant String := "silver_output_libc.ads";
   Atom_silver_runtime_ads : constant String := "silver_runtime.ads";
   Atom_spec : constant String := "spec";
   Atom_trivial : constant String := "trivial";

   --  Named byte strings give the specification and executable calls identical
   --  immutable key values, avoiding fresh array representations in proofs.
   JSON_check_tree : constant String := "check_tree";
   JSON_unproved_status : constant String := "unproved_status";
   JSON_status : constant String := "status";
   JSON_sloc : constant String := "sloc";
   JSON_file : constant String := "file";
   JSON_name : constant String := "name";
   JSON_predicate : constant String := "predicate";
   JSON_arg : constant String := "arg";
   JSON_rule : constant String := "rule";
   JSON_message : constant String := "message";
   JSON_text : constant String := "text";
   JSON_entity : constant String := "entity";
   JSON_how_proved : constant String := "how_proved";
   JSON_severity : constant String := "severity";
   JSON_line : constant String := "line";
   JSON_col : constant String := "col";
   JSON_check_file : constant String := "check_file";
   JSON_check_line : constant String := "check_line";
   JSON_check_col : constant String := "check_col";
   JSON_column : constant String := "column";
   JSON_justification : constant String := "justification";
   JSON_justified : constant String := "justified";
   JSON_suppressed : constant String := "suppressed";
   JSON_annot_kind : constant String := "annot_kind";
   JSON_justif_msg : constant String := "justif_msg";
   JSON_claim : constant String := "claim";
   JSON_assumptions : constant String := "assumptions";
   JSON_entities : constant String := "entities";
   JSON_progress : constant String := "progress";
   JSON_stop_reason : constant String := "stop_reason";
   JSON_skip_flow_proof : constant String := "skip_flow_proof";
   JSON_skip_proof : constant String := "skip_proof";
   JSON_pragma_assume : constant String := "pragma_assume";
   JSON_warn_error : constant String := "warn_error";
   JSON_spark : constant String := "spark";
   JSON_flow : constant String := "flow";
   JSON_proof : constant String := "proof";

   subtype Offset is Natural range 0 .. Max_Report_Length + 1;
   type Span is record
      First : Offset := 0;
      Last : Offset := 0;
   end record;
   Missing : constant Span := (0, 0);
   Malformed : constant Span := (0, 1);

   function Valid (Text : String; Item : Span) return Boolean is
     (Item.First >= 1 and then Item.First <= Item.Last
      and then Item.Last <= Text'Length);

   function Space (C : Character) return Boolean is
     (C = ' ' or else C = Character'Val (9)
      or else C = Character'Val (10) or else C = Character'Val (13));

   --  Mathematical byte traversal. Static ghost definitions are erased at
   --  run time. The executable loops below refine these terminating recursive
   --  equations; report policy is specified separately from loop state.
   function Space_End (Text : String; Position : Offset) return Offset
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Position in 1 .. Text'Length + 1,
       Post => Space_End'Result in Position .. Text'Length + 1,
       Subprogram_Variant => (Decreases => (Text'Length + 1) - Position);

   function Space_End (Text : String; Position : Offset) return Offset is
     (if Position > Text'Length or else not Space (Text (Position))
      then Position else Space_End (Text, Position + 1));

   type Nesting is array (Positive range 1 .. 64) of Character;
   Empty_Nesting : constant Nesting := (others => ' ');
   subtype Nesting_Level is Natural range 0 .. 64;
   --  A fixed-size stack update is a shared data constructor, with its exact
   --  component semantics proved independently of the scanner transition.
   function Pushed (Stack : Nesting; Level : Positive; C : Character) return Nesting
     with Global => null, Pre => Level <= 64,
       Post => (Static => (for all I in Stack'Range =>
         Pushed'Result (I) = (if I = Level then C else Stack (I))))
   is
   begin
      return (Stack with delta Level => C);
   end Pushed;

   function Value_From
     (Text : String; Start, Position : Offset; Openers : Nesting;
      Level : Nesting_Level; Quoted, Escaped, Container : Boolean) return Offset
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Start in 1 .. Text'Length + 1
         and then Position in Start .. Text'Length + 1,
       Post => Value_From'Result = 0 or else
         Value_From'Result in Start .. Text'Length,
       Subprogram_Variant => (Decreases => (Text'Length + 1) - Position);

   function Value_From
     (Text : String; Start, Position : Offset; Openers : Nesting;
      Level : Nesting_Level; Quoted, Escaped, Container : Boolean) return Offset is
     (if Position > Text'Length then 0
      elsif Quoted then
        (if Escaped then
           Value_From (Text, Start, Position + 1, Openers, Level, True, False, Container)
         elsif Text (Position) = '\' then
           Value_From (Text, Start, Position + 1, Openers, Level, True, True, Container)
         elsif Text (Position) = '"' then
           (if not Container then Position
            else Value_From (Text, Start, Position + 1, Openers, Level, False, False, Container))
         else Value_From (Text, Start, Position + 1, Openers, Level, True, False, Container))
      elsif Text (Position) = '"' then
        Value_From (Text, Start, Position + 1, Openers, Level, True, Escaped, Container)
      elsif Text (Position) = '{' or else Text (Position) = '[' then
        (if Level = 64 then 0
         else Value_From (Text, Start, Position + 1,
                          Pushed (Openers, Level + 1, Text (Position)),
                          Level + 1, False, Escaped, Container))
      elsif Text (Position) = '}' or else Text (Position) = ']' then
        (if Level = 0 then
           (if Position > Start and then not Container then Position - 1 else 0)
         elsif (Text (Position) = '}' and then Openers (Level) /= '{')
           or else (Text (Position) = ']' and then Openers (Level) /= '[')
         then 0
         elsif Level = 1 then Position
         else Value_From (Text, Start, Position + 1, Openers, Level - 1,
                          False, Escaped, Container))
      elsif not Container and then
        (Text (Position) = ',' or else Space (Text (Position)))
      then (if Position > Start then Position - 1 else 0)
      else Value_From (Text, Start, Position + 1, Openers, Level, False, Escaped, Container));

   function Value_Spec (Text : String; Start : Offset) return Offset
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Start in 1 .. Text'Length + 1,
       Post => Value_Spec'Result = 0 or else
         Value_Spec'Result in Start .. Text'Length;

   function Value_Spec (Text : String; Start : Offset) return Offset is
     (Value_From (Text, Start, Start, Empty_Nesting, 0, False, False,
       Start <= Text'Length and then (Text (Start) = '{' or else Text (Start) = '[')));

   --  Bounded / unbounded observation correspondence. The uncapped equations
   --  are independently byte-derived; these lemmas identify their results on
   --  each finite String with the exact scanner used by the auditor.
   function Observation_Nesting (Stack : Nesting) return Observations.Nesting is
     (Observations.Nesting (Stack)) with Ghost => Static;

   procedure Observation_Push (Stack : Nesting; Level : Positive; C : Character)
     with Ghost => Static, Global => null, Pre => Level <= 64,
       Post => Observation_Nesting (Pushed (Stack, Level, C)) =
         Observations.Pushed (Observation_Nesting (Stack), Level, C)
   is
      use type Observations.Nesting;
   begin
      pragma Assert (for all I in Stack'Range =>
        Observation_Nesting (Pushed (Stack, Level, C)) (I) =
          Observations.Pushed (Observation_Nesting (Stack), Level, C) (I));
   end Observation_Push;

   procedure Space_End_Observation (Text : String; Position : Offset)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Position in 1 .. Text'Length + 1,
       Post => Observations.Space_End
         (Observations.From_String (Text), To_Big_Integer (Position)) =
           To_Big_Integer (Space_End (Text, Position)),
       Subprogram_Variant => (Decreases => (Text'Length + 1) - Position)
   is
   begin
      if Position <= Text'Length then
         pragma Assert (Observations.Bytes.Get
           (Observations.From_String (Text), To_Big_Integer (Position)) = Text (Position));
         if Space (Text (Position)) then
            Space_End_Observation (Text, Position + 1);
         end if;
      end if;
   end Space_End_Observation;

   procedure Value_From_Observation
     (Text : String; Start, Position : Offset; Openers : Nesting;
      Raw_Openers : Observations.Nesting;
      Level : Nesting_Level; Quoted, Escaped, Container : Boolean)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Start in 1 .. Text'Length + 1
         and then Position in Start .. Text'Length + 1
         and then Raw_Openers = Observation_Nesting (Openers),
       Post => Observations.Value_From
         (Observations.From_String (Text), To_Big_Integer (Start),
          To_Big_Integer (Position), Raw_Openers,
          Level, Quoted, Escaped, Container) =
         To_Big_Integer (Value_From
           (Text, Start, Position, Openers, Level, Quoted, Escaped, Container)),
       Subprogram_Variant => (Decreases => (Text'Length + 1) - Position)
   is
   begin
      if Position > Text'Length then
         return;
      end if;
      pragma Assert (Observations.Bytes.Get
        (Observations.From_String (Text), To_Big_Integer (Position)) = Text (Position));
      if Quoted then
         if Escaped then
            Value_From_Observation
              (Text, Start, Position + 1, Openers, Raw_Openers, Level, True, False, Container);
         elsif Text (Position) = '\' then
            Value_From_Observation
              (Text, Start, Position + 1, Openers, Raw_Openers, Level, True, True, Container);
         elsif Text (Position) = '"' then
            if Container then
               Value_From_Observation
                 (Text, Start, Position + 1, Openers, Raw_Openers, Level, False, False, Container);
            end if;
         else
            Value_From_Observation
              (Text, Start, Position + 1, Openers, Raw_Openers, Level, True, False, Container);
         end if;
      elsif Text (Position) = '"' then
         Value_From_Observation
           (Text, Start, Position + 1, Openers, Raw_Openers, Level, True, Escaped, Container);
      elsif Text (Position) in '{' | '[' then
         if Level < 64 then
            Observation_Push (Openers, Level + 1, Text (Position));
            Value_From_Observation
              (Text, Start, Position + 1, Pushed (Openers, Level + 1, Text (Position)),
               Observations.Pushed (Raw_Openers, Level + 1, Text (Position)), Level + 1, False, Escaped, Container);
         end if;
      elsif Text (Position) in '}' | ']' then
         if Level > 1
           and then not ((Text (Position) = '}' and then Openers (Level) /= '{')
             or else (Text (Position) = ']' and then Openers (Level) /= '['))
         then
            Value_From_Observation
              (Text, Start, Position + 1, Openers, Raw_Openers, Level - 1, False, Escaped, Container);
         end if;
      elsif not Container and then (Text (Position) = ',' or else Space (Text (Position))) then
         null;
      else
         Value_From_Observation
           (Text, Start, Position + 1, Openers, Raw_Openers, Level, False, Escaped, Container);
      end if;
   end Value_From_Observation;

   procedure Value_Spec_Observation (Text : String; Start : Offset)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Start in 1 .. Text'Length + 1,
       Post => Observations.Value_Spec
         (Observations.From_String (Text), To_Big_Integer (Start)) =
           To_Big_Integer (Value_Spec (Text, Start))
   is
   begin
      if Start <= Text'Length then
         pragma Assert (Observations.Bytes.Get
           (Observations.From_String (Text), To_Big_Integer (Start)) = Text (Start));
      end if;
      Value_From_Observation
        (Text, Start, Start, Empty_Nesting, Observations.Empty_Nesting, 0, False, False,
         Start <= Text'Length and then Text (Start) in '{' | '[');
   end Value_Spec_Observation;

   procedure Skip_Space (Text : String; Position : in out Offset)
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
       and then Position in 1 .. Text'Length + 1,
          Post => (Static => Position = Space_End (Text, Position'Old))
   is
   begin
      while Position <= Text'Length and then Space (Text (Position)) loop
         pragma Loop_Invariant (Position in Position'Loop_Entry .. Text'Length + 1);
         pragma Loop_Invariant
           (Static => Space_End (Text, Position'Loop_Entry) = Space_End (Text, Position));
         pragma Loop_Variant (Increases => Position);
         Position := Position + 1;
      end loop;
   end Skip_Space;

   --  Locate one value without executable recursion. Quoted strings and their
   --  escapes do not affect container nesting. GNATprove's objects/arrays fit
   --  comfortably within this explicit bound; excess nesting is rejected.
   function Value_End (Text : String; Start : Offset) return Offset
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
       and then Start in 1 .. Text'Length + 1,
          Post => (Static => Value_End'Result = Value_Spec (Text, Start))
   is
      Stack : Nesting := Empty_Nesting;
      Depth : Nesting_Level := 0;
      Quoted : Boolean := False;
      Escaped : Boolean := False;
      Container : constant Boolean := Start <= Text'Length
        and then (Text (Start) = '{' or else Text (Start) = '[');
   begin
      if Start > Text'Length then
         return 0;
      end if;
      for I in Start .. Text'Length loop
         pragma Loop_Invariant
           (Static => Value_Spec (Text, Start) =
             Value_From (Text, Start, I, Stack, Depth, Quoted, Escaped, Container));
         if Quoted then
            if Escaped then
               pragma Assert
                 (Static => Value_Spec (Text, Start) =
                   Value_From (Text, Start, I + 1, Stack, Depth, True, False, Container));
               Escaped := False;
            elsif Text (I) = '\' then
               pragma Assert
                 (Static => Value_Spec (Text, Start) =
                   Value_From (Text, Start, I + 1, Stack, Depth, True, True, Container));
               Escaped := True;
            elsif Text (I) = '"' then
               Quoted := False;
               if not Container then
                  return I;
               end if;
               pragma Assert
                 (Static => Value_Spec (Text, Start) =
                   Value_From (Text, Start, I + 1, Stack, Depth, False, False, Container));
            else
               pragma Assert
                 (Static => Value_Spec (Text, Start) =
                   Value_From (Text, Start, I + 1, Stack, Depth, True, False, Container));
            end if;
         elsif Text (I) = '"' then
               pragma Assert
                 (Static => Value_Spec (Text, Start) =
                   Value_From (Text, Start, I + 1, Stack, Depth, True, Escaped, Container));
            Quoted := True;
         elsif Text (I) = '{' or else Text (I) = '[' then
            if Depth = 64 then
               return 0;
            end if;
               pragma Assert
                 (Static => Value_Spec (Text, Start) =
                   Value_From (Text, Start, I + 1, Pushed (Stack, Depth + 1, Text (I)),
                     Depth + 1, False, Escaped, Container));
            Depth := Depth + 1;
            Stack := Pushed (Stack, Depth, Text (I));
         elsif Text (I) = '}' or else Text (I) = ']' then
            if Depth = 0 then
               if I > Start and then not Container then
                  return I - 1;
               end if;
               return 0;
            end if;
            if (Text (I) = '}' and then Stack (Depth) /= '{')
              or else (Text (I) = ']' and then Stack (Depth) /= '[')
            then
               return 0;
            end if;
            if Depth > 1 then
               pragma Assert
                 (Static => Value_Spec (Text, Start) =
                   Value_From (Text, Start, I + 1, Stack, Depth - 1, False, Escaped, Container));
            end if;
            Depth := Depth - 1;
            if Depth = 0 then
               return I;
            end if;
         elsif not Container and then (Text (I) = ',' or else Space (Text (I))) then
            if I > Start then
               return I - 1;
            end if;
            return 0;
         else
               pragma Assert
                 (Static => Value_Spec (Text, Start) =
                   Value_From (Text, Start, I + 1, Stack, Depth, False, Escaped, Container));
         end if;
         pragma Assert
           (Static => Value_Spec (Text, Start) =
             Value_From (Text, Start, I + 1, Stack, Depth, Quoted, Escaped, Container));
      end loop;
      return 0;
   end Value_End;

   function String_Equal (Text : String; Item : Span; Expected : String)
     return Boolean
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function String_Equal (Text : String; Item : Span; Expected : String)
     return Boolean is
     (Valid (Text, Item) and then Item.Last - Item.First >= 1
      and then Text (Item.First) = '"' and then Text (Item.Last) = '"'
      and then Text (Item.First + 1 .. Item.Last - 1) = Expected);

   --  The pinned producer follows the defining unit's casing when rendering
   --  this attribute name. Only these three complete messages are emitted.
   function Image_Message (Text : String; Item : Span) return Boolean
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function Image_Message (Text : String; Item : Span) return Boolean is
     (String_Equal (Text, Item, Atom_image_message)
      or else String_Equal (Text, Item, Atom_image_message_lower)
      or else String_Equal (Text, Item, Atom_image_message_upper));

   type Member_State is (Broken, Finished, Present);
   type Member is record
      State : Member_State := Broken;
      Key : Span := Missing;
      Value : Span := Missing;
      Next : Offset := 0;
   end record;
   Bad_Member : constant Member := (Broken, Missing, Missing, 0);
   End_Member : constant Member := (Finished, Missing, Missing, 0);

   --  One immediate object member, specified by byte positions. The suffix
   --  position is after its separating comma, or at the closing brace.
   function Member_Spec (Text : String; Object : Span; Position : Offset)
     return Member
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Valid (Text, Object)
         and then Position in Object.First + 1 .. Text'Length + 1,
       Post => (if Member_Spec'Result.State = Present then
         Valid (Text, Member_Spec'Result.Key)
         and then Valid (Text, Member_Spec'Result.Value)
         and then Member_Spec'Result.Next in Position + 1 .. Object.Last);

   function Member_Spec (Text : String; Object : Span; Position : Offset)
     return Member is
     (declare P : constant Offset := Space_End (Text, Position);
      begin
        (if P = Object.Last then End_Member
         elsif P >= Object.Last or else Text (P) /= '"' then Bad_Member
         else
           (declare K : constant Offset := Value_Spec (Text, P);
            begin
              (if K = 0 or else K >= Object.Last then Bad_Member
               else
                 (declare C : constant Offset := Space_End (Text, K + 1);
                  begin
                    (if C >= Object.Last or else Text (C) /= ':' then Bad_Member
                     else
                       (declare V : constant Offset := Space_End (Text, C + 1);
                                L : constant Offset := Value_Spec (Text, V);
                        begin
                          (if L = 0 or else L >= Object.Last then Bad_Member
                           else
                             (declare T : constant Offset := Space_End (Text, L + 1);
                              begin
                                (if T = Object.Last then (Present, (P, K), (V, L), T)
                                 elsif T >= Object.Last or else Text (T) /= ',' then Bad_Member
                                 else
                                   (declare N : constant Offset := Space_End (Text, T + 1);
                                    begin
                                      (if N >= Object.Last then Bad_Member
                                       else (Present, (P, K), (V, L), N)))))))))))));

   function Observation_Span (Item : Span) return Observations.Span is
     ((First => To_Big_Integer (Item.First), Last => To_Big_Integer (Item.Last)))
     with Ghost => Static;

   function Observation_Member (Item : Member) return Observations.Member is
     ((State => (case Item.State is
          when Broken => Observations.Broken,
          when Finished => Observations.Finished,
          when Present => Observations.Present),
       Key => Observation_Span (Item.Key), Value => Observation_Span (Item.Value),
       Next => To_Big_Integer (Item.Next))) with Ghost => Static;

   procedure Member_Observation (Text : String; Object : Span; Position : Offset)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Valid (Text, Object)
         and then Position in Object.First + 1 .. Text'Length + 1,
       Post => Observations.Member_Spec
         (Observations.From_String (Text), Observation_Span (Object),
          To_Big_Integer (Position)) = Observation_Member (Member_Spec (Text, Object, Position))
   is
      P : constant Offset := Space_End (Text, Position);
      K, C, V, L, T : Offset;
      Raw : constant Observations.Member := Observations.Member_Spec
        (Observations.From_String (Text), Observation_Span (Object), To_Big_Integer (Position));
      Bounded : constant Member := Member_Spec (Text, Object, Position);
   begin
      Space_End_Observation (Text, Position);
      if P < Object.Last then
         pragma Assert (Observations.Bytes.Get
           (Observations.From_String (Text), To_Big_Integer (P)) = Text (P));
      end if;
      if P >= Object.Last or else Text (P) /= '"' then
         pragma Assert (Raw = Observation_Member (Bounded));
         return;
      end if;
      Value_Spec_Observation (Text, P);
      K := Value_Spec (Text, P);
      if K = 0 or else K >= Object.Last then
         pragma Assert (Raw = Observation_Member (Bounded));
         return;
      end if;
      Space_End_Observation (Text, K + 1);
      C := Space_End (Text, K + 1);
      if C < Object.Last then
         pragma Assert (Observations.Bytes.Get
           (Observations.From_String (Text), To_Big_Integer (C)) = Text (C));
      end if;
      if C >= Object.Last or else Text (C) /= ':' then
         pragma Assert (Raw = Observation_Member (Bounded));
         return;
      end if;
      Space_End_Observation (Text, C + 1);
      V := Space_End (Text, C + 1);
      Value_Spec_Observation (Text, V);
      L := Value_Spec (Text, V);
      if L = 0 or else L >= Object.Last then
         pragma Assert (Raw = Observation_Member (Bounded));
         return;
      end if;
      Space_End_Observation (Text, L + 1);
      T := Space_End (Text, L + 1);
      if T < Object.Last then
         pragma Assert (Observations.Bytes.Get
           (Observations.From_String (Text), To_Big_Integer (T)) = Text (T));
      end if;
      if T >= Object.Last or else Text (T) /= ',' then
         pragma Assert (Raw = Observation_Member (Bounded));
         return;
      end if;
      Space_End_Observation (Text, T + 1);
      declare
         N : constant Offset := Space_End (Text, T + 1);
      begin
         if N >= Object.Last then
            pragma Assert (Bounded = Bad_Member);
            pragma Assert (Raw = Observations.Bad_Member);
         else
            pragma Assert (Bounded = (Present, (P, K), (V, L), N));
            pragma Assert (Raw = (Observations.Present,
              Observation_Span ((P, K)), Observation_Span ((V, L)), To_Big_Integer (N)));
         end if;
      end;
      pragma Assert (Raw = Observation_Member (Bounded));
   end Member_Observation;

   function Read_Member (Text : String; Object : Span; Position : Offset)
     return Member
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
       and then Valid (Text, Object)
       and then Position in Object.First + 1 .. Text'Length + 1,
       Post => (Static => Read_Member'Result = Member_Spec (Text, Object, Position))
   is
      P : Offset := Position;
      K, V, L, T : Offset;
   begin
      Skip_Space (Text, P);
      if P = Object.Last then return End_Member; end if;
      if P >= Object.Last or else Text (P) /= '"' then return Bad_Member; end if;
      K := Value_End (Text, P);
      if K = 0 or else K >= Object.Last then return Bad_Member; end if;
      V := K + 1;
      Skip_Space (Text, V);
      if V >= Object.Last or else Text (V) /= ':' then return Bad_Member; end if;
      V := V + 1;
      Skip_Space (Text, V);
      L := Value_End (Text, V);
      if L = 0 or else L >= Object.Last then return Bad_Member; end if;
      T := L + 1;
      Skip_Space (Text, T);
      if T = Object.Last then return (Present, (P, K), (V, L), T); end if;
      if T >= Object.Last or else Text (T) /= ',' then return Bad_Member; end if;
      T := T + 1;
      Skip_Space (Text, T);
      if T >= Object.Last then return Bad_Member; end if;
      return (Present, (P, K), (V, L), T);
   end Read_Member;

   function Item_Spec (Text : String; Items : Span; Position : Offset)
     return Member
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Valid (Text, Items)
         and then Position in Items.First + 1 .. Text'Length + 1,
       Post => (if Item_Spec'Result.State = Present then
         Valid (Text, Item_Spec'Result.Value)
         and then Item_Spec'Result.Next in Position + 1 .. Items.Last);

   function Item_Spec (Text : String; Items : Span; Position : Offset)
     return Member is
     (declare P : constant Offset := Space_End (Text, Position);
      begin
        (if P = Items.Last then End_Member
         elsif P >= Items.Last or else Text (P) /= '{' then Bad_Member
         else
           (declare L : constant Offset := Value_Spec (Text, P);
            begin
              (if L = 0 or else L >= Items.Last then Bad_Member
               else
                 (declare T : constant Offset := Space_End (Text, L + 1);
                  begin
                    (if T = Items.Last then (Present, Missing, (P, L), T)
                     elsif T >= Items.Last or else Text (T) /= ',' then Bad_Member
                     else
                       (declare N : constant Offset := Space_End (Text, T + 1);
                        begin
                          (if N >= Items.Last then Bad_Member
                           else (Present, Missing, (P, L), N)))))))));

   procedure Item_Observation (Text : String; Items : Span; Position : Offset)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Valid (Text, Items)
         and then Position in Items.First + 1 .. Text'Length + 1,
       Post => Observations.Item_Spec
         (Observations.From_String (Text), Observation_Span (Items),
          To_Big_Integer (Position)) = Observation_Member (Item_Spec (Text, Items, Position))
   is
      P : constant Offset := Space_End (Text, Position);
      L, T : Offset;
   begin
      Space_End_Observation (Text, Position);
      if P >= Items.Last or else Text (P) /= '{' then return; end if;
      Value_Spec_Observation (Text, P);
      L := Value_Spec (Text, P);
      if L = 0 or else L >= Items.Last then return; end if;
      Space_End_Observation (Text, L + 1);
      T := Space_End (Text, L + 1);
      if T >= Items.Last or else Text (T) /= ',' then return; end if;
      Space_End_Observation (Text, T + 1);
   end Item_Observation;

   function Read_Item (Text : String; Items : Span; Position : Offset)
     return Member
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
       and then Valid (Text, Items)
       and then Position in Items.First + 1 .. Text'Length + 1,
       Post => (Static => Read_Item'Result = Item_Spec (Text, Items, Position))
   is
      P : Offset := Position;
      L, T : Offset;
   begin
      Skip_Space (Text, P);
      if P = Items.Last then return End_Member; end if;
      if P >= Items.Last or else Text (P) /= '{' then return Bad_Member; end if;
      L := Value_End (Text, P);
      if L = 0 or else L >= Items.Last then return Bad_Member; end if;
      T := L + 1;
      Skip_Space (Text, T);
      if T = Items.Last then return (Present, Missing, (P, L), T); end if;
      if T >= Items.Last or else Text (T) /= ',' then return Bad_Member; end if;
      T := T + 1;
      Skip_Space (Text, T);
      if T >= Items.Last then return Bad_Member; end if;
      return (Present, Missing, (P, L), T);
   end Read_Item;

   function Merge_Field (Left, Right : Span) return Span is
     (if Left = Malformed or else Right = Malformed then Malformed
      elsif Left = Missing then Right
      elsif Right = Missing then Left else Malformed);

   function Field_From (Text : String; Object : Span; Name : String; Position : Offset)
     return Span
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Valid (Text, Object)
         and then Position in Object.First + 1 .. Text'Length + 1,
       Post => Field_From'Result = Missing or else Field_From'Result = Malformed
         or else Valid (Text, Field_From'Result),
       Subprogram_Variant => (Decreases => (Text'Length + 1) - Position);

   function Field_From (Text : String; Object : Span; Name : String; Position : Offset)
     return Span is
     (declare M : constant Member := Member_Spec (Text, Object, Position);
      begin
        (case M.State is
           when Broken => Malformed,
           when Finished => Missing,
           when Present => Merge_Field
             ((if String_Equal (Text, M.Key, Name) then M.Value else Missing),
              Field_From (Text, Object, Name, M.Next))));

   function Field_Spec (Text : String; Object : Span; Name : String) return Span
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => Field_Spec'Result = Missing or else Field_Spec'Result = Malformed
         or else Valid (Text, Field_Spec'Result);

   function Field_Spec (Text : String; Object : Span; Name : String) return Span is
     (if not Valid (Text, Object) or else Text (Object.First) /= '{'
        or else Text (Object.Last) /= '}' then Malformed
      else Field_From (Text, Object, Name, Object.First + 1));

   --  Projection congruence is stated over the scanner's actual byte-derived
   --  members, including their order and duplicate names. The relation permits
   --  a different value only for an immediate raw check_tree member. It does
   --  not equate objects merely because a selected policy already accepts them.
   Projection_Tree_Name : constant String := "check_tree";

   function Equal_Content
     (Left : String; L : Span; Right : String; R : Span) return Boolean is
     (Left'First = 1 and then Right'First = 1
      and then Valid (Left, L) and then Valid (Right, R)
      and then Left (L.First .. L.Last) = Right (R.First .. R.Last))
     with Ghost => Static;

   function Equivalent_Field
     (Left : String; L : Span; Right : String; R : Span) return Boolean is
     (if L = Missing then R = Missing
      elsif L = Malformed then R = Malformed
      else Equal_Content (Left, L, Right, R))
     with Ghost => Static;

   function Equivalent_Members
     (Left : String; L : Span; LP : Offset;
      Right : String; R : Span; RP : Offset; Erase_Tree : Boolean) return Boolean
     with Ghost => Static, Global => null,
       Pre => Left'First = 1 and then Left'Length <= Max_Report_Length
         and then Right'First = 1 and then Right'Length <= Max_Report_Length
         and then Valid (Left, L) and then Valid (Right, R)
         and then LP in L.First + 1 .. Left'Length + 1
         and then RP in R.First + 1 .. Right'Length + 1,
       Subprogram_Variant => (Decreases => (Left'Length + 1) - LP);

   function Equivalent_Members
     (Left : String; L : Span; LP : Offset;
      Right : String; R : Span; RP : Offset; Erase_Tree : Boolean) return Boolean is
     (declare LM : constant Member := Member_Spec (Left, L, LP);
              RM : constant Member := Member_Spec (Right, R, RP);
      begin
        LM.State = RM.State and then
          (case LM.State is
             when Broken | Finished => True,
             when Present =>
               Equal_Content (Left, LM.Key, Right, RM.Key)
               and then
                 ((Erase_Tree and then String_Equal (Left, LM.Key, Projection_Tree_Name))
                  or else Equal_Content (Left, LM.Value, Right, RM.Value))
               and then Equivalent_Members
                 (Left, L, LM.Next, Right, R, RM.Next, Erase_Tree)));

   procedure String_Content_Congruence
     (Left : String; L : Span; Right : String; R : Span; Expected : String)
     with Ghost => Static, Global => null,
       Pre => Left'First = 1 and then Left'Length <= Max_Report_Length
         and then Right'First = 1 and then Right'Length <= Max_Report_Length
         and then Equal_Content (Left, L, Right, R),
       Post => String_Equal (Left, L, Expected) = String_Equal (Right, R, Expected)
   is
   begin
      pragma Assert (L.Last - L.First = R.Last - R.First);
      pragma Assert (Left (L.First) = Right (R.First));
      pragma Assert (Left (L.Last) = Right (R.Last));
      if L.Last > L.First then
         pragma Assert
           (Left (L.First + 1 .. L.Last - 1) = Right (R.First + 1 .. R.Last - 1));
      end if;
   end String_Content_Congruence;

   procedure String_Name_Unique
     (Text : String; Key : Span; First, Second : String)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then String_Equal (Text, Key, First)
         and then String_Equal (Text, Key, Second),
       Post => First = Second
   is
   begin
      pragma Assert (First'Length = Second'Length);
      for I in 1 .. First'Length loop
         pragma Loop_Invariant
           (for all J in 1 .. I - 1 =>
              First (First'First + (J - 1)) = Second (Second'First + (J - 1)));
         pragma Assert (First (First'First + (I - 1)) = Text (Key.First + I));
         pragma Assert (Second (Second'First + (I - 1)) = Text (Key.First + I));
      end loop;
   end String_Name_Unique;

   procedure Merge_Field_Congruence
     (Left : String; L1, L2 : Span; Right : String; R1, R2 : Span)
     with Ghost => Static, Global => null,
       Pre => Equivalent_Field (Left, L1, Right, R1)
         and then Equivalent_Field (Left, L2, Right, R2),
       Post => Equivalent_Field
         (Left, Merge_Field (L1, L2), Right, Merge_Field (R1, R2))
   is
   begin
      null;
   end Merge_Field_Congruence;

   procedure Member_Field_Congruence
     (Left : String; L : Span; LP : Offset;
      Right : String; R : Span; RP : Offset; Erase_Tree : Boolean; Name : String)
     with Ghost => Static, Global => null,
       Pre => Left'First = 1 and then Left'Length <= Max_Report_Length
         and then Right'First = 1 and then Right'Length <= Max_Report_Length
         and then Valid (Left, L) and then Valid (Right, R)
         and then LP in L.First + 1 .. Left'Length + 1
         and then RP in R.First + 1 .. Right'Length + 1
         and then Equivalent_Members (Left, L, LP, Right, R, RP, Erase_Tree)
         and then (not Erase_Tree or else Name /= Projection_Tree_Name),
       Post => Equivalent_Field
         (Left, Field_From (Left, L, Name, LP), Right, Field_From (Right, R, Name, RP)),
       Subprogram_Variant => (Decreases => (Left'Length + 1) - LP)
   is
      LM : constant Member := Member_Spec (Left, L, LP);
      RM : constant Member := Member_Spec (Right, R, RP);
   begin
      if LM.State = Present then
         Member_Field_Congruence
           (Left, L, LM.Next, Right, R, RM.Next, Erase_Tree, Name);
         String_Content_Congruence (Left, LM.Key, Right, RM.Key, Name);
         if String_Equal (Left, LM.Key, Name) then
            if Erase_Tree and then String_Equal (Left, LM.Key, Projection_Tree_Name) then
               String_Name_Unique (Left, LM.Key, Name, Projection_Tree_Name);
            end if;
            pragma Assert (not Erase_Tree
              or else not String_Equal (Left, LM.Key, Projection_Tree_Name));
            pragma Assert (Equal_Content (Left, LM.Value, Right, RM.Value));
         end if;
         Merge_Field_Congruence
           (Left, (if String_Equal (Left, LM.Key, Name) then LM.Value else Missing),
            Field_From (Left, L, Name, LM.Next),
            Right, (if String_Equal (Right, RM.Key, Name) then RM.Value else Missing),
            Field_From (Right, R, Name, RM.Next));
      end if;
   end Member_Field_Congruence;

   procedure Object_Field_Congruence
     (Left : String; L : Span; Right : String; R : Span;
      Erase_Tree : Boolean; Name : String)
     with Ghost => Static, Global => null,
       Pre => Left'First = 1 and then Left'Length <= Max_Report_Length
         and then Right'First = 1 and then Right'Length <= Max_Report_Length
         and then Valid (Left, L) and then Valid (Right, R)
         and then Left (L.First) = '{' and then Left (L.Last) = '}'
         and then Right (R.First) = '{' and then Right (R.Last) = '}'
         and then Equivalent_Members
           (Left, L, L.First + 1, Right, R, R.First + 1, Erase_Tree)
         and then (not Erase_Tree or else Name /= Projection_Tree_Name),
       Post => Equivalent_Field
         (Left, Field_Spec (Left, L, Name), Right, Field_Spec (Right, R, Name))
   is
   begin
      Member_Field_Congruence
        (Left, L, L.First + 1, Right, R, R.First + 1, Erase_Tree, Name);
   end Object_Field_Congruence;

   --  Unique immediate-member lookup refines the recursive byte relation.
   function Field (Text : String; Object : Span; Name : String) return Span
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static => Field'Result = Field_Spec (Text, Object, Name))
   is
      P : Offset;
      M : Member;
      Result : Span := Missing;
   begin
      if not Valid (Text, Object) or else Text (Object.First) /= '{'
        or else Text (Object.Last) /= '}'
      then return Malformed; end if;
      P := Object.First + 1;
      loop
         pragma Loop_Invariant (P in Object.First + 1 .. Text'Length + 1);
         pragma Loop_Invariant (Result = Missing or else Valid (Text, Result));
         pragma Loop_Invariant
           (Static => Field_Spec (Text, Object, Name) =
             Merge_Field (Result, Field_From (Text, Object, Name, P)));
         pragma Loop_Variant (Increases => P);
         M := Read_Member (Text, Object, P);
         case M.State is
            when Broken => return Malformed;
            when Finished => return Result;
            when Present =>
               if String_Equal (Text, M.Key, Name) then
                  if Result /= Missing then return Malformed; end if;
                  Result := M.Value;
               end if;
               P := M.Next;
         end case;
      end loop;
   end Field;

   function Empty_Object_Spec (Text : String; Item : Span) return Boolean
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function Empty_Object_Spec (Text : String; Item : Span) return Boolean is
     (Valid (Text, Item) and then Text (Item.First) = '{'
      and then Text (Item.Last) = '}'
      and then Space_End (Text, Item.First + 1) = Item.Last);

   function Empty_Object (Text : String; Item : Span) return Boolean
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static => Empty_Object'Result = Empty_Object_Spec (Text, Item))
   is
      P : Offset;
   begin
      if not Valid (Text, Item) or else Text (Item.First) /= '{'
        or else Text (Item.Last) /= '}'
      then
         return False;
      end if;
      P := Item.First + 1;
      Skip_Space (Text, P);
      return P = Item.Last;
   end Empty_Object;

   function Empty_Array_Spec (Text : String; Item : Span) return Boolean
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function Empty_Array_Spec (Text : String; Item : Span) return Boolean is
     (Valid (Text, Item) and then Text (Item.First) = '['
      and then Text (Item.Last) = ']'
      and then Space_End (Text, Item.First + 1) = Item.Last);

   function Empty_Array (Text : String; Item : Span) return Boolean
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static => Empty_Array'Result = Empty_Array_Spec (Text, Item))
   is
      P : Offset;
   begin
      if not Valid (Text, Item) or else Text (Item.First) /= '['
        or else Text (Item.Last) /= ']'
      then
         return False;
      end if;
      P := Item.First + 1;
      Skip_Space (Text, P);
      return P = Item.Last;
   end Empty_Array;

   --  Every local function has its own identity; coverage and uniqueness
   --  retain the distinction between used and unused declarations.
   subtype Entity_Kind is Natural range 0 .. 29 + Function_Bindings.Max_Functions +
     Procedure_Bindings.Max_Procedures + Packages.Max_Routines;
   Unknown : constant Entity_Kind := 0;
   IO_Package : constant Entity_Kind := 1;
   Put_Line : constant Entity_Kind := 2;
   Put : constant Entity_Kind := 3;
   Libc_Package : constant Entity_Kind := 4;
   Put_Byte : constant Entity_Kind := 5;
   Flush : constant Entity_Kind := 6;
   Set_Exit_Status : constant Entity_Kind := 7;
   Arguments_Package : constant Entity_Kind := 8;
   Input_Is_Valid : constant Entity_Kind := 9;
   First_Or_Default : constant Entity_Kind := 10;
   Reject : constant Entity_Kind := 11;
   Is_Message : constant Entity_Kind := 12;
   Runtime_Package : constant Entity_Kind := 13;
   Argument_Count : constant Entity_Kind := 14;
   Argument : constant Entity_Kind := 15;
   Runtime_Exit_Status : constant Entity_Kind := 16;
   Input_Package : constant Entity_Kind := 17;
   Read_Line : constant Entity_Kind := 18;
   Input_Libc_Package : constant Entity_Kind := 19;
   Read_Byte : constant Entity_Kind := 20;
   Main_Entity : constant Entity_Kind := 21;
   Protected_Entity : constant Entity_Kind := Entity_Kind'Last - 7;
   subtype Worker_Entity is Entity_Kind range Protected_Entity + 1 .. Protected_Entity + 2;
   --  These are dependency identities, never application claim owners.
   subtype Time_Entity is Entity_Kind range Worker_Entity'Last + 1 .. Entity_Kind'Last;
   Time_Add : constant Time_Entity := Time_Entity'First + 0;
   Time_Subtract : constant Time_Entity := Time_Entity'First + 1;
   Time_Clock : constant Time_Entity := Time_Entity'First + 2;
   Time_Milliseconds : constant Time_Entity := Time_Entity'First + 3;
   Time_Seconds : constant Time_Entity := Time_Entity'First + 4;

   --  Timing belongs to the procedure caller, in either declaration
   --  order. The reader excludes a second timed worker.
   function Timed_Worker (Context : Application_Context) return Task_Reports.Tasks.Worker_Index is
     (if Context.Workers.Count = 2 and then Context.Workers.Items (1).Timing.Period_MS = 0
      then 2 else 1);

   function Periodic (Context : Application_Context) return Boolean is
     (Application_Metadata.Owns_Package (Context) and then Context.Workers.Count > 0
      and then Context.Workers.Items (Timed_Worker (Context)).Timing.Period_MS /= 0);

   function Time_Owner (Name : Entity_Kind; Context : Application_Context) return Boolean is
     (Periodic (Context) and then Name = Protected_Entity + Timed_Worker (Context));

   --  Keep the function IDs stable and put procedures in a disjoint block.
   Procedure_Entity_Base : constant Entity_Kind := Main_Entity + Function_Bindings.Max_Functions;
   Imported_Entity_Base : constant Entity_Kind :=
     Procedure_Entity_Base + Procedure_Bindings.Max_Procedures;

   --  The static route validates declaration-ordered procedures in its
   --  metadata. These are ordinal identities, never the producer's keys.
   function Task_Owner (Name : Entity_Kind) return Task_Reports.Owner is
     (case Name is
        when Main_Entity => Task_Reports.Unit_Owner,
        when Protected_Entity => Task_Reports.Singleton,
        when Procedure_Entity_Base + 1 => Task_Reports.Action_1,
        when Procedure_Entity_Base + 2 => Task_Reports.Action_2,
        when Procedure_Entity_Base + 3 => Task_Reports.Action_3,
        when Main_Entity + 1 => Task_Reports.Scalar_Function,
        when Protected_Entity + 1 => Task_Reports.Worker_1,
        when Protected_Entity + 2 => Task_Reports.Worker_2,
        when others => Task_Reports.Other);

   function Is_Imported_Routine
     (Name : Entity_Kind; Context : Application_Context) return Boolean is
     (Context.Enabled and then Context.Scope = Application_Metadata.Main_Report
      and then Name in Imported_Entity_Base + 1 .. Imported_Entity_Base + Context.Routine_Count);

   function Is_Local_Function (Name : Entity_Kind; Functions : Function_Metadata) return Boolean is
     (Name in Main_Entity + 1 .. Main_Entity + Functions.Count);
   function Is_Local_Procedure (Name : Entity_Kind; Procedures : Procedure_Metadata) return Boolean is
     (Name in Procedure_Entity_Base + 1 .. Procedure_Entity_Base + Procedures.Count);
   function Is_Local_Subprogram
     (Name : Entity_Kind; Functions : Function_Metadata; Procedures : Procedure_Metadata) return Boolean is
     (Is_Local_Function (Name, Functions) or else Is_Local_Procedure (Name, Procedures));
   function Is_Application_Entity
     (Name : Entity_Kind; Functions : Function_Metadata; Procedures : Procedure_Metadata) return Boolean is
     (Name = Main_Entity or else Is_Local_Subprogram (Name, Functions, Procedures));

   function Is_Protected_Operation
     (Name : Entity_Kind; Functions : Function_Metadata; Procedures : Procedure_Metadata;
      Context : Application_Context) return Boolean is
     (if Is_Imported_Routine (Name, Context) then
        Name - Imported_Entity_Base <= Context.Protected_Routine_Count
      elsif Application_Metadata.Owns_Package (Context) and then Is_Local_Function (Name, Functions) then
        Application_Metadata.In_Protected_Spec (Context, Functions.Items (Name - Main_Entity).First)
      elsif Application_Metadata.Owns_Package (Context) and then Is_Local_Procedure (Name, Procedures) then
        Application_Metadata.In_Protected_Spec (Context, Procedures.Items (Name - Procedure_Entity_Base).First)
      else False);

   function Package_Routine
     (Name : Entity_Kind; Functions : Function_Metadata; Procedures : Procedure_Metadata;
      Context : Application_Context) return Packages.Routine_Count_Type is
   begin
      if Is_Imported_Routine (Name, Context) then return Name - Imported_Entity_Base; end if;
      if not Application_Metadata.Owns_Package (Context) then return 0; end if;
      for R in 1 .. Context.Routine_Count loop
         if (Is_Local_Function (Name, Functions) and then
             Context.Routines (R).Name.First = Functions.Items (Name - Main_Entity).First)
           or else (Is_Local_Procedure (Name, Procedures) and then
             Context.Routines (R).Name.First = Procedures.Items (Name - Procedure_Entity_Base).First)
         then return R; end if;
      end loop;
      return 0;
   end Package_Routine;

   function Source_Assumption
     (Owner, Target : Entity_Kind; Functions : Function_Metadata; Procedures : Procedure_Metadata;
      Context : Application_Context) return Boolean is
     (if Context.Protected_Object = Packages.No_Name then True
      else (declare T : constant Packages.Routine_Count_Type := Package_Routine (Target, Functions, Procedures, Context);
                    R : constant Packages.Routine_Count_Type := Package_Routine (Owner, Functions, Procedures, Context);
            begin T = 0 or else
              (if Context.Scope = Application_Metadata.Main_Report then
                 Owner = Main_Entity and then Context.Main_Direct_Callees (T)
               else R /= 0 and then Context.Routines (R).Direct_Callees (T))));

   function Runtime_Operation (Name : Entity_Kind) return Names.Operation_Kind is
     (case Name is
        when Put_Line => Names.Output_Call,
        when Put => Names.Partial_Output_Call,
        when First_Or_Default => Names.Argument_Call,
        when Input_Is_Valid => Names.Validity_Call,
        when others => Names.Reject_Call)
     with Pre => Name in Put_Line | Put | First_Or_Default | Input_Is_Valid | Reject;

   function Caller_Uses
     (Name : Entity_Kind; Procedures : Procedure_Metadata; Context : Application_Context) return Names.Operation_Set is
     (if Name = Main_Entity and then not Application_Metadata.Owns_Package (Context) then Context.Owner_Direct_Uses
      elsif Is_Local_Procedure (Name, Procedures) then Procedures.Items (Name - Procedure_Entity_Base).Effects.Direct_Uses
      else Names.No_Operations);

   type Reference_Origin is
     (Library_Reference, Application_Claim, Application_Assumption, Application_Effects_Assumption);
   type Reference_Scope is record
      Origin : Reference_Origin := Library_Reference;
      Job : Audit_Kind := IO_Body;
      Owner : Entity_Kind := Unknown;
      Uses : Names.Operation_Set := (others => True);
   end record;
   Library_Scope : constant Reference_Scope := (others => <>);

   type Main_Dependency_Check is (All_Links, Without_Main, Without_Acquisition, Without_Rejection);

   function Live_Main (Kind : Audit_Kind; Context : Application_Context) return Boolean is
     (Context.Workers.Count = 0 and then not Application_Metadata.Owns_Package (Context)
      and then Kind in Static_Main | Argument_Main | Assigned_Main | Selected_Main);

   --  First validate every claim and assumption. On that same report, excluding
   --  one kind of Main edge changes acceptance exactly when that edge survived.
   function Check_Required
     (Check : Main_Dependency_Check; Kind : Audit_Kind; Context : Application_Context) return Boolean is
     (declare
        Argument_Main_Live : constant Boolean :=
          Live_Main (Kind, Context) and then Kind in Argument_Main | Selected_Main;
        Need_Acquisition : constant Boolean := Argument_Main_Live and then Context.Owner_Direct_Uses (Names.Argument_Call);
        Need_Rejection : constant Boolean := Argument_Main_Live and then Context.Owner_Direct_Uses (Names.Reject_Call);
      begin (case Check is
        when All_Links => True,
        when Without_Main => Live_Main (Kind, Context) and then not Need_Acquisition and then not Need_Rejection,
        when Without_Acquisition => Need_Acquisition,
        when Without_Rejection => Need_Rejection));

   function Claim_Scope (Kind : Audit_Kind) return Reference_Scope is
     (if Kind in Application_Audit | Reader_Body | Input_Libc_Interface then
        (Origin => Application_Claim, Job => Kind, Owner => Unknown, Uses => Names.No_Operations)
      else Library_Scope);

   function Assumption_Scope
     (Owner : Entity_Kind; Kind : Audit_Kind; Check : Main_Dependency_Check;
      Procedures : Procedure_Metadata; Context : Application_Context; Effects_Claim : Boolean) return Reference_Scope is
     (if Kind not in Application_Audit | Reader_Body | Input_Libc_Interface then Library_Scope
      else (Job => Kind, Origin => (if Effects_Claim then Application_Effects_Assumption else Application_Assumption),
            Owner => Owner,
            Uses => (if Owner /= Main_Entity then Caller_Uses (Owner, Procedures, Context)
                     elsif not Live_Main (Kind, Context) or else Check = Without_Main then Names.No_Operations
                     else (for Op in Names.Operation_Kind => Context.Owner_Direct_Uses (Op)
                             and then (Check /= Without_Acquisition or else Op /= Names.Argument_Call)
                             and then (Check /= Without_Rejection or else Op /= Names.Reject_Call)))));

   function Has_Runtime_Postcondition (Target : Entity_Kind) return Boolean is
     (Target in Put_Line | Put | First_Or_Default);

   function Permitted_Reference
     (Name : Entity_Kind; Scope : Reference_Scope; Is_Post, Is_Effects : Boolean;
      Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (if Scope.Job in Input_Audit then
        (if Scope.Origin = Application_Claim then Name = Main_Entity and then not Is_Post
         else Scope.Owner = Main_Entity and then
           ((Name = Read_Line and then Read_Retained (Scope.Job))
            or else (Name = Put_Line and then Reply_Retained (Scope.Job))))
      elsif Scope.Job = Reader_Body then
        (if Scope.Origin = Application_Claim then
           not Is_Effects and then (Name = Read_Line or else (Name = Input_Package and then not Is_Post))
         else Scope.Owner = Read_Line and then not Is_Post and then Name in Read_Byte | Set_Exit_Status)
      elsif Scope.Job = Input_Libc_Interface then False
      elsif Context.Workers.Count /= 0 then
        not Is_Post and then
          (case Scope.Origin is
             when Application_Claim => Task_Owner (Name) /= Task_Reports.Other,
             when Application_Assumption | Application_Effects_Assumption =>
               (Scope.Origin /= Application_Effects_Assumption or else Is_Effects)
               and then (Task_Reports.Direct_Target (Task_Owner (Scope.Owner), Task_Owner (Name), Context)
                         or else (Time_Owner (Scope.Owner, Context)
                                  and then Name in Time_Entity)),
             when Library_Reference => False)
      else Name /= Unknown
      and then (Scope.Origin /= Application_Claim or else Name = Protected_Entity
                or else Is_Application_Entity (Name, Functions, Procedures))
      and then (if Scope.Origin in Application_Assumption | Application_Effects_Assumption then
        Name /= Protected_Entity and then Scope.Owner /= Protected_Entity
        and then (Context.Protected_Object = Packages.No_Name or else Name /= Main_Entity)
        and then Source_Assumption (Scope.Owner, Name, Functions, Procedures, Context)
        and then not Is_Protected_Operation (Scope.Owner, Functions, Procedures, Context)
        and then (if Is_Protected_Operation (Name, Functions, Procedures, Context) then
          (if Application_Metadata.Owns_Package (Context) then Is_Local_Procedure (Scope.Owner, Procedures)
           else Scope.Owner = Main_Entity and then Context.Main_Acquires_Protected)))
      and then (Scope.Origin /= Application_Effects_Assumption or else Is_Effects)
      and then (if Scope.Origin in Application_Assumption | Application_Effects_Assumption and then
        Name in Put_Line | Put | First_Or_Default | Input_Is_Valid | Reject then
          Scope.Uses (Runtime_Operation (Name)))
      and then (if Is_Post then
        Name <= (if Application_Metadata.Owns_Package (Context) then Main_Entity - 1 else Main_Entity)
        and then (Scope.Origin = Library_Reference or else Has_Runtime_Postcondition (Name))));

   function Entity_File (Name : Entity_Kind; Source : String; Context : Application_Context) return String is
     (case Name is
        when IO_Package | Put_Line | Put => Atom_silver_io_ads,
        when Libc_Package | Put_Byte | Flush | Set_Exit_Status => Atom_silver_output_libc_ads,
        when Arguments_Package | Input_Is_Valid | First_Or_Default | Reject => Atom_silver_arguments_ads,
        when Is_Message => Atom_silver_arguments_adb,
        when Runtime_Package | Argument_Count | Argument | Runtime_Exit_Status => Atom_silver_runtime_ads,
        when Input_Package | Read_Line => Atom_silver_io_input_ads,
        when Input_Libc_Package | Read_Byte => Atom_silver_input_libc_ads,
        when Main_Entity .. Imported_Entity_Base =>
          Application_Metadata.Declaration_File (Source, Context),
        when Time_Entity => "a-reatim.ads",
        when Imported_Entity_Base + 1 .. Worker_Entity'Last =>
          Application_Metadata.Package_File (Source, Context),
        when Unknown => Atom_Empty);

   function Positive_Number (Text : String; Item : Span) return Boolean
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function Positive_Number (Text : String; Item : Span) return Boolean is
     (Valid (Text, Item)
      and then (for all I in Item.First .. Item.Last => Text (I) in '0' .. '9')
      and then (for some I in Item.First .. Item.Last => Text (I) /= '0'));

   --  The longest possible column is one more than eight times the source
   --  budget (one tab per byte). Parse only the five digits needed for a
   --  physical source coordinate, preserving totality on arbitrary JSON.
   subtype Coordinate is Natural range 0 .. 99_999;
   function Decimal_Value (Value : String) return Coordinate is
      Result : Coordinate := 0;
   begin
      for C of Value loop
         if C not in '0' .. '9' or else Result > 9_999 then
            return 0;
         end if;
         Result := Result * 10 + (Character'Pos (C) - Character'Pos ('0'));
      end loop;
      return Result;
   end Decimal_Value;

   function Coordinate_Digits (Text : String; Item : Span) return String
     with Global => null,
       Pre => Text'First = 1 and then Valid (Text, Item) and then Item.Last - Item.First < 5,
       Post => Coordinate_Digits'Result'First = 1
         and then Coordinate_Digits'Result'Length = (Item.Last - Item.First) + 1
         and then Coordinate_Digits'Result = Text (Item.First .. Item.Last);
   function Coordinate_Digits (Text : String; Item : Span) return String is
      Digits_Text : constant String (1 .. (Item.Last - Item.First) + 1) := Text (Item.First .. Item.Last);
   begin
      return Digits_Text;
   end Coordinate_Digits;

   function Same_Coordinate_Digits (Left, Right : String) return Boolean is
     (Left'First = Right'First and then Left'Last = Right'Last and then Left = Right)
     with Ghost => Static, Global => null,
       Annotate => (GNATprove, Logical_Equal);

   function Coordinate_Value (Text : String; Item : Span) return Coordinate is
     (if Valid (Text, Item) and then Item.Last - Item.First < 5 then
        Decimal_Value (Coordinate_Digits (Text, Item)) else 0)
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function Declaration_Position
     (Name : Entity_Kind; Functions : Function_Metadata; Procedures : Procedure_Metadata;
      Context : Application_Context) return Natural is
     (if not Context.Enabled or else Context.Protected_Object = Packages.No_Name then 0
      elsif Name = Main_Entity then
        (if Application_Metadata.Owns_Package (Context) then Context.Package_Name.First else Context.Main_Name.First)
      elsif Name = Protected_Entity then Context.Protected_Object.First
      elsif Name in Worker_Entity then Context.Workers.Items (Name - Protected_Entity).Declaration.First
      elsif Is_Imported_Routine (Name, Context) then Context.Routines (Name - Imported_Entity_Base).Name.First
      elsif Is_Local_Function (Name, Functions) then Functions.Items (Name - Main_Entity).First
      elsif Is_Local_Procedure (Name, Procedures) then Procedures.Items (Name - Procedure_Entity_Base).First
      else 0);

   function Declaration_Site
     (Name : Entity_Kind; Line, Column : Coordinate; Source : String; Functions : Function_Metadata;
      Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (declare Expected : constant Natural := Declaration_Position (Name, Functions, Procedures, Context);
              Unit : constant Application_Metadata.Units.Unit_Kind :=
                (if Application_Metadata.Owns_Package (Context) or else Is_Imported_Routine (Name, Context)
                 then Application_Metadata.Units.Package_Specification else Application_Metadata.Units.Main_Body);
      begin
         (if Name = Input_Package then Line = 3 and then Column = 19
          elsif Name = Read_Line then Line = 23 and then Column = 14
          elsif Name = Input_Libc_Package then Line = 6 and then Column = 9
          elsif Name = Read_Byte then Line = 8 and then Column = 13
          elsif Name in Time_Entity then
            Periodic (Context) and then Column = 13 and then Line =
              (case Name is
                 when Time_Add => 73,
                 when Time_Subtract => 77,
                 when Time_Clock => 69,
                 when Time_Milliseconds => 127,
                 when Time_Seconds => 130,
                 when others => 0)
          else Expected = 0 or else Application_Metadata.Position_At
            (Source, Context.Source_Units (Unit), Line, Column) = Expected));

   function Location_Policy (Text : String; Entity : Span; Name : Entity_Kind; Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function Location_Policy (Text : String; Entity : Span; Name : Entity_Kind; Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (Name /= Unknown and then
       (declare Locations : constant Span := Field_Spec (Text, Entity, JSON_sloc);
        begin
          Valid (Text, Locations) and then Text (Locations.First) = '['
            and then Text (Locations.Last) = ']'
            and then
              (declare P : constant Offset := Space_End (Text, Locations.First + 1);
                       L : constant Offset := Value_Spec (Text, P);
               begin L /= 0 and then L < Locations.Last
                 and then Space_End (Text, L + 1) = Locations.Last
                 and then Positive_Number (Text, Field_Spec (Text, (P, L), JSON_line))
                 and then Positive_Number (Text, Field_Spec (Text, (P, L), JSON_column))
                 and then Declaration_Site (Name, Coordinate_Value (Text, Field_Spec (Text, (P, L), JSON_line)),
                   Coordinate_Value (Text, Field_Spec (Text, (P, L), JSON_column)), Source, Functions, Procedures, Context)
                 and then String_Equal
                   (Text, Field_Spec (Text, (P, L), JSON_file), Entity_File (Name, Source => Source, Context => Context)))));

   function Location_OK (Text : String; Entity : Span; Name : Entity_Kind; Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     return Boolean
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static => Location_OK'Result = Location_Policy (Text, Entity, Name, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context))
   is
      Locations : constant Span := Field (Text, Entity, JSON_sloc);
      P, Last : Offset;
      Location : Span;
   begin
      if not Valid (Text, Locations) or else Text (Locations.First) /= '['
        or else Text (Locations.Last) /= ']'
      then return False; end if;
      P := Locations.First + 1;
      Skip_Space (Text, P);
      Last := Value_End (Text, P);
      if Last = 0 or else Last >= Locations.Last then return False; end if;
      Location := (P, Last);
      P := Last + 1;
      Skip_Space (Text, P);
      if P /= Locations.Last then return False; end if;
      return Name /= Unknown
        and then Positive_Number (Text, Field (Text, Location, JSON_line))
        and then Positive_Number (Text, Field (Text, Location, JSON_column))
                 and then Declaration_Site (Name, Coordinate_Value (Text, Field (Text, Location, JSON_line)),
                   Coordinate_Value (Text, Field (Text, Location, JSON_column)), Source, Functions, Procedures, Context)
        and then String_Equal (Text, Field (Text, Location, JSON_file), Entity_File (Name, Source => Source, Context => Context));
   end Location_OK;

   --  GNAT reports preserve the source spelling of the admitted entry-point
   --  identifier. Ada's ASCII case equivalence applies to exactly this name;
   --  selected runtime declarations retain their pinned source spellings.
   function Main_Spelling (Text : String; Name : Span) return Boolean
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function Main_Spelling (Text : String; Name : Span) return Boolean is
     (Valid (Text, Name) and then Name.Last - Name.First = 5
      and then Text (Name.First) = '"' and then Text (Name.Last) = '"'
      and then Text (Name.First + 1) in 'm' | 'M'
      and then Text (Name.First + 2) in 'a' | 'A'
      and then Text (Name.First + 3) in 'i' | 'I'
      and then Text (Name.First + 4) in 'n' | 'N');

   function Fold (C : Character) return Character is
     (if C in 'A' .. 'Z' then Character'Val (Character'Pos (C) + 32) else C);

   function Case_String_Equal
     (Text : String; Item : Span; Expected : String; Exact_Prefix : Natural := 0) return Boolean is
     (Valid (Text, Item) and then Expected'Length < Max_Report_Length
      and then Item.Last - Item.First = Expected'Length + 1
      and then Text (Item.First) = '"' and then Text (Item.Last) = '"'
      and then (for all I in Expected'Range =>
        (if I - Expected'First < Exact_Prefix then
           Text (Item.First + 1 + (I - Expected'First)) = Expected (I)
         else Fold (Text (Item.First + 1 + (I - Expected'First))) = Fold (Expected (I)))))
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function Owner_Spelling
     (Text : String; Name : Span; Source : String; Context : Application_Context) return Boolean is
     (if not Application_Metadata.Owns_Package (Context) then Main_Spelling (Text, Name)
      else Packages.Valid_Name (Source, Context.Package_Name)
        and then Case_String_Equal
          (Text, Name, Application_Metadata.Owner_Name (Source, Context)))
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function Imported_Spelling
     (Text : String; Name : Span; Source : String; Context : Application_Context;
      Index : Packages.Routine_Index) return Boolean is
     (Context.Enabled and then Context.Scope = Application_Metadata.Main_Report
      and then Index <= Context.Routine_Count
      and then Packages.Valid_Name (Source, Context.Package_Name)
      and then Packages.Valid_Name (Source, Context.Routines (Index).Name)
      and then Case_String_Equal
        (Text, Name, Application_Metadata.Routine_Prefix (Source, Context, Context.Routines (Index).Name.First, Imported => True) & Name_Separator &
         Source (Context.Routines (Index).Name.First .. Context.Routines (Index).Name.After - 1)))
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function Imported_Name_Model
     (Text : String; Name : Span; Source : String; Context : Application_Context;
      Count : Packages.Routine_Count_Type) return Entity_Kind
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Count <= Context.Routine_Count,
       Post => Imported_Name_Model'Result = Unknown
         or else Imported_Name_Model'Result in Imported_Entity_Base + 1 .. Imported_Entity_Base + Count,
       Subprogram_Variant => (Decreases => Count);
   function Imported_Name_Model
     (Text : String; Name : Span; Source : String; Context : Application_Context;
      Count : Packages.Routine_Count_Type) return Entity_Kind is
     (if Count = 0 then Unknown
      elsif Imported_Spelling (Text, Name, Source, Context, Count) then Imported_Entity_Base + Count
      else Imported_Name_Model (Text, Name, Source, Context, Count - 1));

   function Imported_Name
     (Text : String; Name : Span; Source : String; Context : Application_Context) return Entity_Kind
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static => Imported_Name'Result =
         Imported_Name_Model (Text, Name, Source, Context, Context.Routine_Count))
   is
      Count : Packages.Routine_Count_Type := Context.Routine_Count;
   begin
      while Count > 0 loop
         pragma Loop_Invariant (Count <= Context.Routine_Count);
         pragma Loop_Invariant (Static =>
           Imported_Name_Model (Text, Name, Source, Context, Context.Routine_Count) =
           Imported_Name_Model (Text, Name, Source, Context, Count));
         pragma Loop_Variant (Decreases => Count);
         if Imported_Spelling (Text, Name, Source, Context, Count) then
            return Imported_Entity_Base + Count;
         end if;
         Count := Count - 1;
      end loop;
      return Unknown;
   end Imported_Name;

   function Source_Name_Valid
     (Source : String; Item : Function_Bindings.Signature) return Boolean is
     (Source'First = 1 and then Source'Length <= 4_096 and then Item.First >= 1 and then Item.First < Item.After
      and then Item.After <= Source'Length + 1);

   function Function_Spelling
     (Text : String; Name : Span; Source : String;
      Item : Function_Bindings.Signature; Context : Application_Context) return Boolean
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;
   function Function_Spelling
     (Text : String; Name : Span; Source : String;
      Item : Function_Bindings.Signature; Context : Application_Context) return Boolean is
     (Source_Name_Valid (Source, Item) and then Case_String_Equal
       (Text, Name, Application_Metadata.Routine_Prefix (Source, Context, Item.First) & Name_Separator &
        Source (Item.First .. Item.After - 1)));

   function Function_Name_Model
     (Text : String; Name : Span; Source : String; Functions : Function_Metadata;
      Count : Function_Bindings.Function_Count; Context : Application_Context) return Entity_Kind
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Count <= Functions.Count,
       Post => Function_Name_Model'Result = Unknown
         or else Function_Name_Model'Result in Main_Entity + 1 .. Main_Entity + Count,
       Subprogram_Variant => (Decreases => Count);
   function Function_Name_Model
     (Text : String; Name : Span; Source : String; Functions : Function_Metadata;
      Count : Function_Bindings.Function_Count; Context : Application_Context) return Entity_Kind is
     (if Count = 0 then Unknown
      elsif Function_Spelling (Text, Name, Source, Functions.Items (Count), Context => Context) then Main_Entity + Count
      else Function_Name_Model (Text, Name, Source, Functions, Count - 1, Context => Context));

   function Function_Name
     (Text : String; Name : Span; Source : String; Functions : Function_Metadata; Context : Application_Context) return Entity_Kind
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static => Function_Name'Result =
         Function_Name_Model (Text, Name, Source, Functions, Functions.Count, Context => Context))
   is
      Count : Function_Bindings.Function_Count := Functions.Count;
   begin
      while Count > 0 loop
         pragma Loop_Invariant (Count <= Functions.Count);
         pragma Loop_Invariant (Static =>
           Function_Name_Model (Text, Name, Source, Functions, Functions.Count, Context => Context) =
           Function_Name_Model (Text, Name, Source, Functions, Count, Context => Context));
         pragma Loop_Variant (Decreases => Count);
         if Function_Spelling (Text, Name, Source, Functions.Items (Count), Context => Context) then
            return Main_Entity + Count;
         end if;
         Count := Count - 1;
      end loop;
      return Unknown;
   end Function_Name;

   function Source_Name_Valid
     (Source : String; Item : Procedure_Bindings.Signature) return Boolean is
     (Source'First = 1 and then Source'Length <= 4_096 and then Item.First >= 1 and then Item.First < Item.After
      and then Item.After <= Source'Length + 1);

   function Procedure_Spelling
     (Text : String; Name : Span; Source : String;
      Item : Procedure_Bindings.Signature; Context : Application_Context) return Boolean
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;
   function Procedure_Spelling
     (Text : String; Name : Span; Source : String;
      Item : Procedure_Bindings.Signature; Context : Application_Context) return Boolean is
     (Source_Name_Valid (Source, Item) and then Case_String_Equal
       (Text, Name, Application_Metadata.Routine_Prefix (Source, Context, Item.First) & Name_Separator &
        Source (Item.First .. Item.After - 1)));

   function Procedure_Name_Model
     (Text : String; Name : Span; Source : String; Procedures : Procedure_Metadata;
      Count : Procedure_Bindings.Procedure_Count; Context : Application_Context) return Entity_Kind
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Count <= Procedures.Count,
       Post => Procedure_Name_Model'Result = Unknown
         or else Procedure_Name_Model'Result in Procedure_Entity_Base + 1 .. Procedure_Entity_Base + Count,
       Subprogram_Variant => (Decreases => Count);
   function Procedure_Name_Model
     (Text : String; Name : Span; Source : String; Procedures : Procedure_Metadata;
      Count : Procedure_Bindings.Procedure_Count; Context : Application_Context) return Entity_Kind is
     (if Count = 0 then Unknown
      elsif Procedure_Spelling (Text, Name, Source, Procedures.Items (Count), Context => Context) then Procedure_Entity_Base + Count
      else Procedure_Name_Model (Text, Name, Source, Procedures, Count - 1, Context => Context));

   function Procedure_Name
     (Text : String; Name : Span; Source : String; Procedures : Procedure_Metadata; Context : Application_Context) return Entity_Kind
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static => Procedure_Name'Result =
         Procedure_Name_Model (Text, Name, Source, Procedures, Procedures.Count, Context => Context))
   is
      Count : Procedure_Bindings.Procedure_Count := Procedures.Count;
   begin
      while Count > 0 loop
         pragma Loop_Invariant (Count <= Procedures.Count);
         pragma Loop_Invariant (Static =>
           Procedure_Name_Model (Text, Name, Source, Procedures, Procedures.Count, Context => Context) =
           Procedure_Name_Model (Text, Name, Source, Procedures, Count, Context => Context));
         pragma Loop_Variant (Decreases => Count);
         if Procedure_Spelling (Text, Name, Source, Procedures.Items (Count), Context => Context) then
            return Procedure_Entity_Base + Count;
         end if;
         Count := Count - 1;
      end loop;
      return Unknown;
   end Procedure_Name;

   function Termination_Message
     (Name : Entity_Kind; Source : String; Functions : Function_Metadata) return String is
     (if not Is_Local_Function (Name, Functions) then ""
      elsif not Source_Name_Valid (Source, Functions.Items (Name - Main_Entity)) then ""
      else "implicit aspect Always_Terminates on \""" &
        Source (Functions.Items (Name - Main_Entity).First ..
          Functions.Items (Name - Main_Entity).After - 1) &
        "\"" has been proved, subprogram will terminate");

   function Entity_Name_Spec (Text : String; Entity : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Entity_Kind
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function Entity_Name_Spec (Text : String; Entity : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Entity_Kind is
     (declare Name : constant Span := Field_Spec (Text, Entity, JSON_name);
              Kind : constant Entity_Kind := (
          if Owner_Spelling (Text, Name, Source, Context) then Main_Entity
          elsif Application_Metadata.Owns_Package (Context) and then Context.Protected_Object /= Packages.No_Name
            and then Case_String_Equal (Text, Name, Application_Metadata.Protected_Name (Source, Context))
          then Protected_Entity
          elsif Application_Metadata.Owns_Package (Context) and then Context.Workers.Count >= 1
            and then Case_String_Equal (Text, Name, Task_Reports.Worker_Name (Source, Context, 1))
          then Protected_Entity + 1
          elsif Application_Metadata.Owns_Package (Context) and then Context.Workers.Count = 2
            and then Case_String_Equal (Text, Name, Task_Reports.Worker_Name (Source, Context, 2))
          then Protected_Entity + 2
          elsif String_Equal (Text, Name, Atom_Time_Add) then Time_Add
          elsif String_Equal (Text, Name, Atom_Time_Subtract) then Time_Subtract
          elsif String_Equal (Text, Name, Atom_Time_Clock) then Time_Clock
          elsif String_Equal (Text, Name, Atom_Time_Milliseconds) then Time_Milliseconds
          elsif String_Equal (Text, Name, Atom_Time_Seconds) then Time_Seconds
          elsif String_Equal (Text, Name, Atom_Silver_IO) then IO_Package
          elsif String_Equal (Text, Name, Atom_Silver_IO_Put_Line) then Put_Line
          elsif String_Equal (Text, Name, Atom_Silver_IO_Put) then Put
          elsif String_Equal (Text, Name, Atom_Silver_Output_Libc) then Libc_Package
          elsif String_Equal (Text, Name, Atom_Silver_Output_Libc_Put_Byte) then Put_Byte
          elsif String_Equal (Text, Name, Atom_Silver_Output_Libc_Flush) then Flush
          elsif String_Equal (Text, Name, Atom_Silver_Output_Libc_Set_Exit_Status) then Set_Exit_Status
          elsif String_Equal (Text, Name, Atom_Silver_Arguments) then Arguments_Package
          elsif String_Equal (Text, Name, Atom_Silver_Arguments_Input_Is_Valid) then Input_Is_Valid
          elsif String_Equal (Text, Name, Atom_Silver_Arguments_First_Or_Default) then First_Or_Default
          elsif String_Equal (Text, Name, Atom_Silver_Arguments_Reject) then Reject
          elsif String_Equal (Text, Name, Atom_Silver_Arguments_Is_Message) then Is_Message
          elsif String_Equal (Text, Name, Atom_Silver_Runtime) then Runtime_Package
          elsif String_Equal (Text, Name, Atom_Silver_Runtime_Argument_Count) then Argument_Count
          elsif String_Equal (Text, Name, Atom_Silver_Runtime_Argument) then Argument
          elsif String_Equal (Text, Name, Atom_Silver_Runtime_Set_Exit_Status) then Runtime_Exit_Status
          elsif String_Equal (Text, Name, Atom_Silver_IO_Input) then Input_Package
          elsif String_Equal (Text, Name, Atom_Silver_IO_Input_Read_Line) then Read_Line
          elsif not Context.Enabled and then String_Equal (Text, Name, Atom_Silver_Input_Libc) then Input_Libc_Package
          elsif not Context.Enabled and then String_Equal (Text, Name, Atom_Silver_Input_Libc_Read_Byte) then Read_Byte
          elsif Imported_Name_Model (Text, Name, Source, Context, Context.Routine_Count) /= Unknown then
            Imported_Name_Model (Text, Name, Source, Context, Context.Routine_Count)
          else (if Function_Name_Model (Text, Name, Source, Functions, Functions.Count, Context => Context) /= Unknown then Function_Name_Model (Text, Name, Source, Functions, Functions.Count, Context => Context)
           else Procedure_Name_Model (Text, Name, Source, Procedures, Procedures.Count, Context => Context)));
      begin (if Location_Policy (Text, Entity, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) then Kind else Unknown));

   function Entity_Name (Text : String; Entity : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Entity_Kind
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static => Entity_Name'Result = Entity_Name_Spec (Text, Entity, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context))
   is
      Name : constant Span := Field (Text, Entity, JSON_name);
      Result : Entity_Kind;
   begin
      if Owner_Spelling (Text, Name, Source, Context) then Result := Main_Entity;
      elsif Application_Metadata.Owns_Package (Context) and then Context.Protected_Object /= Packages.No_Name
            and then Case_String_Equal (Text, Name, Application_Metadata.Protected_Name (Source, Context))
          then Result := Protected_Entity;
      elsif Application_Metadata.Owns_Package (Context) and then Context.Workers.Count >= 1
        and then Case_String_Equal (Text, Name, Task_Reports.Worker_Name (Source, Context, 1))
      then Result := Protected_Entity + 1;
      elsif Application_Metadata.Owns_Package (Context) and then Context.Workers.Count = 2
        and then Case_String_Equal (Text, Name, Task_Reports.Worker_Name (Source, Context, 2))
      then Result := Protected_Entity + 2;
      elsif String_Equal (Text, Name, Atom_Time_Add) then Result := Time_Add;
      elsif String_Equal (Text, Name, Atom_Time_Subtract) then Result := Time_Subtract;
      elsif String_Equal (Text, Name, Atom_Time_Clock) then Result := Time_Clock;
      elsif String_Equal (Text, Name, Atom_Time_Milliseconds) then Result := Time_Milliseconds;
      elsif String_Equal (Text, Name, Atom_Time_Seconds) then Result := Time_Seconds;
      elsif String_Equal (Text, Name, Atom_Silver_IO) then Result := IO_Package;
      elsif String_Equal (Text, Name, Atom_Silver_IO_Put_Line) then Result := Put_Line;
      elsif String_Equal (Text, Name, Atom_Silver_IO_Put) then Result := Put;
      elsif String_Equal (Text, Name, Atom_Silver_Output_Libc) then Result := Libc_Package;
      elsif String_Equal (Text, Name, Atom_Silver_Output_Libc_Put_Byte) then Result := Put_Byte;
      elsif String_Equal (Text, Name, Atom_Silver_Output_Libc_Flush) then Result := Flush;
      elsif String_Equal (Text, Name, Atom_Silver_Output_Libc_Set_Exit_Status) then Result := Set_Exit_Status;
      elsif String_Equal (Text, Name, Atom_Silver_Arguments) then Result := Arguments_Package;
      elsif String_Equal (Text, Name, Atom_Silver_Arguments_Input_Is_Valid) then Result := Input_Is_Valid;
      elsif String_Equal (Text, Name, Atom_Silver_Arguments_First_Or_Default) then Result := First_Or_Default;
      elsif String_Equal (Text, Name, Atom_Silver_Arguments_Reject) then Result := Reject;
      elsif String_Equal (Text, Name, Atom_Silver_Arguments_Is_Message) then Result := Is_Message;
      elsif String_Equal (Text, Name, Atom_Silver_Runtime) then Result := Runtime_Package;
      elsif String_Equal (Text, Name, Atom_Silver_Runtime_Argument_Count) then Result := Argument_Count;
      elsif String_Equal (Text, Name, Atom_Silver_Runtime_Argument) then Result := Argument;
      elsif String_Equal (Text, Name, Atom_Silver_Runtime_Set_Exit_Status) then Result := Runtime_Exit_Status;
      elsif String_Equal (Text, Name, Atom_Silver_IO_Input) then Result := Input_Package;
      elsif String_Equal (Text, Name, Atom_Silver_IO_Input_Read_Line) then Result := Read_Line;
      elsif not Context.Enabled and then String_Equal (Text, Name, Atom_Silver_Input_Libc) then Result := Input_Libc_Package;
      elsif not Context.Enabled and then String_Equal (Text, Name, Atom_Silver_Input_Libc_Read_Byte) then Result := Read_Byte;
      elsif Imported_Name (Text, Name, Source, Context) /= Unknown then
         Result := Imported_Name (Text, Name, Source, Context);
      else
         Result := Function_Name (Text, Name, Source => Source, Functions => Functions, Context => Context);
         if Result = Unknown then Result := Procedure_Name (Text, Name, Source, Procedures, Context => Context); end if;
      end if;
      if not Location_OK (Text, Entity, Result, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) then return Unknown; end if;
      return Result;
   end Entity_Name;

   function Nonempty_String (Text : String; Item : Span) return Boolean
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function Nonempty_String (Text : String; Item : Span) return Boolean is
     (Valid (Text, Item) and then Item.Last - Item.First > 1
      and then Text (Item.First) = '"' and then Text (Item.Last) = '"');

   function Padded_Key (Text : String; Arg : Span) return String
     with Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Valid (Text, Arg),
       Post => (Static => Padded_Key'Result'First = 1
         and then Padded_Key'Result'Length = (Arg.Last - Arg.First) + 2
         and then Padded_Key'Result (1) = ' '
         and then (for all I in Arg.First .. Arg.Last =>
           Padded_Key'Result ((I - Arg.First) + 2) = Text (I)))
   is
   begin
      return " " & Text (Arg.First .. Arg.Last);
   end Padded_Key;

   function Referenced_Entity_Spec (Text : String; Entities, Arg : Span) return Span
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function Referenced_Entity_Spec (Text : String; Entities, Arg : Span) return Span is
     (if not Valid (Text, Arg)
        or else not (for all I in Arg.First .. Arg.Last => Text (I) in '0' .. '9')
      then Missing
      else
        (declare Number : constant String := Text (Arg.First .. Arg.Last);
                 Padded : constant Span := Field_Spec (Text, Entities, Padded_Key (Text, Arg));
         begin (if Padded = Missing then Field_Spec (Text, Entities, Number) else Padded)));

   function Referenced_Entity (Text : String; Entities, Arg : Span) return Span
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static => Referenced_Entity'Result = Referenced_Entity_Spec (Text, Entities, Arg))
   is
   begin
      if not Valid (Text, Arg) then return Missing; end if;
      if not (for all I in Arg.First .. Arg.Last => Text (I) in '0' .. '9')
      then return Missing; end if;
      declare
         Number : constant String := Text (Arg.First .. Arg.Last);
         Entity : constant Span := Field (Text, Entities, Padded_Key (Text, Arg));
      begin
         if Entity /= Missing then return Entity; end if;
         return Field (Text, Entities, Number);
      end;
   end Referenced_Entity;

   function Reference_Target_Spec
     (Text : String; Entities, Reference : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Entity_Kind is
     (Entity_Name_Spec (Text, Referenced_Entity_Spec (Text, Entities, Field_Spec (Text, Reference, JSON_arg)),
        Source, Functions, Procedures, Context))
     with Ghost => Static, Global => null, Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function Reference_Policy (Text : String; Entities, Reference : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope) return Boolean
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function Reference_Policy (Text : String; Entities, Reference : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope) return Boolean is
     (declare Predicate : constant Span := Field_Spec (Text, Reference, JSON_predicate);
              Is_Post : constant Boolean := String_Equal (Text, Predicate, Atom_CLAIM_POST);
              Is_Effects : constant Boolean := String_Equal (Text, Predicate, Atom_CLAIM_EFFECTS);
      begin (Is_Post or else Is_Effects or else String_Equal (Text, Predicate, Atom_CLAIM_AORTE))
        and then Permitted_Reference
          (Reference_Target_Spec (Text, Entities, Reference, Source, Functions, Procedures, Context),
           Scope, Is_Post, Is_Effects, Functions, Procedures, Context));

   function Reference_Target
     (Text : String; Entities, Reference : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Entity_Kind
     with Global => null, Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static => Reference_Target'Result = Reference_Target_Spec
         (Text, Entities, Reference, Source, Functions, Procedures, Context));
   function Reference_Target
     (Text : String; Entities, Reference : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Entity_Kind is
     (Entity_Name (Text, Referenced_Entity (Text, Entities, Field (Text, Reference, JSON_arg)),
        Source, Functions, Procedures, Context));

   function Reference_OK (Text : String; Entities, Reference : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope) return Boolean
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static => Reference_OK'Result = Reference_Policy
         (Text, Entities, Reference, Source, Functions, Procedures, Context, Scope))
   is
      Predicate : constant Span := Field (Text, Reference, JSON_predicate);
      Is_Post : constant Boolean := String_Equal (Text, Predicate, Atom_CLAIM_POST);
      Is_Effects : constant Boolean := String_Equal (Text, Predicate, Atom_CLAIM_EFFECTS);
   begin
      return (Is_Post or else Is_Effects or else String_Equal (Text, Predicate, Atom_CLAIM_AORTE))
        and then Permitted_Reference
          (Reference_Target (Text, Entities, Reference, Source, Functions, Procedures, Context),
           Scope, Is_Post, Is_Effects, Functions, Procedures, Context);
   end Reference_OK;

   --  This advisory describes an unused initialized value, not a failed safety
   --  obligation. Its exact GNAT message contains one Ada name.
   function Initializer_Message (Text : String; Item : Span; Unused_Formal : Boolean := False; Call_Name : String := "") return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Call_Name'Length <= 4_096;

   function Initializer_Message (Text : String; Item : Span; Unused_Formal : Boolean := False; Call_Name : String := "") return Boolean is
     (declare Prefix : constant String :=
        (if Call_Name'Length > 0 then Procedure_Output_Prefix
         elsif Unused_Formal then Unused_Formal_Prefix else Initialization_Prefix);
              Suffix : constant String :=
        (if Call_Name'Length > 0 then Procedure_Output_Middle & Call_Name & Procedure_Output_Suffix
         elsif Unused_Formal then Unused_Formal_Suffix else Initialization_Suffix);
      begin Valid (Text, Item)
        and then (Item.Last - Item.First) + 1 > Prefix'Length + Suffix'Length
        and then (Item.Last - Item.First) + 1 <= Prefix'Length + Suffix'Length + 4_096
        and then Text (Item.First .. (Item.First + Prefix'Length) - 1) = Prefix
        and then Text ((Item.Last - Suffix'Length) + 1 .. Item.Last) = Suffix
        and then Text (Item.First + Prefix'Length) in 'A' .. 'Z' | 'a' .. 'z'
        and then Text (Item.Last - Suffix'Length) /= '_'
        and then (for all I in Item.First + Prefix'Length .. Item.Last - Suffix'Length =>
          Text (I) in 'A' .. 'Z' | 'a' .. 'z' | '0' .. '9' | '_'
          and then (if Text (I) = '_' then Text (I - 1) /= '_')));

   Escaped_Quote : constant String := ('\', '"');
   type Output_Global is (Written_Bytes, Written_Count, Flushed, Succeeded);
   function Global_Name (G : Output_Global) return String is
     (case G is
        when Written_Bytes => "Written_Bytes",
        when Written_Count => "Written_Count",
        when Flushed => "Flushed",
        when Succeeded => "Succeeded");

   --  A loaded Silver_IO spec supplies the defining entity and its bare
   --  source spelling. A deduced external global without that entity is a
   --  GNAT Magic_String with its full lower-case Ada name.
   function Ghost_Output_Text
     (G : Output_Global; Callee : String; IO_Loaded : Boolean) return String is
     (Escaped_Quote &
      (if IO_Loaded then Global_Name (G) else "silver_io." & Application_Metadata.Folded (Global_Name (G))) &
      Escaped_Quote & " is set by " & Escaped_Quote & Callee &
      Escaped_Quote & " but not used after the call")
     with Pre => Callee'Length <= 4_096;

   function Output_Message (Text : String; Item : Span; Callee : String; IO_Loaded : Boolean) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length and then Callee'Length <= 4_096;
   function Output_Message (Text : String; Item : Span; Callee : String; IO_Loaded : Boolean) return Boolean is
     (for some G in Output_Global => String_Equal (Text, Item, Ghost_Output_Text (G, Callee, IO_Loaded)));

   function May_Call_Procedure
     (Caller : Entity_Kind; P : Procedure_Bindings.Procedure_Index;
      Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (P <= Procedures.Count and then
        Source_Assumption (Caller, Procedure_Entity_Base + P, Empty_Functions, Procedures, Context)
        and then ((Caller = Main_Entity and then not Application_Metadata.Owns_Package (Context))
         or else (Is_Local_Procedure (Caller, Procedures) and then P < Caller - Procedure_Entity_Base
                  and then (not Application_Metadata.Owns_Package (Context) or else
                    not Application_Metadata.In_Protected_Spec
                      (Context, Procedures.Items (Caller - Procedure_Entity_Base).First)))));

   function May_Call_Package_Procedure
     (Caller : Entity_Kind; R : Packages.Routine_Index;
      Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (if not Application_Metadata.Owns_Package (Context) then Caller = Main_Entity
        and then (Context.Protected_Object = Packages.No_Name or else Context.Main_Direct_Callees (R))
      else (for some P in 1 .. Procedures.Count =>
        Procedures.Items (P).First = Context.Routines (R).Name.First
        and then Procedures.Items (P).After = Context.Routines (R).Name.After
        and then May_Call_Procedure (Caller, P, Procedures, Context)));

   function Earlier_Printer
     (Name : Entity_Kind; P : Procedure_Bindings.Procedure_Index;
      Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (May_Call_Procedure (Name, P, Procedures, Context)
      and then Names.May_Output (Procedures.Items (P).Effects.Transitive_Uses)
      and then (Name = Main_Entity or else
        (Is_Local_Procedure (Name, Procedures)
         and then Names.May_Output (Procedures.Items (Name - Procedure_Entity_Base).Effects.Transitive_Uses))));

   function No_Effect_Text
     (Name : Entity_Kind; Source : String; Procedures : Procedure_Metadata) return String is
     (if not Is_Local_Procedure (Name, Procedures) then ""
      else (declare S : constant Procedure_Bindings.Signature := Procedures.Items (Name - Procedure_Entity_Base);
            begin (if not Source_Name_Valid (Source, S) then ""
                   else "subprogram " & Escaped_Quote & Source (S.First .. S.After - 1) & Escaped_Quote & " has no effect")));

   --  An unused scalar copy-back is advisory. Match a bare target name and
   --  the exact spelling of a source-declared procedure, keeping its safety
   --  checks and successful output-initialization witnesses independent.
   function Has_Writable_Formal
     (Procedures : Procedure_Metadata; Item : Procedure_Bindings.Signature) return Boolean is
     (Item.Count > 0 and then Item.Formal_First > 0
      and then Item.Formal_First <= Procedures.Parameter_Count
      and then Item.Count <= Procedures.Parameter_Count - Item.Formal_First + 1
      and then (for some I in Item.Formal_First .. Item.Formal_First + Item.Count - 1 =>
        Procedures.Parameters (I).Mode in Procedure_Bindings.Output | Procedure_Bindings.Input_Output));

   function Package_Output_Text
     (Source : String; Context : Application_Context;
      Routine : Packages.Routine_Index; State : Packages.State_Index) return String is
     (if not Context.Enabled or else Routine > Context.Routine_Count
        or else State > Context.State_Count
        or else not Packages.Valid_Name (Source, Context.Package_Name)
        or else not Packages.Valid_Name (Source, Context.Routines (Routine).Name)
        or else not Packages.Valid_Name (Source, Context.States (State)) then ""
      else Escaped_Quote &
        (if Application_Metadata.Owns_Package (Context) then
           Source (Context.States (State).First .. Context.States (State).After - 1)
         else Application_Metadata.Folded
           (Source (Context.Package_Name.First .. Context.Package_Name.After - 1) & "." &
            Source (Context.States (State).First .. Context.States (State).After - 1))) &
        Escaped_Quote & " is set by " & Escaped_Quote &
        Source (Context.Routines (Routine).Name.First .. Context.Routines (Routine).Name.After - 1) &
        Escaped_Quote & " but not used after the call");

   function Procedure_Output_Message
     (Text : String; Item : Span; Name : Entity_Kind; Source : String; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;
   function Procedure_Output_Message
     (Text : String; Item : Span; Name : Entity_Kind; Source : String; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     ((for some P in 1 .. Procedures.Count =>
        Source_Name_Valid (Source, Procedures.Items (P))
        and then ((May_Call_Procedure (Name, P, Procedures, Context)
          and then Has_Writable_Formal (Procedures, Procedures.Items (P))
          and then Initializer_Message (Text, Item,
            Call_Name => Source (Procedures.Items (P).First .. Procedures.Items (P).After - 1)))
          or else (Earlier_Printer (Name, P, Procedures, Context)
            and then Output_Message (Text, Item,
              Source (Procedures.Items (P).First .. Procedures.Items (P).After - 1), Context.IO_Loaded))))
      or else (Context.Enabled and then Packages.Valid_Name (Source, Context.Package_Name) and then
        (for some R in 1 .. Context.Routine_Count =>
          Context.Routines (R).Kind = Packages.Procedure_Routine
          and then May_Call_Package_Procedure (Name, R, Procedures, Context)
          and then Packages.Valid_Name (Source, Context.Routines (R).Name)
          and then
            ((Context.Routines (R).Has_Explicit_Output
              and then Initializer_Message (Text, Item,
                Call_Name => Source
                  (Context.Routines (R).Name.First .. Context.Routines (R).Name.After - 1)))
             or else (Name = Main_Entity and then not Application_Metadata.Owns_Package (Context)
               and then Context.Routines (R).May_Output
               and then Output_Message (Text, Item, Source
                 (Context.Routines (R).Name.First .. Context.Routines (R).Name.After - 1), Context.IO_Loaded))
             or else (for some S in 1 .. Context.State_Count =>
               S > Context.Protected_State_Count and then Context.Routines (R).May_Write (S)
               and then Packages.Valid_Name (Source, Context.States (S))
               and then String_Equal (Text, Item, Package_Output_Text (Source, Context, R, S)))))));

   --  All typed metadata is handled, including empty and malformed slices.
   --  Source membership supplies the stronger contiguous-pool invariant.
   function Output_Formal
     (Name : Entity_Kind; Index : Procedure_Bindings.Formal_Count;
      Procedures : Procedure_Metadata) return Boolean is
     (Is_Local_Procedure (Name, Procedures)
      and then Index in 1 .. Procedures.Parameter_Count
      and then Procedures.Parameters (Index).Mode = Procedure_Bindings.Output
      and then
        (declare Item : constant Procedure_Bindings.Signature :=
           Procedures.Items (Name - Procedure_Entity_Base);
         begin Item.Formal_First > 0 and then Item.Formal_First <= Procedures.Parameter_Count
           and then Item.Count > 0
           and then Item.Count <= Procedures.Parameter_Count - Item.Formal_First + 1
           and then Index >= Item.Formal_First and then Index - Item.Formal_First < Item.Count));

   function Required_Output
     (Index : Procedure_Bindings.Formal_Count; Procedures : Procedure_Metadata) return Boolean is
     (for some P in 1 .. Procedures.Count =>
        Output_Formal (Procedure_Entity_Base + P, Index, Procedures));

   function Source_Name_Valid
     (Source : String; Item : Procedure_Bindings.Formal) return Boolean is
     (Source'First = 1 and then Source'Length <= 4_096 and then Item.First >= 1 and then Item.First < Item.After
      and then Item.After <= Source'Length + 1);

   function Initialization_Message
     (Source : String; Item : Procedure_Bindings.Formal) return String is
     (if not Source_Name_Valid (Source, Item) then ""
      else "initialization of \""" & Source (Item.First .. Item.After - 1) & "\"" proved");

   function Initialization_Index_Model
     (Text : String; Message : Span; Source : String; Procedures : Procedure_Metadata;
      Name : Entity_Kind; Count : Procedure_Bindings.Formal_Count) return Procedure_Bindings.Formal_Count
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Count <= Procedures.Parameter_Count,
       Post => Initialization_Index_Model'Result <= Count,
       Subprogram_Variant => (Decreases => Count);
   function Initialization_Index_Model
     (Text : String; Message : Span; Source : String; Procedures : Procedure_Metadata;
      Name : Entity_Kind; Count : Procedure_Bindings.Formal_Count) return Procedure_Bindings.Formal_Count is
     (if Count = 0 then 0
      elsif Output_Formal (Name, Count, Procedures)
        and then Source_Name_Valid (Source, Procedures.Parameters (Count))
        and then String_Equal (Text, Message, Initialization_Message (Source, Procedures.Parameters (Count)))
      then Count
      else Initialization_Index_Model (Text, Message, Source, Procedures, Name, Count - 1));

   function Initialization_Index
     (Text : String; Message : Span; Source : String; Procedures : Procedure_Metadata;
      Name : Entity_Kind) return Procedure_Bindings.Formal_Count
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static => Initialization_Index'Result = Initialization_Index_Model
         (Text, Message, Source, Procedures, Name, Procedures.Parameter_Count))
   is
      Count : Procedure_Bindings.Formal_Count := Procedures.Parameter_Count;
   begin
      while Count > 0 loop
         pragma Loop_Invariant (Count <= Procedures.Parameter_Count);
         pragma Loop_Invariant (Static =>
           Initialization_Index_Model (Text, Message, Source, Procedures, Name, Procedures.Parameter_Count) =
           Initialization_Index_Model (Text, Message, Source, Procedures, Name, Count));
         pragma Loop_Variant (Decreases => Count);
         if Output_Formal (Name, Count, Procedures)
           and then Source_Name_Valid (Source, Procedures.Parameters (Count))
           and then String_Equal (Text, Message, Initialization_Message (Source, Procedures.Parameters (Count)))
         then return Count; end if;
         Count := Count - 1;
      end loop;
      return 0;
   end Initialization_Index;

   --  These flow advisories identify a declared formal, not a safety check.
   --  Like Output_Formal, the owner predicates are total over typed metadata,
   --  including empty or malformed slices of the shared parameter pool.
   function Procedure_Input_Formal
     (Name : Entity_Kind; Index : Procedure_Bindings.Formal_Count;
      Procedures : Procedure_Metadata; Only_Read : Boolean) return Boolean is
     (Is_Local_Procedure (Name, Procedures)
      and then Index in 1 .. Procedures.Parameter_Count
      and then (if Only_Read
        then Procedures.Parameters (Index).Mode = Procedure_Bindings.Input_Output
        else Procedures.Parameters (Index).Mode in Procedure_Bindings.Input | Procedure_Bindings.Input_Output)
      and then
        (declare Item : constant Procedure_Bindings.Signature :=
           Procedures.Items (Name - Procedure_Entity_Base);
         begin Item.Formal_First > 0 and then Item.Formal_First <= Procedures.Parameter_Count
           and then Item.Count > 0
           and then Item.Count <= Procedures.Parameter_Count - Item.Formal_First + 1
           and then Index >= Item.Formal_First and then Index - Item.Formal_First < Item.Count));

   --  Every admitted function formal has explicit mode in; the function
   --  metadata consequently has no mode field.
   function Function_Input_Formal
     (Name : Entity_Kind; Index : Function_Bindings.Formal_Count;
      Functions : Function_Metadata) return Boolean is
     (Is_Local_Function (Name, Functions)
      and then Index in 1 .. Functions.Parameter_Count
      and then
        (declare Item : constant Function_Bindings.Signature := Functions.Items (Name - Main_Entity);
         begin Item.Formal_First > 0 and then Item.Formal_First <= Functions.Parameter_Count
           and then Item.Count > 0
           and then Item.Count <= Functions.Parameter_Count - Item.Formal_First + 1
           and then Index >= Item.Formal_First and then Index - Item.Formal_First < Item.Count));

   function Formal_Name_Valid (Source : String; First, After : Natural) return Boolean is
     (Source'First = 1 and then Source'Length <= 4_096
      and then First >= 1 and then First < After and then After <= Source'Length + 1);

   function Formal_Advisory_Text
     (Source : String; First, After : Natural; Only_Read : Boolean) return String is
     (if not Formal_Name_Valid (Source, First, After) then ""
      elsif Only_Read then "\""" & Source (First .. After - 1) & "\"" is not modified, could be IN"
      else "unused initial value of \""" & Source (First .. After - 1) & "\""");

   function Formal_Advisory_Message
     (Text : String; Message : Span; Name : Entity_Kind; Source : String;
      Functions : Function_Metadata; Procedures : Procedure_Metadata;
      Only_Read : Boolean) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;
   function Formal_Advisory_Message
     (Text : String; Message : Span; Name : Entity_Kind; Source : String;
      Functions : Function_Metadata; Procedures : Procedure_Metadata;
      Only_Read : Boolean) return Boolean is
     ((for some I in 1 .. Procedures.Parameter_Count =>
        Procedure_Input_Formal (Name, I, Procedures, Only_Read)
        and then Formal_Name_Valid (Source, Procedures.Parameters (I).First, Procedures.Parameters (I).After)
        and then String_Equal (Text, Message, Formal_Advisory_Text
          (Source, Procedures.Parameters (I).First, Procedures.Parameters (I).After, Only_Read)))
      or else (not Only_Read and then
        (for some I in 1 .. Functions.Parameter_Count =>
          Function_Input_Formal (Name, I, Functions)
          and then Formal_Name_Valid (Source, Functions.Parameters (I).First, Functions.Parameters (I).After)
          and then String_Equal (Text, Message, Formal_Advisory_Text
            (Source, Functions.Parameters (I).First, Functions.Parameters (I).After, False)))));

   Reader_Duties : constant := Reader.Duty'Pos (Reader.Duty'Last);
   subtype List_Kind is Natural range
     0 .. 27 + Reader_Duties + Function_Bindings.Max_Functions + Procedure_Bindings.Max_Formals;
   Checks : constant List_Kind := 0;
   Main_Checks : constant List_Kind := 1;
   Binding_Diagnostics : constant List_Kind := 2;
   Argument_Diagnostics : constant List_Kind := 3;
   Assignment_Diagnostics : constant List_Kind := 4;
   Selected_Diagnostics : constant List_Kind := 5;
   Main_Advisories : constant List_Kind := 6;
   References : constant List_Kind := 7;
   Postconditions : constant List_Kind := 8;
   Put_Postconditions : constant List_Kind := 9;
   Argument_Postconditions : constant List_Kind := 10;
   subtype Termination_Witness is List_Kind range 11 .. 10 + Function_Bindings.Max_Functions;
   Initialization_Witness_Base : constant List_Kind := Termination_Witness'Last;
   Ceiling_Witness : constant List_Kind := List_Kind'Last - 16 - Reader_Duties;
   subtype Initialization_Witness is List_Kind range Initialization_Witness_Base + 1 .. Ceiling_Witness - 1;
   subtype Worker_Witness is List_Kind range Ceiling_Witness + 1 .. Ceiling_Witness + 9;
   Request_Witness : constant List_Kind := Worker_Witness'Last + 1;
   Candidate_Witness : constant List_Kind := Worker_Witness'Last + 2;
   subtype Local_Witness is List_Kind range Request_Witness .. Candidate_Witness;
   subtype Reader_Witness is List_Kind range Local_Witness'Last + 1 .. Local_Witness'Last + Reader_Duties;
   subtype Reader_Flow_Witness is Reader_Witness range
     Reader_Witness'First .. Local_Witness'Last + Reader.Duty'Pos (Reader.Flow_Duty'Last);
   subtype Reader_Proof_Witness is Reader_Witness range Reader_Flow_Witness'Last + 1 .. Reader_Witness'Last;
   subtype Exact_Witness is List_Kind range Termination_Witness'First .. Reader_Witness'Last;
   Reader_Flow : constant List_Kind := Reader_Witness'Last + 1;
   Reader_Proof : constant List_Kind := Reader_Witness'Last + 2;
   First_Action_Clean : constant List_Kind := List_Kind'Last - 2;
   Second_Action_Clean : constant List_Kind := List_Kind'Last - 1;
   Third_Action_Clean : constant List_Kind := List_Kind'Last;

   --  Reserve two declaration checks per worker, followed by five
   --  sites on the timed body. Resolve the original dots and operators.
   function Time_Slot
     (Source : String; Context : Application_Context; Line, Column : Coordinate) return Natural is
     (declare
        T : constant Task_Reports.Tasks.Periodic_Sites := Context.Workers.Items (Timed_Worker (Context)).Timing;
        Site : constant Natural := Application_Metadata.Position_At
          (Source, Context.Source_Units (Application_Metadata.Units.Package_Body), Line, Column);
      begin
        (if Site = 0 then 0
         elsif Site = T.Milliseconds then 1
         elsif Site = T.Margin_Minus then 2
         elsif Site = T.Seconds then 3
         elsif Site = T.Period_Minus then 4
         elsif Site = T.Addition then 5
         else 0));

   function Worker_Witness_Count (Context : Application_Context) return Natural is
     (if Application_Metadata.Owns_Package (Context) then
        2 * Context.Workers.Count + (if Periodic (Context) then 5 else 0)
      else 0)
     with Post => Worker_Witness_Count'Result <= 9;

   --  Main_Checks validates both coordinates, owner, rule and status.
   --  The list scan separately requires exactly one witness per slot.
   function Worker_Proof
     (Kind : Worker_Witness; Name : Entity_Kind; Ceiling, Nontermination : Boolean;
      Line, Column : Coordinate; Source : String; Context : Application_Context) return Boolean is
     (if Periodic (Context) and then Kind > Ceiling_Witness + 2 * Context.Workers.Count then
        Time_Owner (Name, Context) and then not Ceiling and then not Nontermination
        and then Time_Slot (Source, Context, Line, Column) = Kind - Ceiling_Witness - 2 * Context.Workers.Count
      else Kind <= Ceiling_Witness + 4 and then Name = Protected_Entity + (Kind - Ceiling_Witness + 1) / 2
        and then (if (Kind - Ceiling_Witness) mod 2 = 1 then Ceiling else Nontermination));

   subtype Main_Diagnostics is List_Kind range Binding_Diagnostics .. Selected_Diagnostics;

   function Flow_List (Kind : Audit_Kind) return List_Kind is
     (case Kind is
        when Static_Main | Static_Eliminated => Binding_Diagnostics,
        when Argument_Main | Argument_Eliminated => Argument_Diagnostics,
        when Assigned_Main | Assigned_Eliminated | Input_Audit => Assignment_Diagnostics,
        when Reader_Body => Reader_Flow,
        when Selected_Main | Selected_Eliminated => Selected_Diagnostics,
        when others => Checks);

   --  Worker private storage is declared in the body. A local and
   --  a procedure formal may share a spelling, but never an owner or
   --  physical declaration. Resolve the owner and point before checking
   --  the producer's exact message.
   function Local_Slot
     (Name : Entity_Kind; Line, Column : Coordinate; Source : String; Context : Application_Context) return List_Kind
     with Post => (Static => Local_Slot'Result = Checks or else Local_Slot'Result in Local_Witness)
   is
      Position : Natural;
   begin
      if Name not in Worker_Entity or else not Application_Metadata.Owns_Package (Context)
        or else not Task_Reports.Computing (Context, Name - Protected_Entity)
      then return Checks; end if;
      Position := Application_Metadata.Position_At
        (Source, Context.Source_Units (Application_Metadata.Units.Package_Body), Line, Column);
      if Position = 0 then return Checks; end if;
      if Position = Context.Workers.Items (Name - Protected_Entity).Scalar.Request.First then
         return Request_Witness;
      elsif Position = Context.Workers.Items (Name - Protected_Entity).Scalar.Candidate.First then
         return Candidate_Witness;
      else
         return Checks;
      end if;
   end Local_Slot;

   function Local_Initialization_Message
     (Slot : List_Kind; Source : String; Context : Application_Context) return String
   is
      Index : constant Task_Reports.Tasks.Worker_Index :=
        (if Task_Reports.Computing (Context, 1) then 1 else 2);
      Local : constant Packages.Name_Span :=
        (if Slot = Request_Witness then Context.Workers.Items (Index).Scalar.Request
         else Context.Workers.Items (Index).Scalar.Candidate);
   begin
      if Slot not in Local_Witness or else not Packages.Valid_Name (Source, Local) then return ""; end if;
      return "initialization of " & Escaped_Quote & Source (Local.First .. Local.After - 1) & Escaped_Quote & " proved";
   end Local_Initialization_Message;

   --  Match the declaration chosen by the message and procedure owner, not
   --  the location of the assignment or the body copy of the formal.
   function Initialization_Site
     (Index : Procedure_Bindings.Formal_Count; Line, Column : Coordinate;
      Source : String; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (Index in 1 .. Procedures.Parameter_Count
      and then (not Context.Enabled or else Context.Protected_Object = Packages.No_Name
        or else (Procedures.Parameters (Index).First /= 0 and then
          Application_Metadata.Position_At
            (Source, Context.Source_Units
               ((if Application_Metadata.Owns_Package (Context) then Application_Metadata.Units.Package_Specification
                else Application_Metadata.Units.Main_Body)), Line, Column) = Procedures.Parameters (Index).First)));

   function Termination_Policy (Text : String; Item, Entities : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;
   function Termination_Policy (Text : String; Item, Entities : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (declare Name : constant Entity_Kind := Entity_Name_Spec
        (Text, Referenced_Entity_Spec (Text, Entities, Field_Spec (Text, Item, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      begin Is_Local_Function (Name, Functions)
        and then String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Atom_SUBPROGRAM_TERMINATION)
        and then String_Equal (Text, Field_Spec (Text, Item, JSON_severity), Atom_info)
        and then String_Equal (Text, Field_Spec (Text, Item, JSON_how_proved), JSON_flow)
        and then String_Equal (Text, Field_Spec (Text, Item, JSON_file), Application_Metadata.Declaration_File (Source, Context))
        and then Positive_Number (Text, Field_Spec (Text, Item, JSON_line))
        and then Positive_Number (Text, Field_Spec (Text, Item, JSON_col))
        and then Declaration_Site
          (Name, Coordinate_Value (Text, Field_Spec (Text, Item, JSON_line)),
           Coordinate_Value (Text, Field_Spec (Text, Item, JSON_col)), Source, Functions, Procedures, Context)
        and then String_Equal
          (Text, Field_Spec (Text, Field_Spec (Text, Item, JSON_message), JSON_text),
           Termination_Message (Name, Source => Source, Functions => Functions))
        and then Field_Spec (Text, Item, JSON_justification) = Missing
        and then Field_Spec (Text, Item, JSON_justified) = Missing
        and then Field_Spec (Text, Item, JSON_suppressed) = Missing
        and then Field_Spec (Text, Item, JSON_annot_kind) = Missing
        and then Field_Spec (Text, Item, JSON_justif_msg) = Missing);

   function Termination_OK (Text : String; Item, Entities : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static => Termination_OK'Result = Termination_Policy (Text, Item, Entities, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context))
   is
      Name : constant Entity_Kind := Entity_Name
        (Text, Referenced_Entity (Text, Entities, Field (Text, Item, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
   begin
      return Is_Local_Function (Name, Functions)
        and then String_Equal (Text, Field (Text, Item, JSON_rule), Atom_SUBPROGRAM_TERMINATION)
        and then String_Equal (Text, Field (Text, Item, JSON_severity), Atom_info)
        and then String_Equal (Text, Field (Text, Item, JSON_how_proved), JSON_flow)
        and then String_Equal (Text, Field (Text, Item, JSON_file), Application_Metadata.Declaration_File (Source, Context))
        and then Positive_Number (Text, Field (Text, Item, JSON_line))
        and then Positive_Number (Text, Field (Text, Item, JSON_col))
        and then Declaration_Site
          (Name, Coordinate_Value (Text, Field (Text, Item, JSON_line)),
           Coordinate_Value (Text, Field (Text, Item, JSON_col)), Source, Functions, Procedures, Context)
        and then String_Equal
          (Text, Field (Text, Field (Text, Item, JSON_message), JSON_text),
           Termination_Message (Name, Source => Source, Functions => Functions))
        and then Field (Text, Item, JSON_justification) = Missing
        and then Field (Text, Item, JSON_justified) = Missing
        and then Field (Text, Item, JSON_suppressed) = Missing
        and then Field (Text, Item, JSON_annot_kind) = Missing
        and then Field (Text, Item, JSON_justif_msg) = Missing;
   end Termination_OK;

   function Initialization_Policy (Text : String; Item, Entities : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;
   function Initialization_Policy (Text : String; Item, Entities : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (declare Name : constant Entity_Kind := Entity_Name_Spec
        (Text, Referenced_Entity_Spec (Text, Entities, Field_Spec (Text, Item, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
        Slot : constant List_Kind := Local_Slot
          (Name, Coordinate_Value (Text, Field_Spec (Text, Item, JSON_line)),
           Coordinate_Value (Text, Field_Spec (Text, Item, JSON_col)), Source, Context);
      begin (if Slot in Local_Witness then
          String_Equal (Text, Field_Spec (Text, Item, JSON_file), Application_Metadata.Implementation_File (Source, Context))
          and then String_Equal (Text, Field_Spec (Text, Field_Spec (Text, Item, JSON_message), JSON_text),
            Local_Initialization_Message (Slot, Source, Context))
        else Initialization_Site
          (Initialization_Index_Model
             (Text, Field_Spec (Text, Field_Spec (Text, Item, JSON_message), JSON_text),
              Source, Procedures, Name, Procedures.Parameter_Count),
           Coordinate_Value (Text, Field_Spec (Text, Item, JSON_line)),
           Coordinate_Value (Text, Field_Spec (Text, Item, JSON_col)), Source, Procedures, Context)
        and then String_Equal (Text, Field_Spec (Text, Item, JSON_file), Application_Metadata.Declaration_File (Source, Context)))
        and then String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Atom_UNINITIALIZED)
        and then String_Equal (Text, Field_Spec (Text, Item, JSON_severity), Atom_info)
        and then String_Equal (Text, Field_Spec (Text, Item, JSON_how_proved), JSON_flow)
        and then Positive_Number (Text, Field_Spec (Text, Item, JSON_line))
        and then Positive_Number (Text, Field_Spec (Text, Item, JSON_col))
        and then Field_Spec (Text, Item, JSON_justification) = Missing
        and then Field_Spec (Text, Item, JSON_justified) = Missing
        and then Field_Spec (Text, Item, JSON_suppressed) = Missing
        and then Field_Spec (Text, Item, JSON_annot_kind) = Missing
        and then Field_Spec (Text, Item, JSON_justif_msg) = Missing);

   function Initialization_OK (Text : String; Item, Entities : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static => Initialization_OK'Result = Initialization_Policy (Text, Item, Entities, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context))
   is
      Name : constant Entity_Kind := Entity_Name
        (Text, Referenced_Entity (Text, Entities, Field (Text, Item, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      Slot : constant List_Kind := Local_Slot
        (Name, Coordinate_Value (Text, Field (Text, Item, JSON_line)),
         Coordinate_Value (Text, Field (Text, Item, JSON_col)), Source, Context);
   begin
      return (if Slot in Local_Witness then
          String_Equal (Text, Field (Text, Item, JSON_file), Application_Metadata.Implementation_File (Source, Context))
          and then String_Equal (Text, Field (Text, Field (Text, Item, JSON_message), JSON_text),
            Local_Initialization_Message (Slot, Source, Context))
        else Initialization_Site
          (Initialization_Index
             (Text, Field (Text, Field (Text, Item, JSON_message), JSON_text),
              Source, Procedures, Name),
           Coordinate_Value (Text, Field (Text, Item, JSON_line)),
           Coordinate_Value (Text, Field (Text, Item, JSON_col)), Source, Procedures, Context)
        and then String_Equal (Text, Field (Text, Item, JSON_file), Application_Metadata.Declaration_File (Source, Context)))
        and then String_Equal (Text, Field (Text, Item, JSON_rule), Atom_UNINITIALIZED)
        and then String_Equal (Text, Field (Text, Item, JSON_severity), Atom_info)
        and then String_Equal (Text, Field (Text, Item, JSON_how_proved), JSON_flow)
        and then Positive_Number (Text, Field (Text, Item, JSON_line))
        and then Positive_Number (Text, Field (Text, Item, JSON_col))
        and then Field (Text, Item, JSON_justification) = Missing
        and then Field (Text, Item, JSON_justified) = Missing
        and then Field (Text, Item, JSON_suppressed) = Missing
        and then Field (Text, Item, JSON_annot_kind) = Missing
        and then Field (Text, Item, JSON_justif_msg) = Missing;
   end Initialization_OK;

   --  Both subprogram views carry the shared package formal pool.
   --  Only the publishing procedure and the ordinary function have
   --  input formals in a scalar worker package.
   function Scalar_Input
     (Name : Entity_Kind; Procedures : Procedure_Metadata) return Procedure_Bindings.Formal is
     (if Name = Procedure_Entity_Base + 3 then Procedures.Parameters (2)
      elsif Name = Main_Entity + 1 then Procedures.Parameters (3)
      else Procedure_Bindings.Empty_Formal);

   function Unused_Scalar_Input
     (Name : Entity_Kind; Source : String; Procedures : Procedure_Metadata) return String
   is
      Item : constant Procedure_Bindings.Formal := Scalar_Input (Name, Procedures);
   begin
      if not Source_Name_Valid (Source, Item) then return ""; end if;
      return "unused variable " & Escaped_Quote & Source (Item.First .. Item.After - 1) & Escaped_Quote;
   end Unused_Scalar_Input;

   --  The message clause is shared by runtime and text-model record checks.
   --  All list kinds, entity identifiers and typed metadata remain permitted.
   --  Share the empty actual with the mixed lemma when abstracting classifiers.
   function Diagnostic_Message
     (Text : String; Rule, Message, File : Span; Kind : List_Kind; Name : Entity_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;
   function Diagnostic_Message
     (Text : String; Rule, Message, File : Span; Kind : List_Kind; Name : Entity_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     ((String_Equal (Text, File, Application_Metadata.Declaration_File (Source, Context))
       and then
         ((String_Equal (Text, Rule, Atom_UNUSED_VARIABLE)
           and then Is_Local_Subprogram (Name, Functions, Procedures)
           and then (if Task_Reports.Scalar (Context) then
             String_Equal (Text, Message, Unused_Scalar_Input (Name, Source, Procedures))
           else Initializer_Message (Text, Message, True, Call_Name => Atom_Empty)))
          or else (String_Equal (Text, Rule, Atom_INOUT_ONLY_READ)
            and then Formal_Advisory_Message (Text, Message, Name, Source, Functions, Procedures, True))
          or else (String_Equal (Text, Rule, Atom_UNUSED_INITIAL_VALUE)
            and then Formal_Advisory_Message (Text, Message, Name, Source, Functions, Procedures, False))
          or else (String_Equal (Text, Rule, Atom_INEFFECTIVE)
            and then No_Effect_Text (Name, Source, Procedures)'Length > 0
            and then String_Equal (Text, Message, No_Effect_Text (Name, Source, Procedures)))))
      or else (String_Equal (Text, File, Application_Metadata.Implementation_File (Source, Context))
        and then
          ((String_Equal (Text, Rule, Atom_INEFFECTIVE)
            and then
              (Initializer_Message (Text, Message, Call_Name => Atom_Empty)
               or else (Context.With_Input and then Name = Main_Entity
                 and then Initializer_Message (Text, Message, Call_Name => Read_Line_Name))
               or else (Caller_Uses (Name, Procedures, Context) (Names.Output_Call)
                 and then Output_Message (Text, Message, Put_Line_Name, Context.IO_Loaded))
               or else (Caller_Uses (Name, Procedures, Context) (Names.Partial_Output_Call)
                 and then Output_Message (Text, Message, Put_Name, Context.IO_Loaded))
               or else Procedure_Output_Message (Text, Message, Name, Source, Procedures, Context)
               or else (Kind in Assignment_Diagnostics | Selected_Diagnostics
                 and then String_Equal (Text, Message, Atom_unused_assignment))
               or else String_Equal (Text, Message, Atom_statement_no_effect)))
           or else (String_Equal (Text, Rule, Atom_DEAD_CODE)
             and then String_Equal (Text, Message, Atom_statement_unreachable)))));

   type Application_Check_Kind is
     (Unknown_Check, Range_Check, Length_Check, Overflow_Check, Division_Check, Index_Check, Ceiling_Check, Task_Termination_Check);

   function Check_Rule (Text : String; Rule : Span) return Application_Check_Kind is
     (if String_Equal (Text, Rule, Atom_VC_RANGE_CHECK) then Range_Check
      elsif String_Equal (Text, Rule, Atom_VC_LENGTH_CHECK) then Length_Check
      elsif String_Equal (Text, Rule, Atom_VC_OVERFLOW_CHECK) then Overflow_Check
      elsif String_Equal (Text, Rule, Atom_VC_DIVISION_CHECK) then Division_Check
      elsif String_Equal (Text, Rule, Atom_VC_INDEX_CHECK) then Index_Check
      elsif String_Equal (Text, Rule, Atom_VC_Ceiling) then Ceiling_Check
      elsif String_Equal (Text, Rule, Atom_VC_Task_Termination) then Task_Termination_Check
      else Unknown_Check)
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   Ceiling_Message_Prefix : constant String :=
     "ceiling priority protocol is respected for " & Escaped_Quote;

   --  GNAT formats names in diagnostic messages independently of their source
   --  casing. Keep the producer phrase exact and compare the Ada name folded.
   function Ceiling_Message (Source : String; Context : Application_Context) return String is
     (Ceiling_Message_Prefix &
        Application_Metadata.Protected_Name (Source, Context) & Escaped_Quote);

   --  The entity in the report is a claim. A package or ordinary routine
   --  cannot take ownership of a check within the singleton's source spans.
   function Outside_Protected_Sites
     (At_Body : Boolean; Line, Column : Coordinate; Source : String; Context : Application_Context)
      return Boolean is
     (if not Application_Metadata.Owns_Package (Context) or else Context.Protected_Object = Packages.No_Name
      then True
      else (declare Position : constant Natural := Application_Metadata.Position_At
          (Source, Context.Source_Units
             ((if At_Body then Application_Metadata.Units.Package_Body
              else Application_Metadata.Units.Package_Specification)), Line, Column);
        begin Position /= 0 and then
          (if At_Body then
             (for all I in 1 .. Context.Protected_Routine_Count =>
                Position < Context.Routines (I).Body_Range.First or else Position >= Context.Routines (I).Body_Range.After)
           else
             Position < Context.Protected_Object.First
             or else Position >= Context.Protected_Spec_End.After)));

   function Application_Check_Site
     (Rule : Application_Check_Kind; Owner : Entity_Kind; At_Body, At_Spec, Exact_Ceiling,
      Exact_Nontermination, Exact_Range, Status_Unknown, Check_At_Body, Check_At_Spec : Boolean;
      Line, Column, Check_Line, Check_Column : Coordinate; Source : String; Functions : Function_Metadata;
      Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (if Rule = Unknown_Check then False
      elsif Context.With_Input then
        Owner = Main_Entity and then At_Body and then Check_At_Body
        and then Rule = Range_Check and then Exact_Range and then Status_Unknown
        and then Line > 0 and then Column > 0 and then Line = Check_Line and then Column = Check_Column
      elsif Context.Workers.Count > 0 and then
        (Owner = Main_Entity or else not Status_Unknown or else At_Body /= Check_At_Body
         or else At_Spec /= Check_At_Spec or else Line /= Check_Line or else Column /= Check_Column)
      then False
      elsif Owner in Worker_Entity then
        Application_Metadata.Owns_Package (Context) and then Owner <= Protected_Entity + Context.Workers.Count
        and then (if Rule = Range_Check then
                    Time_Owner (Owner, Context) and then At_Body and then Exact_Range
                    and then Time_Slot (Source, Context, Line, Column) /= 0
                  else At_Spec and then Declaration_Site (Owner, Line, Column, Source, Functions, Procedures, Context)
                    and then ((Rule = Ceiling_Check and then Exact_Ceiling)
                              or else (Rule = Task_Termination_Check and then Exact_Nontermination)))
      elsif Rule = Task_Termination_Check then False
      elsif Rule = Ceiling_Check then
        Context.Enabled and then Context.Scope = Application_Metadata.Main_Report
        and then Context.Ceiling = Application_Metadata.Required and then Owner = Main_Entity
        and then Exact_Ceiling and then Status_Unknown and then At_Body and then Declaration_Site
          (Owner, Line, Column, Source, Functions, Procedures, Context)
      elsif Owner = Protected_Entity then
        Application_Metadata.Owns_Package (Context) and then At_Spec
        and then Rule in Range_Check | Overflow_Check
        and then (declare Position : constant Natural := Application_Metadata.Position_At
           (Source, Context.Source_Units (Application_Metadata.Units.Package_Specification), Line, Column);
         begin Position /= 0 and then (for some I in 1 .. Context.Protected_State_Count =>
           Position >= Context.Integer_Initializers (I).First and then Position < Context.Integer_Initializers (I).After))
      elsif Is_Protected_Operation (Owner, Functions, Procedures, Context) then
        Application_Metadata.Owns_Package (Context) and then At_Body
        and then Rule in Range_Check | Overflow_Check | Division_Check
        and then (declare Position : constant Natural := Application_Metadata.Position_At
           (Source, Context.Source_Units (Application_Metadata.Units.Package_Body), Line, Column);
         begin Position /= 0 and then (for some I in 1 .. Context.Protected_Routine_Count =>
           Context.Routines (I).Name.First = Declaration_Position (Owner, Functions, Procedures, Context)
           and then Position >= Context.Routines (I).Body_Range.First
           and then Position < Context.Routines (I).Body_Range.After))
      elsif Task_Reports.Scalar (Context) then
        Application_Metadata.Owns_Package (Context) and then At_Body
        and then Owner = Main_Entity + 1 and then Is_Local_Function (Owner, Functions)
        and then Rule in Range_Check | Overflow_Check | Division_Check
        and then (declare Position : constant Natural := Application_Metadata.Position_At
           (Source, Context.Source_Units (Application_Metadata.Units.Package_Body), Line, Column);
         begin Position /= 0 and then Position >= Context.Routines (4).Body_Range.First
           and then Position < Context.Routines (4).Body_Range.After)
      else Is_Application_Entity (Owner, Functions, Procedures)
        and then (At_Body or else (Application_Metadata.Owns_Package (Context) and then At_Spec))
        and then Outside_Protected_Sites (At_Body, Line, Column, Source, Context));

   function Task_Diagnostic_Site
     (Owner : Entity_Kind; At_Body, At_Spec, Formal_Advisory : Boolean; Line, Column : Coordinate;
      Source : String; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
   is
      Routine : Packages.Routine_Index;
      Position : Natural;
   begin
      if Context.Workers.Count = 0 then return True; end if;
      if not Application_Metadata.Owns_Package (Context) then return False; end if;
      if Owner in Procedure_Entity_Base + 1 .. Procedure_Entity_Base + Context.Protected_Routine_Count then
         Routine := Owner - Procedure_Entity_Base;
      elsif Task_Reports.Scalar (Context) and then Owner = Main_Entity + 1 then
         Routine := 4;
      else
         return False;
      end if;
      Position := Application_Metadata.Position_At
        (Source, Context.Source_Units
          ((if At_Body then Application_Metadata.Units.Package_Body
           else Application_Metadata.Units.Package_Specification)), Line, Column);
      if Position = 0 then return False; end if;
      if At_Body then
         return Position >= Context.Routines (Routine).Body_Range.First
           and then Position < Context.Routines (Routine).Body_Range.After;
      elsif At_Spec and then Task_Reports.Scalar (Context) and then Formal_Advisory then
         return Position = Scalar_Input (Owner, Procedures).First;
      else
         return At_Spec and then Position = Context.Routines (Routine).Name.First;
      end if;
   end Task_Diagnostic_Site;

   --  The aggregate flow/proof passes validate every row, including
   --  its owner and provenance. Independent exact witnesses reject both
   --  a missing check and a duplicate in place of another site.
   function Reader_Policy (Text : String; Item, Entities : Span; Kind : List_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     return Boolean
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;
   function Reader_Policy (Text : String; Item, Entities : Span; Kind : List_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     return Boolean is
     (declare Line : constant Coordinate := Coordinate_Value (Text, Field_Spec (Text, Item, JSON_line));
                 Column : constant Coordinate := Coordinate_Value (Text, Field_Spec (Text, Item, JSON_col));
                 Site : constant Reader.Duty := Reader.Site
                   (Line, Column, String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Reader.Preservation));
          begin
            (if Kind in Reader_Witness then Kind = Local_Witness'Last + Reader.Duty'Pos (Site)
             else
               (if Kind = Reader_Flow then
                  Site in Reader.Flow_Duty and then String_Equal (Text, Field_Spec (Text, Item, JSON_how_proved), JSON_flow)
                else
                  Site in Reader.Proof_Duty and then String_Equal (Text, Field_Spec (Text, Item, JSON_how_proved), Atom_prover)
                  and then String_Equal (Text, Field_Spec (Text, Item, JSON_check_file), Reader.File (Site))
                  and then Coordinate_Value (Text, Field_Spec (Text, Item, JSON_check_line)) = Line
                  and then Coordinate_Value (Text, Field_Spec (Text, Item, JSON_check_col)) = Column)
               and then Entity_Name_Spec
                 (Text, Referenced_Entity_Spec (Text, Entities, Field_Spec (Text, Item, JSON_entity)),
                  Source, Functions, Procedures, Context) = Read_Line
               and then String_Equal (Text, Field_Spec (Text, Item, JSON_file), Reader.File (Site))
               and then String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Reader.Rule (Site))
               and then String_Equal (Text, Field_Spec (Text, Field_Spec (Text, Item, JSON_message), JSON_text), Reader.Message (Site))
               and then String_Equal (Text, Field_Spec (Text, Item, JSON_severity), Atom_info)
               and then String_Equal (Text, Field_Spec (Text, Field_Spec (Text, Item, JSON_unproved_status), JSON_status), Atom_unknown)
               and then Field_Spec (Text, Item, JSON_justification) = Missing
               and then Field_Spec (Text, Item, JSON_justified) = Missing
               and then Field_Spec (Text, Item, JSON_suppressed) = Missing
               and then Field_Spec (Text, Item, JSON_annot_kind) = Missing
               and then Field_Spec (Text, Item, JSON_justif_msg) = Missing));

   function Reader_OK (Text : String; Item, Entities : Span; Kind : List_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     return Boolean
     with Global => null, Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static => Reader_OK'Result = Reader_Policy (Text, Item, Entities, Kind, Source, Functions, Procedures, Context))
   is
   begin
      return (declare Line : constant Coordinate := Coordinate_Value (Text, Field (Text, Item, JSON_line));
                 Column : constant Coordinate := Coordinate_Value (Text, Field (Text, Item, JSON_col));
                 Site : constant Reader.Duty := Reader.Site
                   (Line, Column, String_Equal (Text, Field (Text, Item, JSON_rule), Reader.Preservation));
          begin
            (if Kind in Reader_Witness then Kind = Local_Witness'Last + Reader.Duty'Pos (Site)
             else
               (if Kind = Reader_Flow then
                  Site in Reader.Flow_Duty and then String_Equal (Text, Field (Text, Item, JSON_how_proved), JSON_flow)
                else
                  Site in Reader.Proof_Duty and then String_Equal (Text, Field (Text, Item, JSON_how_proved), Atom_prover)
                  and then String_Equal (Text, Field (Text, Item, JSON_check_file), Reader.File (Site))
                  and then Coordinate_Value (Text, Field (Text, Item, JSON_check_line)) = Line
                  and then Coordinate_Value (Text, Field (Text, Item, JSON_check_col)) = Column)
               and then Entity_Name
                 (Text, Referenced_Entity (Text, Entities, Field (Text, Item, JSON_entity)),
                  Source, Functions, Procedures, Context) = Read_Line
               and then String_Equal (Text, Field (Text, Item, JSON_file), Reader.File (Site))
               and then String_Equal (Text, Field (Text, Item, JSON_rule), Reader.Rule (Site))
               and then String_Equal (Text, Field (Text, Field (Text, Item, JSON_message), JSON_text), Reader.Message (Site))
               and then String_Equal (Text, Field (Text, Item, JSON_severity), Atom_info)
               and then String_Equal (Text, Field (Text, Field (Text, Item, JSON_unproved_status), JSON_status), Atom_unknown)
               and then Field (Text, Item, JSON_justification) = Missing
               and then Field (Text, Item, JSON_justified) = Missing
               and then Field (Text, Item, JSON_suppressed) = Missing
               and then Field (Text, Item, JSON_annot_kind) = Missing
               and then Field (Text, Item, JSON_justif_msg) = Missing));
   end Reader_OK;

   function Record_Policy (Text : String; Item, Entities : Span; Kind : List_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope)
     return Boolean
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function Record_Policy (Text : String; Item, Entities : Span; Kind : List_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope)
     return Boolean is
     (if Kind = References then Reference_Policy (Text, Entities, Item, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope)
      elsif Kind in Reader_Flow | Reader_Proof | Reader_Witness then
        Reader_Policy (Text, Item, Entities, Kind, Source, Functions, Procedures, Context)
      elsif Kind in First_Action_Clean | Second_Action_Clean | Third_Action_Clean then
        Entity_Name_Spec (Text, Referenced_Entity_Spec
             (Text, Entities, Field_Spec (Text, Item, JSON_entity)), Source, Functions, Procedures, Context) /=
          Procedure_Entity_Base + (if Kind = First_Action_Clean then 1 elsif Kind = Second_Action_Clean then 2 else 3)
      elsif Kind in Worker_Witness then
        Worker_Proof
          (Kind, Entity_Name_Spec (Text, Referenced_Entity_Spec
             (Text, Entities, Field_Spec (Text, Item, JSON_entity)), Source, Functions, Procedures, Context),
           String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Atom_VC_Ceiling),
           String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Atom_VC_Task_Termination),
           Coordinate_Value (Text, Field_Spec (Text, Item, JSON_line)),
           Coordinate_Value (Text, Field_Spec (Text, Item, JSON_col)), Source, Context)
      elsif Kind in Local_Witness then
        String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Atom_UNINITIALIZED)
        and then Local_Slot
          (Entity_Name_Spec (Text, Referenced_Entity_Spec
             (Text, Entities, Field_Spec (Text, Item, JSON_entity)), Source, Functions, Procedures, Context),
           Coordinate_Value (Text, Field_Spec (Text, Item, JSON_line)),
           Coordinate_Value (Text, Field_Spec (Text, Item, JSON_col)), Source, Context) = Kind
      elsif Kind = Ceiling_Witness then
        String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Atom_VC_Ceiling)
      elsif Kind in Termination_Witness then
        String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Atom_SUBPROGRAM_TERMINATION)
        and then Entity_Name_Spec (Text, Referenced_Entity_Spec
          (Text, Entities, Field_Spec (Text, Item, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) =
            Main_Entity + Kind - Argument_Postconditions
      elsif Kind in Initialization_Witness then
        String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Atom_UNINITIALIZED)
        and then Initialization_Index_Model
          (Text, Field_Spec (Text, Field_Spec (Text, Item, JSON_message), JSON_text), Source, Procedures,
           Entity_Name_Spec (Text, Referenced_Entity_Spec (Text, Entities, Field_Spec (Text, Item, JSON_entity)),
             Source => Source, Functions => Functions, Procedures => Procedures, Context => Context), Procedures.Parameter_Count) =
          Kind - Initialization_Witness_Base
      elsif Kind = Main_Advisories then
        (Context.Workers.Count = 0 or else
          (Application_Metadata.Owns_Package (Context)
           and then String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Atom_operator_reassociation)))
        and then (not Application_Metadata.Owns_Package (Context)
          or else not String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Atom_array_initialization))
        and then String_Equal (Text, Field_Spec (Text, Item, JSON_severity), Atom_warning)
        and then String_Equal (Text, Field_Spec (Text, Item, JSON_how_proved), Atom_trivial)
        and then String_Equal (Text, Field_Spec (Text, Item, JSON_file), Application_Metadata.Implementation_File (Source, Context))
        and then Positive_Number (Text, Field_Spec (Text, Item, JSON_line))
        and then Positive_Number (Text, Field_Spec (Text, Item, JSON_col))
        and then
          ((String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Atom_imprecise_image)
            and then Image_Message (Text, Field_Spec
              (Text, Field_Spec (Text, Item, JSON_message), JSON_text)))
           or else
             (String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Atom_array_initialization)
              and then String_Equal (Text, Field_Spec
                (Text, Field_Spec (Text, Item, JSON_message), JSON_text), Atom_array_initialization_message))
           or else
             (String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Atom_operator_reassociation)
              and then String_Equal (Text, Field_Spec
                (Text, Field_Spec (Text, Item, JSON_message), JSON_text), Atom_operator_reassociation_message)))
        and then String_Equal (Text, Field_Spec
          (Text, Field_Spec (Text, Item, JSON_unproved_status), JSON_status), Atom_unknown)
        and then Empty_Object_Spec (Text, Field_Spec (Text, Item, JSON_check_tree))
        and then String_Equal (Text, Field_Spec (Text, Item, JSON_suppressed), Atom_Empty)
        and then Field_Spec (Text, Item, JSON_entity) = Missing
        and then Field_Spec (Text, Item, JSON_justification) = Missing
        and then Field_Spec (Text, Item, JSON_justified) = Missing
        and then Field_Spec (Text, Item, JSON_annot_kind) = Missing
        and then Field_Spec (Text, Item, JSON_justif_msg) = Missing
      elsif Kind in Main_Diagnostics then
        (not (Task_Reports.Scalar (Context) or else Context.With_Input) or else
          String_Equal (Text, Field_Spec (Text, Field_Spec (Text, Item, JSON_unproved_status), JSON_status), Atom_unknown))
        and then (Termination_Policy (Text, Item, Entities, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) or else
        Initialization_Policy (Text, Item, Entities, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) or else
        (String_Equal (Text, Field_Spec (Text, Item, JSON_severity), Atom_warning)
        and then String_Equal (Text, Field_Spec (Text, Item, JSON_how_proved), JSON_flow)
        and then Positive_Number (Text, Field_Spec (Text, Item, JSON_line))
        and then Positive_Number (Text, Field_Spec (Text, Item, JSON_col))
        and then Is_Application_Entity (Entity_Name_Spec (Text, Referenced_Entity_Spec
          (Text, Entities, Field_Spec (Text, Item, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context), Functions, Procedures)
        and then Task_Diagnostic_Site
          (Entity_Name_Spec (Text, Referenced_Entity_Spec
             (Text, Entities, Field_Spec (Text, Item, JSON_entity)), Source, Functions, Procedures, Context),
           String_Equal (Text, Field_Spec (Text, Item, JSON_file), Application_Metadata.Implementation_File (Source, Context)),
           String_Equal (Text, Field_Spec (Text, Item, JSON_file), Application_Metadata.Declaration_File (Source, Context)),
           String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Atom_UNUSED_VARIABLE)
             or else String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Atom_UNUSED_INITIAL_VALUE),
           Coordinate_Value (Text, Field_Spec (Text, Item, JSON_line)),
           Coordinate_Value (Text, Field_Spec (Text, Item, JSON_col)), Source, Procedures, Context)
        and then
          Diagnostic_Message
          (Text, Field_Spec (Text, Item, JSON_rule),
           Field_Spec (Text, Field_Spec (Text, Item, JSON_message), JSON_text), Field_Spec (Text, Item, JSON_file), Kind,
           Entity_Name_Spec (Text, Referenced_Entity_Spec (Text, Entities, Field_Spec (Text, Item, JSON_entity)),
             Source => Source, Functions => Functions, Procedures => Procedures, Context => Context),
           Source, Functions, Procedures, Context => Context)
        and then Field_Spec (Text, Item, JSON_justification) = Missing
        and then Field_Spec (Text, Item, JSON_justified) = Missing
        and then Field_Spec (Text, Item, JSON_suppressed) = Missing
        and then Field_Spec (Text, Item, JSON_annot_kind) = Missing
        and then Field_Spec (Text, Item, JSON_justif_msg) = Missing))
      elsif Kind in Postconditions | Put_Postconditions | Argument_Postconditions then
        String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Atom_VC_POSTCONDITION)
        and then String_Equal (Text, Field_Spec (Text, Item, JSON_how_proved), Atom_prover)
        and then String_Equal (Text, Field_Spec (Text, Item, JSON_file),
          (if Kind = Argument_Postconditions then Atom_silver_arguments_ads else Atom_silver_io_ads))
        and then Entity_Name_Spec (Text, Referenced_Entity_Spec
          (Text, Entities, Field_Spec (Text, Item, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) =
            (if Kind = Postconditions then Put_Line
             elsif Kind = Put_Postconditions then Put else First_Or_Default)
      else
        String_Equal (Text, Field_Spec (Text, Item, JSON_severity), Atom_info)
        and then Positive_Number (Text, Field_Spec (Text, Item, JSON_line))
        and then Positive_Number (Text, Field_Spec (Text, Item, JSON_col))
        and then Field_Spec (Text, Item, JSON_justification) = Missing
        and then Field_Spec (Text, Item, JSON_justified) = Missing
        and then Field_Spec (Text, Item, JSON_suppressed) = Missing
        and then Field_Spec (Text, Item, JSON_annot_kind) = Missing
        and then Field_Spec (Text, Item, JSON_justif_msg) = Missing
        and then
          (if Kind = Main_Checks then
             String_Equal (Text, Field_Spec (Text, Item, JSON_how_proved), Atom_prover)
             and then Application_Check_Site
               (Check_Rule (Text, Field_Spec (Text, Item, JSON_rule)),
                Entity_Name_Spec (Text, Referenced_Entity_Spec (Text, Entities, Field_Spec (Text, Item, JSON_entity)), Source, Functions, Procedures, Context),
                String_Equal (Text, Field_Spec (Text, Item, JSON_file), Application_Metadata.Implementation_File (Source, Context)),
                String_Equal (Text, Field_Spec (Text, Item, JSON_file), Application_Metadata.Declaration_File (Source, Context)),
                Case_String_Equal (Text, Field_Spec (Text, Field_Spec (Text, Item, JSON_message), JSON_text),
                  Ceiling_Message (Source, Context), Exact_Prefix => Ceiling_Message_Prefix'Length),
                String_Equal (Text, Field_Spec (Text, Field_Spec (Text, Item, JSON_message), JSON_text), Atom_Nontermination),
                String_Equal (Text, Field_Spec (Text, Field_Spec (Text, Item, JSON_message), JSON_text), Atom_Time_Range),
                String_Equal (Text, Field_Spec (Text, Field_Spec (Text, Item, JSON_unproved_status), JSON_status), Atom_unknown),
                String_Equal (Text, Field_Spec (Text, Item, JSON_check_file), Application_Metadata.Implementation_File (Source, Context)),
                String_Equal (Text, Field_Spec (Text, Item, JSON_check_file), Application_Metadata.Declaration_File (Source, Context)),
                Coordinate_Value (Text, Field_Spec (Text, Item, JSON_line)),
                Coordinate_Value (Text, Field_Spec (Text, Item, JSON_col)),
                Coordinate_Value (Text, Field_Spec (Text, Item, JSON_check_line)),
                Coordinate_Value (Text, Field_Spec (Text, Item, JSON_check_col)), Source, Functions, Procedures, Context)
           else
             (String_Equal (Text, Field_Spec (Text, Item, JSON_how_proved), JSON_flow)
              or else String_Equal (Text, Field_Spec (Text, Item, JSON_how_proved), Atom_prover)
              or else String_Equal (Text, Field_Spec (Text, Item, JSON_how_proved), Atom_trivial))
             and then Nonempty_String (Text, Field_Spec (Text, Item, JSON_rule))
             and then (String_Equal (Text, Field_Spec (Text, Item, JSON_file), Atom_silver_io_ads)
               or else String_Equal (Text, Field_Spec (Text, Item, JSON_file), Atom_silver_io_adb)
               or else String_Equal (Text, Field_Spec (Text, Item, JSON_file), Atom_silver_output_libc_ads)
               or else String_Equal (Text, Field_Spec (Text, Item, JSON_file), Atom_silver_arguments_ads)
               or else String_Equal (Text, Field_Spec (Text, Item, JSON_file), Atom_silver_arguments_adb)
               or else String_Equal (Text, Field_Spec (Text, Item, JSON_file), Atom_silver_runtime_ads))
             and then Entity_Name_Spec (Text, Referenced_Entity_Spec
               (Text, Entities, Field_Spec (Text, Item, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) /= Unknown));

   function Record_OK
     (Text : String; Item, Entities : Span; Kind : List_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope) return Boolean
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static => Record_OK'Result = Record_Policy (Text, Item, Entities, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope))
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Diagnostic_Message);
      --  The classifier is used only through equal field arguments here.
      --  Keep its quantified spelling check out of this caller's proof context.
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Initializer_Message);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Procedure_Output_Message);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Termination_Policy);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Initialization_Policy);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Initialization_Index_Model);
      How : Span;
   begin
      if Kind = References then return Reference_OK (Text, Entities, Item, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope); end if;
      if Kind in Reader_Flow | Reader_Proof | Reader_Witness then
         return Reader_OK (Text, Item, Entities, Kind, Source, Functions, Procedures, Context);
      end if;
      if Kind in First_Action_Clean | Second_Action_Clean | Third_Action_Clean then
         return Entity_Name (Text, Referenced_Entity
             (Text, Entities, Field (Text, Item, JSON_entity)), Source, Functions, Procedures, Context) /=
           Procedure_Entity_Base + (if Kind = First_Action_Clean then 1 elsif Kind = Second_Action_Clean then 2 else 3);
      end if;
      if Kind in Worker_Witness then
         return Worker_Proof
           (Kind, Entity_Name (Text, Referenced_Entity
             (Text, Entities, Field (Text, Item, JSON_entity)), Source, Functions, Procedures, Context),
            String_Equal (Text, Field (Text, Item, JSON_rule), Atom_VC_Ceiling),
            String_Equal (Text, Field (Text, Item, JSON_rule), Atom_VC_Task_Termination),
           Coordinate_Value (Text, Field (Text, Item, JSON_line)),
           Coordinate_Value (Text, Field (Text, Item, JSON_col)), Source, Context);
      end if;
      if Kind in Local_Witness then
         return String_Equal (Text, Field (Text, Item, JSON_rule), Atom_UNINITIALIZED)
        and then Local_Slot
          (Entity_Name (Text, Referenced_Entity
             (Text, Entities, Field (Text, Item, JSON_entity)), Source, Functions, Procedures, Context),
           Coordinate_Value (Text, Field (Text, Item, JSON_line)),
           Coordinate_Value (Text, Field (Text, Item, JSON_col)), Source, Context) = Kind;
      end if;
      if Kind = Ceiling_Witness then
         return String_Equal (Text, Field (Text, Item, JSON_rule), Atom_VC_Ceiling);
      end if;
      if Kind in Termination_Witness then
         return String_Equal (Text, Field (Text, Item, JSON_rule), Atom_SUBPROGRAM_TERMINATION)
           and then Entity_Name (Text, Referenced_Entity
             (Text, Entities, Field (Text, Item, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) =
               Main_Entity + Kind - Argument_Postconditions;
      end if;
      if Kind in Initialization_Witness then
         return String_Equal (Text, Field (Text, Item, JSON_rule), Atom_UNINITIALIZED)
           and then Initialization_Index
             (Text, Field (Text, Field (Text, Item, JSON_message), JSON_text), Source, Procedures,
              Entity_Name (Text, Referenced_Entity (Text, Entities, Field (Text, Item, JSON_entity)),
                Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)) =
             Kind - Initialization_Witness_Base;
      end if;
      if Kind = Main_Advisories then
         return (Context.Workers.Count = 0 or else
          (Application_Metadata.Owns_Package (Context)
           and then String_Equal (Text, Field (Text, Item, JSON_rule), Atom_operator_reassociation)))
        and then (not Application_Metadata.Owns_Package (Context)
          or else not String_Equal (Text, Field (Text, Item, JSON_rule), Atom_array_initialization))
        and then String_Equal (Text, Field (Text, Item, JSON_severity), Atom_warning)
        and then String_Equal (Text, Field (Text, Item, JSON_how_proved), Atom_trivial)
        and then String_Equal (Text, Field (Text, Item, JSON_file), Application_Metadata.Implementation_File (Source, Context))
        and then Positive_Number (Text, Field (Text, Item, JSON_line))
        and then Positive_Number (Text, Field (Text, Item, JSON_col))
        and then
          ((String_Equal (Text, Field (Text, Item, JSON_rule), Atom_imprecise_image)
            and then Image_Message (Text, Field
              (Text, Field (Text, Item, JSON_message), JSON_text)))
           or else
             (String_Equal (Text, Field (Text, Item, JSON_rule), Atom_array_initialization)
              and then String_Equal (Text, Field
                (Text, Field (Text, Item, JSON_message), JSON_text), Atom_array_initialization_message))
           or else
             (String_Equal (Text, Field (Text, Item, JSON_rule), Atom_operator_reassociation)
              and then String_Equal (Text, Field
                (Text, Field (Text, Item, JSON_message), JSON_text), Atom_operator_reassociation_message)))
        and then String_Equal (Text, Field
          (Text, Field (Text, Item, JSON_unproved_status), JSON_status), Atom_unknown)
        and then Empty_Object (Text, Field (Text, Item, JSON_check_tree))
        and then String_Equal (Text, Field (Text, Item, JSON_suppressed), Atom_Empty)
        and then Field (Text, Item, JSON_entity) = Missing
        and then Field (Text, Item, JSON_justification) = Missing
        and then Field (Text, Item, JSON_justified) = Missing
        and then Field (Text, Item, JSON_annot_kind) = Missing
        and then Field (Text, Item, JSON_justif_msg) = Missing;
      end if;
      if Kind in Main_Diagnostics then
         return (not (Task_Reports.Scalar (Context) or else Context.With_Input) or else
          String_Equal (Text, Field (Text, Field (Text, Item, JSON_unproved_status), JSON_status), Atom_unknown))
        and then (Termination_OK (Text, Item, Entities, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) or else
           Initialization_OK (Text, Item, Entities, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) or else
        (String_Equal (Text, Field (Text, Item, JSON_severity), Atom_warning)
        and then String_Equal (Text, Field (Text, Item, JSON_how_proved), JSON_flow)
        and then Positive_Number (Text, Field (Text, Item, JSON_line))
        and then Positive_Number (Text, Field (Text, Item, JSON_col))
        and then Is_Application_Entity (Entity_Name (Text, Referenced_Entity
          (Text, Entities, Field (Text, Item, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context), Functions, Procedures)
        and then Task_Diagnostic_Site
          (Entity_Name (Text, Referenced_Entity
             (Text, Entities, Field (Text, Item, JSON_entity)), Source, Functions, Procedures, Context),
           String_Equal (Text, Field (Text, Item, JSON_file), Application_Metadata.Implementation_File (Source, Context)),
           String_Equal (Text, Field (Text, Item, JSON_file), Application_Metadata.Declaration_File (Source, Context)),
           String_Equal (Text, Field (Text, Item, JSON_rule), Atom_UNUSED_VARIABLE)
             or else String_Equal (Text, Field (Text, Item, JSON_rule), Atom_UNUSED_INITIAL_VALUE),
           Coordinate_Value (Text, Field (Text, Item, JSON_line)),
           Coordinate_Value (Text, Field (Text, Item, JSON_col)), Source, Procedures, Context)
        and then
          Diagnostic_Message
          (Text, Field (Text, Item, JSON_rule),
           Field (Text, Field (Text, Item, JSON_message), JSON_text), Field (Text, Item, JSON_file), Kind,
           Entity_Name (Text, Referenced_Entity (Text, Entities, Field (Text, Item, JSON_entity)),
             Source => Source, Functions => Functions, Procedures => Procedures, Context => Context),
           Source, Functions, Procedures, Context => Context)
        and then Field (Text, Item, JSON_justification) = Missing
        and then Field (Text, Item, JSON_justified) = Missing
        and then Field (Text, Item, JSON_suppressed) = Missing
        and then Field (Text, Item, JSON_annot_kind) = Missing
        and then Field (Text, Item, JSON_justif_msg) = Missing));
      end if;

      if Kind in Postconditions | Put_Postconditions | Argument_Postconditions then
         return String_Equal (Text, Field (Text, Item, JSON_rule), Atom_VC_POSTCONDITION)
        and then String_Equal (Text, Field (Text, Item, JSON_how_proved), Atom_prover)
        and then String_Equal (Text, Field (Text, Item, JSON_file),
          (if Kind = Argument_Postconditions then Atom_silver_arguments_ads else Atom_silver_io_ads))
           and then Entity_Name (Text, Referenced_Entity
             (Text, Entities, Field (Text, Item, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
                = (if Kind = Postconditions then Put_Line
                   elsif Kind = Put_Postconditions then Put else First_Or_Default);
      end if;
      How := Field (Text, Item, JSON_how_proved);
      if Kind = Main_Checks then
         return String_Equal (Text, Field (Text, Item, JSON_severity), Atom_info)
           and then String_Equal (Text, How, Atom_prover)
           and then Application_Check_Site
               (Check_Rule (Text, Field (Text, Item, JSON_rule)),
                Entity_Name (Text, Referenced_Entity (Text, Entities, Field (Text, Item, JSON_entity)), Source, Functions, Procedures, Context),
                String_Equal (Text, Field (Text, Item, JSON_file), Application_Metadata.Implementation_File (Source, Context)),
                String_Equal (Text, Field (Text, Item, JSON_file), Application_Metadata.Declaration_File (Source, Context)),
                Case_String_Equal (Text, Field (Text, Field (Text, Item, JSON_message), JSON_text),
                  Ceiling_Message (Source, Context), Exact_Prefix => Ceiling_Message_Prefix'Length),
                String_Equal (Text, Field (Text, Field (Text, Item, JSON_message), JSON_text), Atom_Nontermination),
                String_Equal (Text, Field (Text, Field (Text, Item, JSON_message), JSON_text), Atom_Time_Range),
                String_Equal (Text, Field (Text, Field (Text, Item, JSON_unproved_status), JSON_status), Atom_unknown),
                String_Equal (Text, Field (Text, Item, JSON_check_file), Application_Metadata.Implementation_File (Source, Context)),
                String_Equal (Text, Field (Text, Item, JSON_check_file), Application_Metadata.Declaration_File (Source, Context)),
                Coordinate_Value (Text, Field (Text, Item, JSON_line)),
                Coordinate_Value (Text, Field (Text, Item, JSON_col)),
                Coordinate_Value (Text, Field (Text, Item, JSON_check_line)),
                Coordinate_Value (Text, Field (Text, Item, JSON_check_col)), Source, Functions, Procedures, Context)
           and then Positive_Number (Text, Field (Text, Item, JSON_line))
           and then Positive_Number (Text, Field (Text, Item, JSON_col))
           and then Field (Text, Item, JSON_justification) = Missing
           and then Field (Text, Item, JSON_justified) = Missing
           and then Field (Text, Item, JSON_suppressed) = Missing
           and then Field (Text, Item, JSON_annot_kind) = Missing
           and then Field (Text, Item, JSON_justif_msg) = Missing;
      end if;
      return String_Equal (Text, Field (Text, Item, JSON_severity), Atom_info)
        and then (String_Equal (Text, How, JSON_flow)
          or else String_Equal (Text, How, Atom_prover)
          or else String_Equal (Text, How, Atom_trivial))
        and then Field (Text, Item, JSON_justification) = Missing
        and then Field (Text, Item, JSON_justified) = Missing
        and then Field (Text, Item, JSON_suppressed) = Missing
        and then Field (Text, Item, JSON_annot_kind) = Missing
        and then Field (Text, Item, JSON_justif_msg) = Missing
        and then Nonempty_String (Text, Field (Text, Item, JSON_rule))
        and then (String_Equal (Text, Field (Text, Item, JSON_file), Atom_silver_io_ads)
          or else String_Equal (Text, Field (Text, Item, JSON_file), Atom_silver_io_adb)
          or else String_Equal (Text, Field (Text, Item, JSON_file), Atom_silver_output_libc_ads)
          or else String_Equal (Text, Field (Text, Item, JSON_file), Atom_silver_arguments_ads)
          or else String_Equal (Text, Field (Text, Item, JSON_file), Atom_silver_arguments_adb)
          or else String_Equal (Text, Field (Text, Item, JSON_file), Atom_silver_runtime_ads))
        and then Positive_Number (Text, Field (Text, Item, JSON_line))
        and then Positive_Number (Text, Field (Text, Item, JSON_col))
        and then Entity_Name (Text, Referenced_Entity
          (Text, Entities, Field (Text, Item, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) /= Unknown;
   end Record_OK;

   --  Each protected application claim has its own set of assumptions.
   --  GNATprove can eliminate a whole call. For each retained target it
   --  contributes Effects and, under AoRTE, the other applicable predicates.
   function Protected_Assumptions
     (Kind : List_Kind; Scope : Reference_Scope; Context : Application_Context) return Boolean is
     (Kind = References and then
       (Context.Protected_Object /= Packages.No_Name or else Scope.Job in Input_Audit | Reader_Body)
      and then Scope.Origin in Application_Assumption | Application_Effects_Assumption);

   type Assumption_Kind is (Effects_Token, AoRTE_Token, Post_Token);
   type Predicate_Set is array (Assumption_Kind) of Boolean;
   type Assumption_Sets is array (Entity_Kind) of Predicate_Set;
   No_Predicates : constant Predicate_Set := (others => False);
   No_Assumptions : constant Assumption_Sets := (others => No_Predicates);

   --  Reference_Policy separately checks the spelling of all three tokens
   --  and the permission for each individual reference.
   function Token_Kind (Is_Effects, Is_Post : Boolean) return Assumption_Kind is
     (if Is_Effects then Effects_Token elsif Is_Post then Post_Token else AoRTE_Token);

   function Add_Assumption
     (Seen : Assumption_Sets; Target : Entity_Kind; Token : Assumption_Kind) return Assumption_Sets is
     (Seen with delta Target => (Seen (Target) with delta Token => True));

   --  Only the timed caller requires the five runtime operations.
   --  A scalar worker needs both predicates on all three callees.
   --  Merely checking the predicates on each surviving target would
   --  accept a report that dropped both references to one callee.
   function Complete_Assumptions
     (Seen : Assumption_Sets; Scope : Reference_Scope; Context : Application_Context) return Boolean is
     (if Scope.Job in Input_Audit then
        (declare Need : constant Predicate_Set :=
           (Effects_Token => True, others => Scope.Origin = Application_Assumption);
         begin Seen = Assumption_Sets'
           (Read_Line => (if Read_Retained (Scope.Job) then Need else No_Predicates),
            Put_Line => (if Reply_Retained (Scope.Job) then Need else No_Predicates),
            others => No_Predicates))
      elsif Scope.Job = Reader_Body then
        (if Scope.Owner = Input_Package then Seen = No_Assumptions
         else Seen = Assumption_Sets'
           (Read_Byte | Set_Exit_Status => (Effects_Token | AoRTE_Token => True, Post_Token => False),
            others => No_Predicates))
      else (not Time_Owner (Scope.Owner, Context) or else
         (Seen (Procedure_Entity_Base + 1) (Effects_Token)
          and then (for all T in Time_Entity => Seen (T) (Effects_Token))))
      and then (for all Target in Entity_Kind =>
        (if Task_Reports.Direct_Target (Task_Owner (Scope.Owner), Task_Owner (Target), Context) then
           Seen (Target) (Effects_Token)))
      and then (for all Target in Entity_Kind =>
        Seen (Target) = No_Predicates or else
        Seen (Target) = (Effects_Token => True,
                         AoRTE_Token => Scope.Origin = Application_Assumption,
                         Post_Token => Scope.Origin = Application_Assumption and then Has_Runtime_Postcondition (Target))));

   function Assumption_Sets_From
     (Text : String; Items, Entities : Span; Position : Offset;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope; Seen : Assumption_Sets) return Boolean
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Valid (Text, Items)
         and then Position in Items.First + 1 .. Text'Length + 1,
       Subprogram_Variant => (Decreases => (Text'Length + 1) - Position);

   function Assumption_Sets_From
     (Text : String; Items, Entities : Span; Position : Offset;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope; Seen : Assumption_Sets) return Boolean is
     (declare M : constant Member := Item_Spec (Text, Items, Position);
      begin
        (case M.State is
           when Broken => False,
           when Finished => Complete_Assumptions (Seen, Scope, Context),
           when Present =>
             (declare Target : constant Entity_Kind :=
                        Reference_Target_Spec (Text, Entities, M.Value, Source, Functions, Procedures, Context);
                      Predicate : constant Span := Field_Spec (Text, M.Value, JSON_predicate);
                      Token : constant Assumption_Kind := Token_Kind
                        (String_Equal (Text, Predicate, Atom_CLAIM_EFFECTS),
                         String_Equal (Text, Predicate, Atom_CLAIM_POST));
              begin not Seen (Target) (Token)
                and then Assumption_Sets_From
                  (Text, Items, Entities, M.Next, Source, Functions, Procedures, Context,
                   Scope, Add_Assumption (Seen, Target, Token)))));

   function Assumption_Sets_OK
     (Text : String; Items, Entities : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope) return Boolean
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length and then Valid (Text, Items),
       Post => (Static => Assumption_Sets_OK'Result = Assumption_Sets_From
         (Text, Items, Entities, Items.First + 1, Source, Functions, Procedures, Context, Scope, No_Assumptions))
   is
      Seen : Assumption_Sets := No_Assumptions;
      P : Offset := Items.First + 1;
      M : Member;
   begin
      loop
         pragma Loop_Invariant (P in Items.First + 1 .. Text'Length + 1);
         pragma Loop_Invariant
           (Static => Assumption_Sets_From
              (Text, Items, Entities, Items.First + 1, Source, Functions, Procedures, Context, Scope, No_Assumptions) =
            Assumption_Sets_From (Text, Items, Entities, P, Source, Functions, Procedures, Context, Scope, Seen));
         pragma Loop_Variant (Increases => P);
         M := Read_Item (Text, Items, P);
         case M.State is
            when Broken => return False;
            when Finished => return Complete_Assumptions (Seen, Scope, Context);
            when Present =>
               declare
                  Target : constant Entity_Kind :=
                    Reference_Target (Text, Entities, M.Value, Source, Functions, Procedures, Context);
                  Predicate : constant Span := Field (Text, M.Value, JSON_predicate);
                  Token : constant Assumption_Kind := Token_Kind
                    (String_Equal (Text, Predicate, Atom_CLAIM_EFFECTS),
                     String_Equal (Text, Predicate, Atom_CLAIM_POST));
               begin
                  if Seen (Target) (Token) then return False; end if;
                  Seen := Add_Assumption (Seen, Target, Token);
               end;
               P := M.Next;
         end case;
      end loop;
   end Assumption_Sets_OK;

   type List_Summary is record
      Well_Formed : Boolean;
      Every_OK : Boolean;
      Has_OK : Boolean;
   end record;

   function List_From
     (Text : String; Items, Entities : Span; Kind : List_Kind; Position : Offset;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope)
     return List_Summary
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Valid (Text, Items)
         and then Position in Items.First + 1 .. Text'Length + 1,
       Subprogram_Variant => (Decreases => (Text'Length + 1) - Position);

   function List_From
     (Text : String; Items, Entities : Span; Kind : List_Kind; Position : Offset;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope)
     return List_Summary is
     (declare M : constant Member := Item_Spec (Text, Items, Position);
      begin
        (case M.State is
           when Broken => (False, False, False),
           when Finished => (True, True, False),
           when Present =>
             (declare Rest : constant List_Summary :=
                 List_From (Text, Items, Entities, Kind, M.Next, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope);
                      Good : constant Boolean := Record_Policy (Text, M.Value, Entities, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope);
              begin (Rest.Well_Formed and (Kind not in Exact_Witness or else not (Good and Rest.Has_OK)),
                     Good and Rest.Every_OK, Good or Rest.Has_OK))));

   function List_Policy (Summary : List_Summary; Kind : List_Kind;
                         Found : Boolean := False) return Boolean
     with Ghost => Static, Global => null;

   function List_Policy (Summary : List_Summary; Kind : List_Kind;
                         Found : Boolean := False) return Boolean is
     (Summary.Well_Formed and then
        (if Kind in Postconditions | Put_Postconditions | Argument_Postconditions | Exact_Witness
         then (Found or Summary.Has_OK)
           and then (Kind not in Exact_Witness or else not (Found and Summary.Has_OK))
         else Summary.Every_OK));

   function List_Spec
     (Text : String; Items, Entities : Span; Kind : List_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope) return Boolean
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function List_Spec
     (Text : String; Items, Entities : Span; Kind : List_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope) return Boolean is
     (Valid (Text, Items) and then Text (Items.First) = '['
        and then Text (Items.Last) = ']'
        and then (if Kind = References and then Scope.Owner in Worker_Entity then
          Item_Spec (Text, Items, Items.First + 1).State = Present)
        and then (if Protected_Assumptions (Kind, Scope, Context) then Assumption_Sets_From
          (Text, Items, Entities, Items.First + 1, Source, Functions, Procedures, Context, Scope, No_Assumptions))
        and then List_Policy (List_From (Text, Items, Entities, Kind, Items.First + 1, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope), Kind));

   function List_OK
     (Text : String; Items, Entities : Span; Kind : List_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope) return Boolean
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static => List_OK'Result = List_Spec (Text, Items, Entities, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope))
   is
      P : Offset;
      M : Member;
      Found : Boolean := False;
   begin
      if not Valid (Text, Items) or else Text (Items.First) /= '['
        or else Text (Items.Last) /= ']'
      then return False; end if;
      if Kind = References and then Scope.Owner in Worker_Entity
        and then Read_Item (Text, Items, Items.First + 1).State /= Present
      then return False; end if;
      if Protected_Assumptions (Kind, Scope, Context) and then not Assumption_Sets_OK
        (Text, Items, Entities, Source, Functions, Procedures, Context, Scope)
      then return False; end if;
      P := Items.First + 1;
      loop
         pragma Loop_Invariant (P in Items.First + 1 .. Text'Length + 1);
         pragma Loop_Invariant
           (Static => List_Spec (Text, Items, Entities, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope) =
             List_Policy (List_From (Text, Items, Entities, Kind, P, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope), Kind, Found));
         pragma Loop_Variant (Increases => P);
         M := Read_Item (Text, Items, P);
         case M.State is
            when Broken => return False;
            when Finished =>
               return Kind not in Postconditions | Put_Postconditions | Argument_Postconditions | Exact_Witness or else Found;
            when Present =>
               if Kind in Postconditions | Put_Postconditions | Argument_Postconditions | Exact_Witness then
                  if Record_OK (Text, M.Value, Entities, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope) then
                     if Kind in Exact_Witness and then Found then return False; end if;
                     Found := True;
                  end if;
               elsif not Record_OK (Text, M.Value, Entities, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope) then
                  return False;
               end if;
               P := M.Next;
         end case;
      end loop;
   end List_OK;

   --  A clean protected procedure must have an Effects claim. The
   --  scalar entry always emits a required initialization message, so
   --  the producer does not register its own Effects claim.
   function Required_Effects_Spec
     (Text : String; Flow, Entities : Span; Source : String;
      Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
      return Task_Reports.Action_Effects is
     (if Context.Workers.Count = 0 or else not Application_Metadata.Owns_Package (Context) then Task_Reports.No_Actions
      else (First => List_Spec (Text, Flow, Entities, First_Action_Clean, Source, Functions, Procedures, Context),
            Second => Context.Protected_Routine_Count = 2 and then
              List_Spec (Text, Flow, Entities, Second_Action_Clean, Source, Functions, Procedures, Context),
            Third => Task_Reports.Scalar (Context) and then
              List_Spec (Text, Flow, Entities, Third_Action_Clean, Source, Functions, Procedures, Context)))
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function Required_Effects
     (Text : String; Flow, Entities : Span; Source : String;
      Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
      return Task_Reports.Action_Effects
     with Global => null, Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static => Required_Effects'Result = Required_Effects_Spec
         (Text, Flow, Entities, Source, Functions, Procedures, Context))
   is
   begin
      if Context.Workers.Count = 0 or else not Application_Metadata.Owns_Package (Context) then
         return Task_Reports.No_Actions;
      end if;
      return (First => List_OK (Text, Flow, Entities, First_Action_Clean, Source, Functions, Procedures, Context),
              Second => Context.Protected_Routine_Count = 2 and then
                List_OK (Text, Flow, Entities, Second_Action_Clean, Source, Functions, Procedures, Context),
              Third => Task_Reports.Scalar (Context) and then
                List_OK (Text, Flow, Entities, Third_Action_Clean, Source, Functions, Procedures, Context));
   end Required_Effects;

   --  The package elaboration and the reader have distinct AoRTE claims.
   --  The reader also has a postcondition. An eliminated Main can have no
   --  emitted claims. For each surviving claim check all its own references.
   type Input_Claim is (Elaboration, Reader_Safety, Reader_Post, Main_Safety, Main_Effects);
   type Input_Claims is array (Input_Claim) of Boolean;
   type Claim_Needs is record
      Actions : Task_Reports.Action_Effects;
      Main_Safety, Main_Effects : Boolean;
   end record;
   type Claim_Registry is record
      Tasks : Task_Reports.Claims := Task_Reports.No_Claims;
      Input : Input_Claims := (others => False);
   end record;
   No_Registered_Claims : constant Claim_Registry := (others => <>);

   function Claim_Index (Owner : Entity_Kind; Effects, Post : Boolean) return Input_Claim is
     (if Owner = Input_Package then Elaboration
      elsif Owner = Read_Line then (if Post then Reader_Post else Reader_Safety)
      elsif Effects then Main_Effects else Main_Safety);

   function Fresh_Claim
     (Seen : Claim_Registry; Kind : Audit_Kind; Owner : Entity_Kind; Effects, Post : Boolean;
      Context : Application_Context) return Boolean is
     (if Kind in Input_Audit | Reader_Body then not Seen.Input (Claim_Index (Owner, Effects, Post))
      else Task_Reports.Fresh (Seen.Tasks, Task_Owner (Owner), Effects, Context));

   function Add_Claim
     (Seen : Claim_Registry; Kind : Audit_Kind; Owner : Entity_Kind; Effects, Post : Boolean;
      Context : Application_Context) return Claim_Registry is
     (if Kind in Input_Audit | Reader_Body then
        (Seen with delta Input => (Seen.Input with delta Claim_Index (Owner, Effects, Post) => True))
      else (Seen with delta Tasks => Task_Reports.Add (Seen.Tasks, Task_Owner (Owner), Effects, Context)));

   function Claims_Complete
     (Seen : Claim_Registry; Kind : Audit_Kind; Context : Application_Context;
      Required : Claim_Needs) return Boolean is
     (if Kind = Reader_Body then Seen.Input (Elaboration) and then Seen.Input (Reader_Safety)
        and then Seen.Input (Reader_Post)
      elsif Kind in Input_Audit then
        Seen.Input (Main_Safety) = Required.Main_Safety
        and then Seen.Input (Main_Effects) = Required.Main_Effects
        and then (Kind = Input_Eliminated or else Required.Main_Safety or else Required.Main_Effects)
      else Task_Reports.Complete (Seen.Tasks, Context, Required.Actions));

   function Dependencies_From
     (Text : String; Items, Entities : Span; Position : Offset;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Kind : Audit_Kind; Check : Main_Dependency_Check; Required : Claim_Needs;
      Seen : Claim_Registry) return Boolean
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Valid (Text, Items)
         and then Position in Items.First + 1 .. Text'Length + 1,
       Subprogram_Variant => (Decreases => (Text'Length + 1) - Position);

   function Dependencies_From
     (Text : String; Items, Entities : Span; Position : Offset;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Kind : Audit_Kind; Check : Main_Dependency_Check; Required : Claim_Needs;
      Seen : Claim_Registry) return Boolean is
     (declare M : constant Member := Item_Spec (Text, Items, Position);
      begin
        (case M.State is
           when Broken => False,
           when Finished => Claims_Complete (Seen, Kind, Context, Required),
           when Present =>
             (declare Claim : constant Span := Field_Spec (Text, M.Value, JSON_claim);
                      Owner : constant Entity_Kind := Reference_Target_Spec
                        (Text, Entities, Claim, Source, Functions, Procedures, Context);
                      Effects : constant Boolean :=
                        String_Equal (Text, Field_Spec (Text, Claim, JSON_predicate), Atom_CLAIM_EFFECTS);
                      Post : constant Boolean :=
                        String_Equal (Text, Field_Spec (Text, Claim, JSON_predicate), Atom_CLAIM_POST);
              begin Reference_Policy (Text, Entities, Claim, Source, Functions, Procedures, Context, Claim_Scope (Kind))
                and then Fresh_Claim (Seen, Kind, Owner, Effects, Post, Context)
                and then List_Spec
                  (Text, Field_Spec (Text, M.Value, JSON_assumptions), Entities, References,
                   Source, Functions, Procedures, Context,
                   Assumption_Scope (Owner, Kind, Check, Procedures, Context, Effects))
                and then Dependencies_From
                  (Text, Items, Entities, M.Next, Source, Functions, Procedures, Context, Kind, Check, Required,
                   Add_Claim (Seen, Kind, Owner, Effects, Post, Context)))));

   function Dependencies_Spec (Text : String; Items, Entities : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Kind : Audit_Kind; Check : Main_Dependency_Check; Required : Claim_Needs) return Boolean
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function Dependencies_Spec (Text : String; Items, Entities : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Kind : Audit_Kind; Check : Main_Dependency_Check; Required : Claim_Needs) return Boolean is
     (Valid (Text, Items) and then Text (Items.First) = '['
      and then Text (Items.Last) = ']'
      and then Dependencies_From (Text, Items, Entities, Items.First + 1,
        Source, Functions, Procedures, Context, Kind, Check, Required, No_Registered_Claims));

   function Dependencies_OK
     (Text : String; Items, Entities : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Kind : Audit_Kind; Check : Main_Dependency_Check; Required : Claim_Needs) return Boolean
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static => Dependencies_OK'Result =
         Dependencies_Spec (Text, Items, Entities,
         Source, Functions, Procedures, Context, Kind, Check, Required))
   is
      P : Offset;
      M : Member;
      Seen : Claim_Registry := No_Registered_Claims;
   begin
      if not Valid (Text, Items) or else Text (Items.First) /= '['
        or else Text (Items.Last) /= ']'
      then return False; end if;
      P := Items.First + 1;
      loop
         pragma Loop_Invariant (P in Items.First + 1 .. Text'Length + 1);
         pragma Loop_Invariant
           (Static => Dependencies_Spec (Text, Items, Entities,
             Source, Functions, Procedures, Context, Kind, Check, Required) =
             Dependencies_From (Text, Items, Entities, P,
               Source, Functions, Procedures, Context, Kind, Check, Required, Seen));
         pragma Loop_Variant (Increases => P);
         M := Read_Item (Text, Items, P);
         case M.State is
            when Broken => return False;
            when Finished => return Claims_Complete (Seen, Kind, Context, Required);
            when Present =>
               declare
                  Claim : constant Span := Field (Text, M.Value, JSON_claim);
                  Owner : constant Entity_Kind := Reference_Target
                    (Text, Entities, Claim, Source, Functions, Procedures, Context);
                  Effects : constant Boolean :=
                    String_Equal (Text, Field (Text, Claim, JSON_predicate), Atom_CLAIM_EFFECTS);
                      Post : constant Boolean :=
                        String_Equal (Text, Field (Text, Claim, JSON_predicate), Atom_CLAIM_POST);
               begin
                  if not Reference_OK (Text, Entities, Claim, Source, Functions, Procedures, Context, Claim_Scope (Kind))
                    or else not Fresh_Claim (Seen, Kind, Owner, Effects, Post, Context)
                    or else not List_OK
                      (Text, Field (Text, M.Value, JSON_assumptions), Entities, References,
                       Source, Functions, Procedures, Context,
                       Assumption_Scope (Owner, Kind, Check, Procedures, Context, Effects))
                  then return False; end if;
                  Seen := Add_Claim (Seen, Kind, Owner, Effects, Post, Context);
               end;
               P := M.Next;
         end case;
      end loop;
   end Dependencies_OK;

   function Expected_Entity (Name : Entity_Kind; Kind : Audit_Kind;
      Functions : Function_Metadata; Procedures : Procedure_Metadata)
     return Boolean is
     (case Kind is
        when IO_Body => Name in IO_Package | Put_Line | Put | Put_Byte | Flush | Set_Exit_Status,
        when Libc_Interface => Name in Libc_Package | Put_Byte | Flush | Set_Exit_Status,
        when Argument_Body => Name in Arguments_Package | Input_Is_Valid | First_Or_Default
          | Reject | Is_Message | Set_Exit_Status | Argument_Count | Argument,
        when Argv_Interface => Name in Runtime_Package | Argument_Count | Argument | Runtime_Exit_Status,
        when Reader_Body => Name in Input_Package | Read_Line | Read_Byte | Set_Exit_Status,
        when Input_Libc_Interface => Name in Input_Libc_Package | Read_Byte,
        when Application_Audit => Name = Protected_Entity or else Is_Application_Entity (Name, Functions, Procedures));

   function Expected_Coverage (Name : Entity_Kind; Kind : Audit_Kind;
      Functions : Function_Metadata; Procedures : Procedure_Metadata)
     return String is
     (case Kind is
        when IO_Body => (if Name in IO_Package | Put_Line | Put then Atom_all else Atom_Empty),
        when Libc_Interface =>
          (if Name = Libc_Package then Atom_all
           elsif Name in Put_Byte | Flush | Set_Exit_Status then Atom_spec else Atom_Empty),
        when Argument_Body =>
          (if Name in Arguments_Package | Input_Is_Valid | First_Or_Default | Reject | Is_Message
           then Atom_all else Atom_Empty),
        when Argv_Interface =>
          (if Name = Runtime_Package then Atom_all
           elsif Name in Argument_Count | Argument | Runtime_Exit_Status then Atom_spec else Atom_Empty),
        when Reader_Body => (if Name in Input_Package | Read_Line then Atom_all else Atom_Empty),
        when Input_Libc_Interface =>
          (if Name = Input_Libc_Package then Atom_all
           elsif Name = Read_Byte then Atom_spec else Atom_Empty),
        when Application_Audit =>
          (if Name in Protected_Entity | Worker_Entity or else Is_Application_Entity (Name, Functions, Procedures)
           then Atom_all else Atom_Empty));

   --  GNAT emits dependency entities from each caller's surviving claims.
   --  Eliminating Main's calls leaves independently analyzed local bodies.
   --  A live argument Main retains acquisition and its own direct rejection.
   function Runtime_Presence
     (Op : Names.Operation_Kind; Seen : Boolean; Kind : Application_Audit;
      Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (declare
        In_Procedure : constant Boolean := Op /= Names.Argument_Call and then
          (for some P in 1 .. Procedures.Count => Procedures.Items (P).Effects.Direct_Uses (Op));
        Live_Main : constant Boolean := not Application_Metadata.Owns_Package (Context)
          and then Kind in Static_Main | Argument_Main | Assigned_Main | Selected_Main;
        In_Main : constant Boolean := Live_Main and then Context.Owner_Direct_Uses (Op)
          and then (Kind in Argument_Main | Selected_Main
                    or else Op in Names.Output_Call | Names.Partial_Output_Call);
      begin
        (if Seen then Context.Direct_Uses (Op) and then (In_Main or else In_Procedure)
         else not (In_Main and then Op in Names.Argument_Call | Names.Reject_Call)));

   --  Package callees in Main may disappear under producer elimination.
   --  Their finite allowlist comes only from the selected package declarations;
   --  every such body is independently mandatory in its package report.
   function Entity_Presence
     (Name : Entity_Kind; Seen : Boolean; Kind : Audit_Kind; Coverage : Boolean;
      Functions : Function_Metadata; Procedures : Procedure_Metadata;
      Context : Application_Context) return Boolean is
     (if Kind in Application_Audit and then Context.Workers.Count > 0 then
        Seen = (Name = Main_Entity or else
          (Application_Metadata.Owns_Package (Context) and then
            (Name = Protected_Entity or else Is_Local_Subprogram (Name, Functions, Procedures)
             or else Name in Protected_Entity + 1 .. Protected_Entity + Context.Workers.Count
             or else (not Coverage and then Periodic (Context) and then Name in Time_Entity))))
      elsif Kind in Application_Audit and then Name in Worker_Entity then not Seen
      elsif Kind in Application_Audit and then Name = Protected_Entity then
        Seen = (Application_Metadata.Owns_Package (Context) and then Context.Protected_Object /= Packages.No_Name)
      elsif Coverage then Seen =
        (Expected_Coverage (Name, Kind, Functions, Procedures)'Length > 0)
      elsif Kind in Input_Audit then
        (if Name = Read_Line then Seen = Read_Retained (Kind)
         elsif Name = Put_Line then Seen = Reply_Retained (Kind)
           and then (if Seen then Context.Owner_Direct_Uses (Names.Output_Call))
         else Seen = (Name = Main_Entity))
      elsif Kind in Application_Audit and then Is_Imported_Routine (Name, Context) then True
      elsif Kind in Application_Audit and then Name in Put_Line | Put | First_Or_Default | Input_Is_Valid | Reject then
        Runtime_Presence (Runtime_Operation (Name), Seen, Kind, Procedures, Context)
      else Seen = Expected_Entity (Name, Kind, Functions, Procedures));

   type Entity_Set is array (Entity_Kind) of Boolean;
   function Remember (Seen : Entity_Set; Name : Entity_Kind) return Entity_Set
     with Global => null,
       Post => (Static => (for all N in Entity_Kind =>
         Remember'Result (N) = (N = Name or Seen (N))))
   is
   begin
      return (Seen with delta Name => True);
   end Remember;

   No_Entities : constant Entity_Set := (others => False);
   type Entity_Summary is record
      Well_Formed : Boolean;
      Unique : Boolean;
      Seen : Entity_Set;
   end record;

   function Map_Name (Text : String; Items, Entities : Span; M : Member;
                      Kind : Audit_Kind; Coverage : Boolean;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Entity_Kind
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then M.State = Present and then Valid (Text, M.Key)
         and then Valid (Text, M.Value);

   function Map_Name (Text : String; Items, Entities : Span; M : Member;
                      Kind : Audit_Kind; Coverage : Boolean;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Entity_Kind is
     (if M.Key.Last - M.Key.First < 1 then Unknown
      elsif Coverage then
        (declare Name : constant Entity_Kind := Entity_Name_Spec
            (Text, Field_Spec (Text, Entities, Text (M.Key.First + 1 .. M.Key.Last - 1)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
         begin
           (if Expected_Coverage (Name, Kind, Functions => Functions, Procedures => Procedures)'Length = 0
              or else not String_Equal (Text, M.Value, Expected_Coverage (Name, Kind, Functions => Functions, Procedures => Procedures))
            then Unknown else Name))
      elsif Field_Spec (Text, Items, Text (M.Key.First + 1 .. M.Key.Last - 1)) /= M.Value
      then Unknown
      else Entity_Name_Spec (Text, M.Value, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context));

   function Map_From (Text : String; Items, Entities : Span;
                      Kind : Audit_Kind; Coverage : Boolean; Position : Offset;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     return Entity_Summary
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Valid (Text, Items)
         and then Position in Items.First + 1 .. Text'Length + 1,
       Subprogram_Variant => (Decreases => (Text'Length + 1) - Position);

   function Map_From (Text : String; Items, Entities : Span;
                      Kind : Audit_Kind; Coverage : Boolean; Position : Offset;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     return Entity_Summary is
     (declare M : constant Member := Member_Spec (Text, Items, Position);
      begin
        (case M.State is
           when Broken => (False, False, No_Entities),
           when Finished => (True, True, No_Entities),
           when Present =>
             (declare Name : constant Entity_Kind := Map_Name (Text, Items, Entities, M, Kind, Coverage, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
                      Rest : constant Entity_Summary := Map_From (Text, Items, Entities, Kind, Coverage, M.Next, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
              begin
                (Rest.Well_Formed and Name /= Unknown,
                 Rest.Unique and not Rest.Seen (Name),
                 Remember (Rest.Seen, Name)))));

   function Map_Policy (Prefix : Entity_Set; Suffix : Entity_Summary;
                        Kind : Audit_Kind; Coverage : Boolean;
      Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Ghost => Static, Global => null;

   function Map_Policy (Prefix : Entity_Set; Suffix : Entity_Summary;
                        Kind : Audit_Kind; Coverage : Boolean;
      Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (Suffix.Well_Formed and then Suffix.Unique
      and then (for all Name in Entity_Kind =>
        not (Prefix (Name) and Suffix.Seen (Name))
        and Entity_Presence (Name, Prefix (Name) or Suffix.Seen (Name), Kind, Coverage,
          Functions, Procedures, Context)));

   --  A name can move from the recursively specified suffix to the
   --  imperative prefix without changing uniqueness or exact coverage.
   procedure Advance_Map
     (Prefix : Entity_Set; Rest : Entity_Summary; Name : Entity_Kind;
      Kind : Audit_Kind; Coverage : Boolean;
      Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Name /= Unknown and then not Prefix (Name),
       Post => Map_Policy
         (Prefix, (Rest.Well_Formed, Rest.Unique and not Rest.Seen (Name),
                   Remember (Rest.Seen, Name)), Kind, Coverage, Functions => Functions, Procedures => Procedures, Context => Context) =
         Map_Policy (Remember (Prefix, Name), Rest, Kind, Coverage, Functions => Functions, Procedures => Procedures, Context => Context)
   is
   begin
      null;
   end Advance_Map;

   procedure Finish_Map
     (Prefix : Entity_Set; Kind : Audit_Kind; Coverage : Boolean;
      Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Post => Map_Policy
         (Prefix, (True, True, No_Entities), Kind, Coverage, Functions => Functions, Procedures => Procedures, Context => Context) =
         (for all Name in Entity_Kind => Entity_Presence
           (Name, Prefix (Name), Kind, Coverage, Functions, Procedures, Context))
   is
   begin
      null;
   end Finish_Map;

   function Map_Spec (Text : String; Items, Entities : Span;
                      Kind : Audit_Kind; Coverage : Boolean;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function Map_Spec (Text : String; Items, Entities : Span;
                      Kind : Audit_Kind; Coverage : Boolean;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (Valid (Text, Items) and then Text (Items.First) = '{'
      and then Text (Items.Last) = '}'
      and then Map_Policy
        (No_Entities, Map_From (Text, Items, Entities, Kind, Coverage, Items.First + 1, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context), Kind, Coverage, Functions => Functions, Procedures => Procedures, Context => Context));

   function Map_OK (Text : String; Items, Entities : Span;
                    Kind : Audit_Kind; Coverage : Boolean;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static => Map_OK'Result = Map_Spec (Text, Items, Entities, Kind, Coverage, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context))
   is
      Seen : Entity_Set := No_Entities;
      P : Offset;
      M : Member;
      Name : Entity_Kind;
   begin
      if not Valid (Text, Items) or else Text (Items.First) /= '{'
        or else Text (Items.Last) /= '}'
      then return False; end if;
      P := Items.First + 1;
      loop
         pragma Loop_Invariant (P in Items.First + 1 .. Text'Length + 1);
         pragma Loop_Invariant
           (Static => Map_Spec (Text, Items, Entities, Kind, Coverage, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) =
             Map_Policy (Seen, Map_From (Text, Items, Entities, Kind, Coverage, P, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context), Kind, Coverage, Functions => Functions, Procedures => Procedures, Context => Context));
         pragma Loop_Variant (Increases => P);
         M := Read_Member (Text, Items, P);
         case M.State is
            when Broken => return False;
            when Finished =>
               pragma Assert (Static => Map_From
                 (Text, Items, Entities, Kind, Coverage, P, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) =
                   (True, True, No_Entities));
               Finish_Map (Seen, Kind, Coverage, Functions => Functions, Procedures => Procedures, Context => Context);
               exit;
            when Present =>
               if M.Key.Last - M.Key.First < 1 then return False; end if;
               if Coverage then
                  Name := Entity_Name (Text, Field
                    (Text, Entities, Text (M.Key.First + 1 .. M.Key.Last - 1)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
                  if Expected_Coverage (Name, Kind, Functions => Functions, Procedures => Procedures)'Length = 0
                    or else not String_Equal (Text, M.Value, Expected_Coverage (Name, Kind, Functions => Functions, Procedures => Procedures))
                  then return False; end if;
               else
                  if Field (Text, Items, Text (M.Key.First + 1 .. M.Key.Last - 1)) /= M.Value
                  then return False; end if;
                  Name := Entity_Name (Text, M.Value, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
               end if;
               pragma Assert
                 (Static => Name = Map_Name (Text, Items, Entities, M, Kind, Coverage, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context));
               if Name = Unknown or else Seen (Name) then
                  pragma Assert (Static => not Map_Spec (Text, Items, Entities, Kind, Coverage, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context));
                  return False;
               end if;
               declare
                  Rest : constant Entity_Summary := Map_From
                    (Text, Items, Entities, Kind, Coverage, M.Next, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
                    with Ghost => Static;
               begin
                  pragma Assert
                    (Static => Map_From (Text, Items, Entities, Kind, Coverage, P, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) =
                      (Rest.Well_Formed, Rest.Unique and not Rest.Seen (Name),
                       Remember (Rest.Seen, Name)));
                  Advance_Map (Seen, Rest, Name, Kind, Coverage, Functions => Functions, Procedures => Procedures, Context => Context);
                  pragma Assert
                    (Static => Map_Policy
                      (Seen, Map_From (Text, Items, Entities, Kind, Coverage, P, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context), Kind, Coverage, Functions => Functions, Procedures => Procedures, Context => Context) =
                      Map_Policy (Remember (Seen, Name), Rest, Kind, Coverage, Functions => Functions, Procedures => Procedures, Context => Context));
               end;
               Seen := Remember (Seen, Name);
               P := M.Next;
         end case;
      end loop;
      return (for all Name in Entity_Kind => Entity_Presence
        (Name, Seen (Name), Kind, Coverage, Functions, Procedures, Context));
   end Map_OK;

   function Entities_OK (Text : String; Entities : Span; Kind : Audit_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static => Entities_OK'Result = Map_Spec (Text, Entities, Entities, Kind, False, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context))
   is
   begin
      return Map_OK (Text, Entities, Entities, Kind, False, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
   end Entities_OK;

   function Coverage_OK (Text : String; Coverage, Entities : Span; Kind : Audit_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static => Coverage_OK'Result = Map_Spec (Text, Coverage, Entities, Kind, True, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context))
   is
   begin
      return Map_OK (Text, Coverage, Entities, Kind, True, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
   end Coverage_OK;

   --  Policy over byte-derived fields. Array folds state universal discharge
   --  and an existential owned-postcondition witness; map folds establish
   --  uniqueness and exactly the required entity and coverage sets. None of
   --  these definitions invokes Audit_Report or its executable traversal loops.
   function Object_Policy (Text : String; Object : Span; Kind : Audit_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     return Boolean
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function Object_Policy (Text : String; Object : Span; Kind : Audit_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     return Boolean is
     (declare Entities : constant Span := Field_Spec (Text, Object, JSON_entities);
      begin
        Application_Metadata.Valid (Source, Context)
        and then Application_Metadata.Owned_Views_Match (Context, Functions, Procedures)
        and then Task_Reports.Valid (Source, Context, Functions, Procedures)
        and then String_Equal (Text, Field_Spec (Text, Object, JSON_progress), Atom_PROGRESS_PROOF)
        and then String_Equal (Text, Field_Spec (Text, Object, JSON_stop_reason), Atom_STOP_REASON_NONE)
        and then Empty_Array_Spec (Text, Field_Spec (Text, Object, JSON_skip_flow_proof))
        and then Empty_Array_Spec (Text, Field_Spec (Text, Object, JSON_skip_proof))
        and then Empty_Array_Spec (Text, Field_Spec (Text, Object, JSON_pragma_assume))
        and then (if Kind in Application_Audit and then not Context.With_Input then
          List_Spec (Text, Field_Spec (Text, Object, JSON_warn_error), Entities, Main_Advisories, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
          else Empty_Array_Spec (Text, Field_Spec (Text, Object, JSON_warn_error)))
        and then Map_Spec (Text, Entities, Entities, Kind, False, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
        and then Map_Spec (Text, Field_Spec (Text, Object, JSON_spark), Entities, Kind, True, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
        and then List_Spec (Text, Field_Spec (Text, Object, JSON_flow), Entities,
          Flow_List (Kind), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
        and then List_Spec (Text, Field_Spec (Text, Object, JSON_proof), Entities,
                           (if Kind in Application_Audit then Main_Checks elsif Kind = Reader_Body then Reader_Proof else Checks), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
        and then (if Kind in Application_Audit then
          (if Application_Metadata.Owns_Package (Context) and then Task_Reports.Scalar (Context) then
             List_Spec (Text, Field_Spec (Text, Object, JSON_flow), Entities, Request_Witness,
               Source, Functions, Procedures, Context) and then
             List_Spec (Text, Field_Spec (Text, Object, JSON_flow), Entities, Candidate_Witness,
               Source, Functions, Procedures, Context)) and then
          (for all I in 1 .. Worker_Witness_Count (Context) => List_Spec
            (Text, Field_Spec (Text, Object, JSON_proof), Entities, Ceiling_Witness + I,
             Source, Functions, Procedures, Context)) and then
          (if Context.Ceiling = Application_Metadata.Required then List_Spec
            (Text, Field_Spec (Text, Object, JSON_proof), Entities, Ceiling_Witness, Source, Functions, Procedures, Context)) and then
          (for all I in 1 .. Functions.Count => List_Spec
            (Text, Field_Spec (Text, Object, JSON_flow), Entities, Argument_Postconditions + I, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)) and then
          (for all I in 1 .. Procedures.Parameter_Count =>
             (if Required_Output (I, Procedures) then List_Spec
               (Text, Field_Spec (Text, Object, JSON_flow), Entities, Initialization_Witness_Base + I,
                Source => Source, Functions => Functions, Procedures => Procedures, Context => Context))))
        and then (for all Check in Main_Dependency_Check =>
          (if Check_Required (Check, Kind, Context) then
            Dependencies_Spec (Text, Field_Spec (Text, Object, JSON_assumptions), Entities,
              Source, Functions, Procedures, Context, Kind, Check,
              (Actions => Required_Effects_Spec (Text, Field_Spec (Text, Object, JSON_flow), Entities,
                Source, Functions, Procedures, Context),
               Main_Safety => not Empty_Array_Spec (Text, Field_Spec (Text, Object, JSON_proof)),
               Main_Effects => Empty_Array_Spec (Text, Field_Spec (Text, Object, JSON_flow)))) = (Check = All_Links)))
        and then (if Kind = Input_Libc_Interface then
            Empty_Array_Spec (Text, Field_Spec (Text, Object, JSON_flow))
            and then Empty_Array_Spec (Text, Field_Spec (Text, Object, JSON_proof))
          elsif Kind = Reader_Body then
            (for all I in Reader_Flow_Witness => List_Spec
              (Text, Field_Spec (Text, Object, JSON_flow), Entities, I, Source, Functions, Procedures, Context))
            and then (for all I in Reader_Proof_Witness => List_Spec
              (Text, Field_Spec (Text, Object, JSON_proof), Entities, I, Source, Functions, Procedures, Context))
          else Kind in Libc_Interface | Argv_Interface | Application_Audit or else
          (not Empty_Array_Spec (Text, Field_Spec (Text, Object, JSON_flow))
           and then not Empty_Array_Spec (Text, Field_Spec (Text, Object, JSON_proof))
           and then List_Spec (Text, Field_Spec (Text, Object, JSON_proof), Entities,
             (if Kind = IO_Body then Postconditions else Argument_Postconditions), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
           and then (if Kind = IO_Body then List_Spec
             (Text, Field_Spec (Text, Object, JSON_proof), Entities, Put_Postconditions, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)))));

   function Report_Policy (Report : String; Kind : Audit_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Ghost => Static, Global => null;

   function Report_Policy (Report : String; Kind : Audit_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (Report'Length in 1 .. Max_Report_Length and then
       (declare Text : constant String (1 .. Report'Length) := Report;
                Start : constant Offset := Space_End (Text, 1);
                Last : constant Offset := Value_Spec (Text, Start);
        begin
          Last /= 0 and then Space_End (Text, Last + 1) = Text'Length + 1
            and then Object_Policy (Text, (Start, Last), Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)));

   --  Uncapped audit observations are functions of the original byte sequence.
   --  Their definitions do not call projection, bounded acceptance, or an
   --  executable audit loop. Only the projected representation has a capacity.
   package Raw_Scan renames Silver_Report_Observations;
   package Raw_Bytes renames Raw_Scan.Bytes;
   use type SPARK.Big_Integers.Big_Integer;
   use type Raw_Scan.Span;
   use type Raw_Scan.Member_State;

   function Raw_String_Equal
     (Text : Raw_Bytes.Sequence; Item : Raw_Scan.Span; Expected : String) return Boolean is
     (Raw_Scan.Valid (Text, Item)
      and then Item.Last - Item.First = SPARK.Big_Integers.To_Big_Integer (Expected'Length) + 1
      and then Raw_Bytes.Get (Text, Item.First) = '"'
      and then Raw_Bytes.Get (Text, Item.Last) = '"'
      and then (for all I in Expected'Range =>
        Raw_Bytes.Get (Text, Item.First + 1 + SPARK.Big_Integers.To_Big_Integer (I - Expected'First)) =
          Expected (I)))
     with Ghost => Static;

   function Raw_Image_Message
     (Text : Raw_Bytes.Sequence; Item : Raw_Scan.Span) return Boolean is
     (Raw_String_Equal (Text, Item, Atom_image_message)
      or else Raw_String_Equal (Text, Item, Atom_image_message_lower)
      or else Raw_String_Equal (Text, Item, Atom_image_message_upper))
     with Ghost => Static;

   function Raw_Merge_Field (Left, Right : Raw_Scan.Span) return Raw_Scan.Span is
     (if Left = Raw_Scan.Malformed or else Right = Raw_Scan.Malformed then Raw_Scan.Malformed
      elsif Left = Raw_Scan.Missing then Right
      elsif Right = Raw_Scan.Missing then Left else Raw_Scan.Malformed)
     with Ghost => Static;

   function Raw_Field_From
     (Text : Raw_Bytes.Sequence; Object : Raw_Scan.Span; Name : String;
      Position : Raw_Scan.Offset) return Raw_Scan.Span
     with Ghost => Static, Global => null,
       Pre => Raw_Scan.Valid (Text, Object)
         and then Position >= Object.First + 1
         and then Position <= Raw_Bytes.Length (Text) + 1,
       Post => Raw_Field_From'Result = Raw_Scan.Missing
         or else Raw_Field_From'Result = Raw_Scan.Malformed
         or else Raw_Scan.Valid (Text, Raw_Field_From'Result),
       Subprogram_Variant => (Decreases => Raw_Bytes.Length (Text) + 1 - Position);

   function Raw_Field_From
     (Text : Raw_Bytes.Sequence; Object : Raw_Scan.Span; Name : String;
      Position : Raw_Scan.Offset) return Raw_Scan.Span is
     (declare M : constant Raw_Scan.Member := Raw_Scan.Member_Spec (Text, Object, Position);
      begin
        (case M.State is
           when Raw_Scan.Broken => Raw_Scan.Malformed,
           when Raw_Scan.Finished => Raw_Scan.Missing,
           when Raw_Scan.Present => Raw_Merge_Field
             ((if Raw_String_Equal (Text, M.Key, Name) then M.Value else Raw_Scan.Missing),
              Raw_Field_From (Text, Object, Name, M.Next))));

   function Raw_Field
     (Text : Raw_Bytes.Sequence; Object : Raw_Scan.Span; Name : String) return Raw_Scan.Span is
     (if not Raw_Scan.Valid (Text, Object)
        or else Raw_Bytes.Get (Text, Object.First) /= '{'
        or else Raw_Bytes.Get (Text, Object.Last) /= '}' then Raw_Scan.Malformed
      else Raw_Field_From (Text, Object, Name, Object.First + 1))
     with Ghost => Static;

   --  Dynamic entity identifiers stay raw byte spans, even when their source
   --  position or length cannot be represented by a machine-sized String.
   function Raw_Name_Range (Text : Raw_Bytes.Sequence; Name : Raw_Scan.Span) return Boolean is
     (Name.First >= 1 and then Name.First <= Name.Last + 1
      and then Name.Last <= Raw_Bytes.Length (Text))
     with Ghost => Static;

   function Raw_Key_Equal
     (Text : Raw_Bytes.Sequence; Key, Name : Raw_Scan.Span; Padded : Boolean) return Boolean is
     (Raw_Scan.Valid (Text, Key) and then Raw_Name_Range (Text, Name)
      and then Key.Last - Key.First = Name.Last + 1 - Name.First + SPARK.Big_Integers.To_Big_Integer (if Padded then 2 else 1)
      and then Raw_Bytes.Get (Text, Key.First) = '"'
      and then Raw_Bytes.Get (Text, Key.Last) = '"'
      and then (not Padded or else Raw_Bytes.Get (Text, Key.First + 1) = ' ')
      and then (for all I in Text =>
        (if I >= Name.First and then I <= Name.Last then
           Raw_Bytes.Get (Text, Key.First + SPARK.Big_Integers.To_Big_Integer (if Padded then 2 else 1) + I - Name.First) =
             Raw_Bytes.Get (Text, I))))
     with Ghost => Static;

   function Raw_Field_Key_From
     (Text : Raw_Bytes.Sequence; Object, Name : Raw_Scan.Span;
      Padded : Boolean; Position : Raw_Scan.Offset) return Raw_Scan.Span
     with Ghost => Static, Global => null,
       Pre => Raw_Scan.Valid (Text, Object) and then Raw_Name_Range (Text, Name)
         and then Position >= Object.First + 1
         and then Position <= Raw_Bytes.Length (Text) + 1,
       Post => Raw_Field_Key_From'Result = Raw_Scan.Missing
         or else Raw_Field_Key_From'Result = Raw_Scan.Malformed
         or else Raw_Scan.Valid (Text, Raw_Field_Key_From'Result),
       Subprogram_Variant => (Decreases => Raw_Bytes.Length (Text) + 1 - Position);

   function Raw_Field_Key_From
     (Text : Raw_Bytes.Sequence; Object, Name : Raw_Scan.Span;
      Padded : Boolean; Position : Raw_Scan.Offset) return Raw_Scan.Span is
     (declare M : constant Raw_Scan.Member := Raw_Scan.Member_Spec (Text, Object, Position);
      begin
        (case M.State is
           when Raw_Scan.Broken => Raw_Scan.Malformed,
           when Raw_Scan.Finished => Raw_Scan.Missing,
           when Raw_Scan.Present => Raw_Merge_Field
             ((if Raw_Key_Equal (Text, M.Key, Name, Padded) then M.Value else Raw_Scan.Missing),
              Raw_Field_Key_From (Text, Object, Name, Padded, M.Next))));

   function Raw_Field_Key
     (Text : Raw_Bytes.Sequence; Object, Name : Raw_Scan.Span;
      Padded : Boolean := False) return Raw_Scan.Span is
     (if not Raw_Scan.Valid (Text, Object) or else not Raw_Name_Range (Text, Name)
        or else Raw_Bytes.Get (Text, Object.First) /= '{'
        or else Raw_Bytes.Get (Text, Object.Last) /= '}' then Raw_Scan.Malformed
      else Raw_Field_Key_From (Text, Object, Name, Padded, Object.First + 1))
     with Ghost => Static;

   function Raw_Empty_Object (Text : Raw_Bytes.Sequence; Item : Raw_Scan.Span) return Boolean is
     (Raw_Scan.Valid (Text, Item) and then Raw_Bytes.Get (Text, Item.First) = '{'
      and then Raw_Bytes.Get (Text, Item.Last) = '}'
      and then Raw_Scan.Space_End (Text, Item.First + 1) = Item.Last)
     with Ghost => Static;

   function Raw_Empty_Array (Text : Raw_Bytes.Sequence; Item : Raw_Scan.Span) return Boolean is
     (Raw_Scan.Valid (Text, Item) and then Raw_Bytes.Get (Text, Item.First) = '['
      and then Raw_Bytes.Get (Text, Item.Last) = ']'
      and then Raw_Scan.Space_End (Text, Item.First + 1) = Item.Last)
     with Ghost => Static;

   function Raw_Digits (Text : Raw_Bytes.Sequence; Item : Raw_Scan.Span) return Boolean is
     (Raw_Scan.Valid (Text, Item)
      and then (for all I in Text =>
        (if I >= Item.First and then I <= Item.Last then Raw_Bytes.Get (Text, I) in '0' .. '9')))
     with Ghost => Static;

   function Raw_Positive_Number (Text : Raw_Bytes.Sequence; Item : Raw_Scan.Span) return Boolean is
     (Raw_Digits (Text, Item)
      and then (for some I in Text =>
        I >= Item.First and then I <= Item.Last and then Raw_Bytes.Get (Text, I) /= '0'))
     with Ghost => Static;

   function Raw_Coordinate_Value
     (Text : Raw_Bytes.Sequence; Item : Raw_Scan.Span) return Coordinate is
     (if Raw_Scan.Valid (Text, Item) and then Item.Last - Item.First < 5 then
        Decimal_Value (Raw_Scan.Window (Text, Item.First, To_Integer (Item.Last - Item.First) + 1))
      else 0)
     with Ghost => Static;

   function Raw_Location
     (Text : Raw_Bytes.Sequence; Entity : Raw_Scan.Span; Name : Entity_Kind; Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (Name /= Unknown and then
       (declare Locations : constant Raw_Scan.Span := Raw_Field (Text, Entity, JSON_sloc);
        begin
          Raw_Scan.Valid (Text, Locations) and then Raw_Bytes.Get (Text, Locations.First) = '['
            and then Raw_Bytes.Get (Text, Locations.Last) = ']'
            and then
              (declare P : constant Raw_Scan.Offset := Raw_Scan.Space_End (Text, Locations.First + 1);
                       L : constant Raw_Scan.Offset := Raw_Scan.Value_Spec (Text, P);
               begin L /= 0 and then L < Locations.Last
                 and then Raw_Scan.Space_End (Text, L + 1) = Locations.Last
                 and then Raw_Positive_Number (Text, Raw_Field (Text, (P, L), JSON_line))
                 and then Raw_Positive_Number (Text, Raw_Field (Text, (P, L), JSON_column))
                 and then Declaration_Site (Name, Raw_Coordinate_Value (Text, Raw_Field (Text, (P, L), JSON_line)),
                   Raw_Coordinate_Value (Text, Raw_Field (Text, (P, L), JSON_column)), Source, Functions, Procedures, Context)
                 and then Raw_String_Equal
                   (Text, Raw_Field (Text, (P, L), JSON_file), Entity_File (Name, Source => Source, Context => Context)))))
     with Ghost => Static;

   function Raw_Main_Spelling (Text : Raw_Bytes.Sequence; Name : Raw_Scan.Span) return Boolean is
     (Raw_Scan.Valid (Text, Name) and then Name.Last - Name.First = 5
      and then Raw_Bytes.Get (Text, Name.First) = '"' and then Raw_Bytes.Get (Text, Name.Last) = '"'
      and then Raw_Bytes.Get (Text, Name.First + 1) in 'm' | 'M'
      and then Raw_Bytes.Get (Text, Name.First + 2) in 'a' | 'A'
      and then Raw_Bytes.Get (Text, Name.First + 3) in 'i' | 'I'
      and then Raw_Bytes.Get (Text, Name.First + 4) in 'n' | 'N')
     with Ghost => Static;

   function Raw_Case_String_Equal
     (Text : Raw_Bytes.Sequence; Item : Raw_Scan.Span; Expected : String;
      Exact_Prefix : Natural := 0) return Boolean is
     (Raw_Scan.Valid (Text, Item) and then Expected'Length < Max_Report_Length
      and then Item.Last - Item.First = To_Big_Integer (Expected'Length) + 1
      and then Raw_Bytes.Get (Text, Item.First) = '"'
      and then Raw_Bytes.Get (Text, Item.Last) = '"'
      and then (for all I in Expected'Range =>
        (if I - Expected'First < Exact_Prefix then
           Raw_Bytes.Get (Text, Item.First + 1 + To_Big_Integer (I - Expected'First)) = Expected (I)
         else Fold (Raw_Bytes.Get (Text, Item.First + 1 + To_Big_Integer (I - Expected'First))) = Fold (Expected (I)))))
     with Ghost => Static;

   function Raw_Owner_Spelling
     (Text : Raw_Bytes.Sequence; Name : Raw_Scan.Span; Source : String;
      Context : Application_Context) return Boolean is
     (if not Application_Metadata.Owns_Package (Context) then Raw_Main_Spelling (Text, Name)
      else Packages.Valid_Name (Source, Context.Package_Name)
        and then Raw_Case_String_Equal
          (Text, Name, Application_Metadata.Owner_Name (Source, Context)))
     with Ghost => Static;

   function Raw_Imported_Spelling
     (Text : Raw_Bytes.Sequence; Name : Raw_Scan.Span; Source : String;
      Context : Application_Context; Index : Packages.Routine_Index) return Boolean is
     (Context.Enabled and then Context.Scope = Application_Metadata.Main_Report
      and then Index <= Context.Routine_Count
      and then Packages.Valid_Name (Source, Context.Package_Name)
      and then Packages.Valid_Name (Source, Context.Routines (Index).Name)
      and then Raw_Case_String_Equal
        (Text, Name, Application_Metadata.Routine_Prefix (Source, Context, Context.Routines (Index).Name.First, Imported => True) & Name_Separator &
         Source (Context.Routines (Index).Name.First .. Context.Routines (Index).Name.After - 1)))
     with Ghost => Static;

   function Raw_Imported_Name
     (Text : Raw_Bytes.Sequence; Name : Raw_Scan.Span; Source : String;
      Context : Application_Context; Count : Packages.Routine_Count_Type) return Entity_Kind
     with Ghost => Static, Global => null, Pre => Count <= Context.Routine_Count,
       Post => Raw_Imported_Name'Result = Unknown
         or else Raw_Imported_Name'Result in Imported_Entity_Base + 1 .. Imported_Entity_Base + Count,
       Subprogram_Variant => (Decreases => Count);
   function Raw_Imported_Name
     (Text : Raw_Bytes.Sequence; Name : Raw_Scan.Span; Source : String;
      Context : Application_Context; Count : Packages.Routine_Count_Type) return Entity_Kind is
     (if Count = 0 then Unknown
      elsif Raw_Imported_Spelling (Text, Name, Source, Context, Count) then Imported_Entity_Base + Count
      else Raw_Imported_Name (Text, Name, Source, Context, Count - 1));

   function Raw_Function_Spelling
     (Text : Raw_Bytes.Sequence; Name : Raw_Scan.Span; Source : String;
      Item : Function_Bindings.Signature; Context : Application_Context) return Boolean is
     (Source_Name_Valid (Source, Item) and then Raw_Case_String_Equal
       (Text, Name, Application_Metadata.Routine_Prefix (Source, Context, Item.First) & Name_Separator &
        Source (Item.First .. Item.After - 1)))
     with Ghost => Static;

   function Raw_Function_Name
     (Text : Raw_Bytes.Sequence; Name : Raw_Scan.Span; Source : String; Functions : Function_Metadata;
      Count : Function_Bindings.Function_Count; Context : Application_Context) return Entity_Kind
     with Ghost => Static, Global => null,
       Pre => Count <= Functions.Count,
       Post => Raw_Function_Name'Result = Unknown
         or else Raw_Function_Name'Result in Main_Entity + 1 .. Main_Entity + Count,
       Subprogram_Variant => (Decreases => Count);
   function Raw_Function_Name
     (Text : Raw_Bytes.Sequence; Name : Raw_Scan.Span; Source : String; Functions : Function_Metadata;
      Count : Function_Bindings.Function_Count; Context : Application_Context) return Entity_Kind is
     (if Count = 0 then Unknown
      elsif Raw_Function_Spelling (Text, Name, Source, Functions.Items (Count), Context => Context) then Main_Entity + Count
      else Raw_Function_Name (Text, Name, Source, Functions, Count - 1, Context => Context));

   function Raw_Procedure_Spelling
     (Text : Raw_Bytes.Sequence; Name : Raw_Scan.Span; Source : String;
      Item : Procedure_Bindings.Signature; Context : Application_Context) return Boolean is
     (Source_Name_Valid (Source, Item) and then Raw_Case_String_Equal
       (Text, Name, Application_Metadata.Routine_Prefix (Source, Context, Item.First) & Name_Separator &
        Source (Item.First .. Item.After - 1)))
     with Ghost => Static;

   function Raw_Procedure_Name
     (Text : Raw_Bytes.Sequence; Name : Raw_Scan.Span; Source : String; Procedures : Procedure_Metadata;
      Count : Procedure_Bindings.Procedure_Count; Context : Application_Context) return Entity_Kind
     with Ghost => Static, Global => null,
       Pre => Count <= Procedures.Count,
       Post => Raw_Procedure_Name'Result = Unknown
         or else Raw_Procedure_Name'Result in Procedure_Entity_Base + 1 .. Procedure_Entity_Base + Count,
       Subprogram_Variant => (Decreases => Count);
   function Raw_Procedure_Name
     (Text : Raw_Bytes.Sequence; Name : Raw_Scan.Span; Source : String; Procedures : Procedure_Metadata;
      Count : Procedure_Bindings.Procedure_Count; Context : Application_Context) return Entity_Kind is
     (if Count = 0 then Unknown
      elsif Raw_Procedure_Spelling (Text, Name, Source, Procedures.Items (Count), Context => Context) then Procedure_Entity_Base + Count
      else Raw_Procedure_Name (Text, Name, Source, Procedures, Count - 1, Context => Context));

   function Raw_Entity_Name (Text : Raw_Bytes.Sequence; Entity : Raw_Scan.Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Entity_Kind
     with Ghost => Static, Global => null;

   function Raw_Entity_Name (Text : Raw_Bytes.Sequence; Entity : Raw_Scan.Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Entity_Kind is
     (declare Name : constant Raw_Scan.Span := Raw_Field (Text, Entity, JSON_name);
              Kind : constant Entity_Kind := (
          if Raw_Owner_Spelling (Text, Name, Source, Context) then Main_Entity
          elsif Application_Metadata.Owns_Package (Context) and then Context.Protected_Object /= Packages.No_Name
            and then Raw_Case_String_Equal (Text, Name, Application_Metadata.Protected_Name (Source, Context))
          then Protected_Entity
          elsif Application_Metadata.Owns_Package (Context) and then Context.Workers.Count >= 1
            and then Raw_Case_String_Equal (Text, Name, Task_Reports.Worker_Name (Source, Context, 1))
          then Protected_Entity + 1
          elsif Application_Metadata.Owns_Package (Context) and then Context.Workers.Count = 2
            and then Raw_Case_String_Equal (Text, Name, Task_Reports.Worker_Name (Source, Context, 2))
          then Protected_Entity + 2
          elsif Raw_String_Equal (Text, Name, Atom_Time_Add) then Time_Add
          elsif Raw_String_Equal (Text, Name, Atom_Time_Subtract) then Time_Subtract
          elsif Raw_String_Equal (Text, Name, Atom_Time_Clock) then Time_Clock
          elsif Raw_String_Equal (Text, Name, Atom_Time_Milliseconds) then Time_Milliseconds
          elsif Raw_String_Equal (Text, Name, Atom_Time_Seconds) then Time_Seconds
          elsif Raw_String_Equal (Text, Name, Atom_Silver_IO) then IO_Package
          elsif Raw_String_Equal (Text, Name, Atom_Silver_IO_Put_Line) then Put_Line
          elsif Raw_String_Equal (Text, Name, Atom_Silver_IO_Put) then Put
          elsif Raw_String_Equal (Text, Name, Atom_Silver_Output_Libc) then Libc_Package
          elsif Raw_String_Equal (Text, Name, Atom_Silver_Output_Libc_Put_Byte) then Put_Byte
          elsif Raw_String_Equal (Text, Name, Atom_Silver_Output_Libc_Flush) then Flush
          elsif Raw_String_Equal (Text, Name, Atom_Silver_Output_Libc_Set_Exit_Status) then Set_Exit_Status
          elsif Raw_String_Equal (Text, Name, Atom_Silver_Arguments) then Arguments_Package
          elsif Raw_String_Equal (Text, Name, Atom_Silver_Arguments_Input_Is_Valid) then Input_Is_Valid
          elsif Raw_String_Equal (Text, Name, Atom_Silver_Arguments_First_Or_Default) then First_Or_Default
          elsif Raw_String_Equal (Text, Name, Atom_Silver_Arguments_Reject) then Reject
          elsif Raw_String_Equal (Text, Name, Atom_Silver_Arguments_Is_Message) then Is_Message
          elsif Raw_String_Equal (Text, Name, Atom_Silver_Runtime) then Runtime_Package
          elsif Raw_String_Equal (Text, Name, Atom_Silver_Runtime_Argument_Count) then Argument_Count
          elsif Raw_String_Equal (Text, Name, Atom_Silver_Runtime_Argument) then Argument
          elsif Raw_String_Equal (Text, Name, Atom_Silver_Runtime_Set_Exit_Status) then Runtime_Exit_Status
          elsif Raw_String_Equal (Text, Name, Atom_Silver_IO_Input) then Input_Package
          elsif Raw_String_Equal (Text, Name, Atom_Silver_IO_Input_Read_Line) then Read_Line
          elsif not Context.Enabled and then Raw_String_Equal (Text, Name, Atom_Silver_Input_Libc) then Input_Libc_Package
          elsif not Context.Enabled and then Raw_String_Equal (Text, Name, Atom_Silver_Input_Libc_Read_Byte) then Read_Byte
          elsif Raw_Imported_Name (Text, Name, Source, Context, Context.Routine_Count) /= Unknown then
            Raw_Imported_Name (Text, Name, Source, Context, Context.Routine_Count)
          else (if Raw_Function_Name (Text, Name, Source, Functions, Functions.Count, Context => Context) /= Unknown then Raw_Function_Name (Text, Name, Source, Functions, Functions.Count, Context => Context)
           else Raw_Procedure_Name (Text, Name, Source, Procedures, Procedures.Count, Context => Context)));
      begin (if Raw_Location (Text, Entity, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) then Kind else Unknown));

   function Raw_Nonempty_String (Text : Raw_Bytes.Sequence; Item : Raw_Scan.Span) return Boolean is
     (Raw_Scan.Valid (Text, Item) and then Item.Last - Item.First > 1
      and then Raw_Bytes.Get (Text, Item.First) = '"'
      and then Raw_Bytes.Get (Text, Item.Last) = '"')
     with Ghost => Static;

   function Raw_Referenced_Entity
     (Text : Raw_Bytes.Sequence; Entities, Arg : Raw_Scan.Span) return Raw_Scan.Span is
     (if not Raw_Digits (Text, Arg) then Raw_Scan.Missing
      else (declare Padded : constant Raw_Scan.Span := Raw_Field_Key (Text, Entities, Arg, True);
            begin (if Padded = Raw_Scan.Missing then Raw_Field_Key (Text, Entities, Arg) else Padded)))
     with Ghost => Static;

   function Raw_Literal_At
     (Text : Raw_Bytes.Sequence; First : Raw_Scan.Offset; Expected : String) return Boolean is
     (First >= 1
      and then First - 1 + SPARK.Big_Integers.To_Big_Integer (Expected'Length) <= Raw_Bytes.Length (Text)
      and then (for all I in Expected'Range =>
        Raw_Bytes.Get (Text, First + SPARK.Big_Integers.To_Big_Integer (I - Expected'First)) = Expected (I)))
     with Ghost => Static;

   function Raw_Initializer_Message (Text : Raw_Bytes.Sequence; Item : Raw_Scan.Span; Unused_Formal : Boolean := False; Call_Name : String := "") return Boolean is
     (declare Prefix : constant String :=
        (if Call_Name'Length > 0 then Procedure_Output_Prefix
         elsif Unused_Formal then Unused_Formal_Prefix else Initialization_Prefix);
              Suffix : constant String :=
        (if Call_Name'Length > 0 then Procedure_Output_Middle & Call_Name & Procedure_Output_Suffix
         elsif Unused_Formal then Unused_Formal_Suffix else Initialization_Suffix);
              PL : constant Raw_Scan.Offset := SPARK.Big_Integers.To_Big_Integer (Prefix'Length);
              SL : constant Raw_Scan.Offset := SPARK.Big_Integers.To_Big_Integer (Suffix'Length);
      begin Raw_Scan.Valid (Text, Item)
        and then Item.Last - Item.First + 1 > PL + SL
        and then Item.Last - Item.First + 1 <= PL + SL + 4_096
        and then Raw_Literal_At (Text, Item.First, Prefix)
        and then Raw_Literal_At (Text, Item.Last - SL + 1, Suffix)
        and then Raw_Bytes.Get (Text, Item.First + PL) in 'A' .. 'Z' | 'a' .. 'z'
        and then Raw_Bytes.Get (Text, Item.Last - SL) /= '_'
        and then (for all I in Text =>
          (if I >= Item.First + PL and then I <= Item.Last - SL then
             Raw_Bytes.Get (Text, I) in 'A' .. 'Z' | 'a' .. 'z' | '0' .. '9' | '_'
             and then (if Raw_Bytes.Get (Text, I) = '_' then Raw_Bytes.Get (Text, I - 1) /= '_'))))
     with Ghost => Static, Pre => Call_Name'Length <= 4_096;

   function Raw_Reference_Target
     (Text : Raw_Bytes.Sequence; Entities, Reference : Raw_Scan.Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Entity_Kind is
     (Raw_Entity_Name (Text, Raw_Referenced_Entity (Text, Entities, Raw_Field (Text, Reference, JSON_arg)),
        Source, Functions, Procedures, Context))
     with Ghost => Static;

   function Raw_Reference_Policy (Text : Raw_Bytes.Sequence; Entities, Reference : Raw_Scan.Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope) return Boolean
     with Ghost => Static, Global => null;

   function Raw_Reference_Policy (Text : Raw_Bytes.Sequence; Entities, Reference : Raw_Scan.Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope) return Boolean is
     (declare Predicate : constant Raw_Scan.Span := Raw_Field (Text, Reference, JSON_predicate);
              Is_Post : constant Boolean := Raw_String_Equal (Text, Predicate, Atom_CLAIM_POST);
              Is_Effects : constant Boolean := Raw_String_Equal (Text, Predicate, Atom_CLAIM_EFFECTS);
      begin (Is_Post or else Is_Effects or else Raw_String_Equal (Text, Predicate, Atom_CLAIM_AORTE))
        and then Permitted_Reference
          (Raw_Reference_Target (Text, Entities, Reference, Source, Functions, Procedures, Context),
           Scope, Is_Post, Is_Effects, Functions, Procedures, Context));

   function Raw_Output_Message
     (Text : Raw_Bytes.Sequence; Item : Raw_Scan.Span; Callee : String; IO_Loaded : Boolean) return Boolean is
     (for some G in Output_Global => Raw_String_Equal (Text, Item, Ghost_Output_Text (G, Callee, IO_Loaded)))
     with Ghost => Static, Pre => Callee'Length <= 4_096;

   function Raw_Procedure_Output_Message
     (Text : Raw_Bytes.Sequence; Item : Raw_Scan.Span; Name : Entity_Kind; Source : String; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Ghost => Static, Global => null;
   function Raw_Procedure_Output_Message
     (Text : Raw_Bytes.Sequence; Item : Raw_Scan.Span; Name : Entity_Kind; Source : String; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     ((for some P in 1 .. Procedures.Count =>
        Source_Name_Valid (Source, Procedures.Items (P))
        and then ((May_Call_Procedure (Name, P, Procedures, Context)
          and then Has_Writable_Formal (Procedures, Procedures.Items (P))
          and then Raw_Initializer_Message (Text, Item,
            Call_Name => Source (Procedures.Items (P).First .. Procedures.Items (P).After - 1)))
          or else (Earlier_Printer (Name, P, Procedures, Context)
            and then Raw_Output_Message (Text, Item,
              Source (Procedures.Items (P).First .. Procedures.Items (P).After - 1), Context.IO_Loaded))))
      or else (Context.Enabled and then Packages.Valid_Name (Source, Context.Package_Name) and then
        (for some R in 1 .. Context.Routine_Count =>
          Context.Routines (R).Kind = Packages.Procedure_Routine
          and then May_Call_Package_Procedure (Name, R, Procedures, Context)
          and then Packages.Valid_Name (Source, Context.Routines (R).Name)
          and then
            ((Context.Routines (R).Has_Explicit_Output
              and then Raw_Initializer_Message (Text, Item,
                Call_Name => Source
                  (Context.Routines (R).Name.First .. Context.Routines (R).Name.After - 1)))
             or else (Name = Main_Entity and then not Application_Metadata.Owns_Package (Context)
               and then Context.Routines (R).May_Output
               and then Raw_Output_Message (Text, Item, Source
                 (Context.Routines (R).Name.First .. Context.Routines (R).Name.After - 1), Context.IO_Loaded))
             or else (for some S in 1 .. Context.State_Count =>
               S > Context.Protected_State_Count and then Context.Routines (R).May_Write (S)
               and then Packages.Valid_Name (Source, Context.States (S))
               and then Raw_String_Equal (Text, Item, Package_Output_Text (Source, Context, R, S)))))));

   function Raw_Initialization_Index
     (Text : Raw_Bytes.Sequence; Message : Raw_Scan.Span; Source : String; Procedures : Procedure_Metadata;
      Name : Entity_Kind; Count : Procedure_Bindings.Formal_Count) return Procedure_Bindings.Formal_Count
     with Ghost => Static, Global => null,
       Pre => Count <= Procedures.Parameter_Count,
       Post => Raw_Initialization_Index'Result <= Count,
       Subprogram_Variant => (Decreases => Count);
   function Raw_Initialization_Index
     (Text : Raw_Bytes.Sequence; Message : Raw_Scan.Span; Source : String; Procedures : Procedure_Metadata;
      Name : Entity_Kind; Count : Procedure_Bindings.Formal_Count) return Procedure_Bindings.Formal_Count is
     (if Count = 0 then 0
      elsif Output_Formal (Name, Count, Procedures)
        and then Source_Name_Valid (Source, Procedures.Parameters (Count))
        and then Raw_String_Equal (Text, Message, Initialization_Message (Source, Procedures.Parameters (Count)))
      then Count
      else Raw_Initialization_Index (Text, Message, Source, Procedures, Name, Count - 1));

   function Raw_Termination_Policy (Text : Raw_Bytes.Sequence; Item, Entities : Raw_Scan.Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (declare Name : constant Entity_Kind := Raw_Entity_Name
        (Text, Raw_Referenced_Entity (Text, Entities, Raw_Field (Text, Item, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      begin Is_Local_Function (Name, Functions)
        and then Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_rule), Atom_SUBPROGRAM_TERMINATION)
        and then Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_severity), Atom_info)
        and then Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_how_proved), JSON_flow)
        and then Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_file), Application_Metadata.Declaration_File (Source, Context))
        and then Raw_Positive_Number (Text, Raw_Field (Text, Item, JSON_line))
        and then Raw_Positive_Number (Text, Raw_Field (Text, Item, JSON_col))
        and then Declaration_Site
          (Name, Raw_Coordinate_Value (Text, Raw_Field (Text, Item, JSON_line)),
           Raw_Coordinate_Value (Text, Raw_Field (Text, Item, JSON_col)), Source, Functions, Procedures, Context)
        and then Raw_String_Equal
          (Text, Raw_Field (Text, Raw_Field (Text, Item, JSON_message), JSON_text),
           Termination_Message (Name, Source => Source, Functions => Functions))
        and then Raw_Field (Text, Item, JSON_justification) = Raw_Scan.Missing
        and then Raw_Field (Text, Item, JSON_justified) = Raw_Scan.Missing
        and then Raw_Field (Text, Item, JSON_suppressed) = Raw_Scan.Missing
        and then Raw_Field (Text, Item, JSON_annot_kind) = Raw_Scan.Missing
        and then Raw_Field (Text, Item, JSON_justif_msg) = Raw_Scan.Missing)
     with Ghost => Static;

   function Raw_Initialization_Policy (Text : Raw_Bytes.Sequence; Item, Entities : Raw_Scan.Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (declare Name : constant Entity_Kind := Raw_Entity_Name
        (Text, Raw_Referenced_Entity (Text, Entities, Raw_Field (Text, Item, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
        Slot : constant List_Kind := Local_Slot
          (Name, Raw_Coordinate_Value (Text, Raw_Field (Text, Item, JSON_line)),
           Raw_Coordinate_Value (Text, Raw_Field (Text, Item, JSON_col)), Source, Context);
      begin (if Slot in Local_Witness then
          Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_file), Application_Metadata.Implementation_File (Source, Context))
          and then Raw_String_Equal (Text, Raw_Field (Text, Raw_Field (Text, Item, JSON_message), JSON_text),
            Local_Initialization_Message (Slot, Source, Context))
        else Initialization_Site
          (Raw_Initialization_Index
             (Text, Raw_Field (Text, Raw_Field (Text, Item, JSON_message), JSON_text),
              Source, Procedures, Name, Procedures.Parameter_Count),
           Raw_Coordinate_Value (Text, Raw_Field (Text, Item, JSON_line)),
           Raw_Coordinate_Value (Text, Raw_Field (Text, Item, JSON_col)), Source, Procedures, Context)
        and then Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_file), Application_Metadata.Declaration_File (Source, Context)))
        and then Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_rule), Atom_UNINITIALIZED)
        and then Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_severity), Atom_info)
        and then Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_how_proved), JSON_flow)
        and then Raw_Positive_Number (Text, Raw_Field (Text, Item, JSON_line))
        and then Raw_Positive_Number (Text, Raw_Field (Text, Item, JSON_col))
        and then Raw_Field (Text, Item, JSON_justification) = Raw_Scan.Missing
        and then Raw_Field (Text, Item, JSON_justified) = Raw_Scan.Missing
        and then Raw_Field (Text, Item, JSON_suppressed) = Raw_Scan.Missing
        and then Raw_Field (Text, Item, JSON_annot_kind) = Raw_Scan.Missing
        and then Raw_Field (Text, Item, JSON_justif_msg) = Raw_Scan.Missing)
     with Ghost => Static;

   function Raw_Formal_Advisory_Message
     (Text : Raw_Bytes.Sequence; Message : Raw_Scan.Span; Name : Entity_Kind; Source : String;
      Functions : Function_Metadata; Procedures : Procedure_Metadata;
      Only_Read : Boolean) return Boolean
     with Ghost => Static, Global => null;
   function Raw_Formal_Advisory_Message
     (Text : Raw_Bytes.Sequence; Message : Raw_Scan.Span; Name : Entity_Kind; Source : String;
      Functions : Function_Metadata; Procedures : Procedure_Metadata;
      Only_Read : Boolean) return Boolean is
     ((for some I in 1 .. Procedures.Parameter_Count =>
        Procedure_Input_Formal (Name, I, Procedures, Only_Read)
        and then Formal_Name_Valid (Source, Procedures.Parameters (I).First, Procedures.Parameters (I).After)
        and then Raw_String_Equal (Text, Message, Formal_Advisory_Text
          (Source, Procedures.Parameters (I).First, Procedures.Parameters (I).After, Only_Read)))
      or else (not Only_Read and then
        (for some I in 1 .. Functions.Parameter_Count =>
          Function_Input_Formal (Name, I, Functions)
          and then Formal_Name_Valid (Source, Functions.Parameters (I).First, Functions.Parameters (I).After)
          and then Raw_String_Equal (Text, Message, Formal_Advisory_Text
            (Source, Functions.Parameters (I).First, Functions.Parameters (I).After, False)))));

   function Raw_Diagnostic_Message
     (Text : Raw_Bytes.Sequence; Rule, Message, File : Raw_Scan.Span;
      Kind : List_Kind; Name : Entity_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Ghost => Static, Global => null;
   function Raw_Diagnostic_Message
     (Text : Raw_Bytes.Sequence; Rule, Message, File : Raw_Scan.Span;
      Kind : List_Kind; Name : Entity_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     ((Raw_String_Equal (Text, File, Application_Metadata.Declaration_File (Source, Context))
       and then
         ((Raw_String_Equal (Text, Rule, Atom_UNUSED_VARIABLE)
           and then Is_Local_Subprogram (Name, Functions, Procedures)
           and then (if Task_Reports.Scalar (Context) then
             Raw_String_Equal (Text, Message, Unused_Scalar_Input (Name, Source, Procedures))
           else Raw_Initializer_Message (Text, Message, True, Call_Name => Atom_Empty)))
          or else (Raw_String_Equal (Text, Rule, Atom_INOUT_ONLY_READ)
            and then Raw_Formal_Advisory_Message (Text, Message, Name, Source, Functions, Procedures, True))
          or else (Raw_String_Equal (Text, Rule, Atom_UNUSED_INITIAL_VALUE)
            and then Raw_Formal_Advisory_Message (Text, Message, Name, Source, Functions, Procedures, False))
          or else (Raw_String_Equal (Text, Rule, Atom_INEFFECTIVE)
            and then No_Effect_Text (Name, Source, Procedures)'Length > 0
            and then Raw_String_Equal (Text, Message, No_Effect_Text (Name, Source, Procedures)))))
      or else (Raw_String_Equal (Text, File, Application_Metadata.Implementation_File (Source, Context))
        and then
          ((Raw_String_Equal (Text, Rule, Atom_INEFFECTIVE)
            and then
              (Raw_Initializer_Message (Text, Message, Call_Name => Atom_Empty)
               or else (Context.With_Input and then Name = Main_Entity
                 and then Raw_Initializer_Message (Text, Message, Call_Name => Read_Line_Name))
               or else (Caller_Uses (Name, Procedures, Context) (Names.Output_Call)
                 and then Raw_Output_Message (Text, Message, Put_Line_Name, Context.IO_Loaded))
               or else (Caller_Uses (Name, Procedures, Context) (Names.Partial_Output_Call)
                 and then Raw_Output_Message (Text, Message, Put_Name, Context.IO_Loaded))
               or else Raw_Procedure_Output_Message (Text, Message, Name, Source, Procedures, Context)
               or else (Kind in Assignment_Diagnostics | Selected_Diagnostics
                 and then Raw_String_Equal (Text, Message, Atom_unused_assignment))
               or else Raw_String_Equal (Text, Message, Atom_statement_no_effect)))
           or else (Raw_String_Equal (Text, Rule, Atom_DEAD_CODE)
             and then Raw_String_Equal (Text, Message, Atom_statement_unreachable)))));

   function Raw_Check_Rule (Text : Raw_Bytes.Sequence; Rule : Raw_Scan.Span) return Application_Check_Kind is
     (if Raw_String_Equal (Text, Rule, Atom_VC_RANGE_CHECK) then Range_Check
      elsif Raw_String_Equal (Text, Rule, Atom_VC_LENGTH_CHECK) then Length_Check
      elsif Raw_String_Equal (Text, Rule, Atom_VC_OVERFLOW_CHECK) then Overflow_Check
      elsif Raw_String_Equal (Text, Rule, Atom_VC_DIVISION_CHECK) then Division_Check
      elsif Raw_String_Equal (Text, Rule, Atom_VC_INDEX_CHECK) then Index_Check
      elsif Raw_String_Equal (Text, Rule, Atom_VC_Ceiling) then Ceiling_Check
      elsif Raw_String_Equal (Text, Rule, Atom_VC_Task_Termination) then Task_Termination_Check
      else Unknown_Check)
     with Ghost => Static;

   function Raw_Reader_Policy (Text : Raw_Bytes.Sequence; Item, Entities : Raw_Scan.Span; Kind : List_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     return Boolean
     with Ghost => Static, Global => null;
   function Raw_Reader_Policy (Text : Raw_Bytes.Sequence; Item, Entities : Raw_Scan.Span; Kind : List_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     return Boolean is
     (declare Line : constant Coordinate := Raw_Coordinate_Value (Text, Raw_Field (Text, Item, JSON_line));
                 Column : constant Coordinate := Raw_Coordinate_Value (Text, Raw_Field (Text, Item, JSON_col));
                 Site : constant Reader.Duty := Reader.Site
                   (Line, Column, Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_rule), Reader.Preservation));
          begin
            (if Kind in Reader_Witness then Kind = Local_Witness'Last + Reader.Duty'Pos (Site)
             else
               (if Kind = Reader_Flow then
                  Site in Reader.Flow_Duty and then Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_how_proved), JSON_flow)
                else
                  Site in Reader.Proof_Duty and then Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_how_proved), Atom_prover)
                  and then Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_check_file), Reader.File (Site))
                  and then Raw_Coordinate_Value (Text, Raw_Field (Text, Item, JSON_check_line)) = Line
                  and then Raw_Coordinate_Value (Text, Raw_Field (Text, Item, JSON_check_col)) = Column)
               and then Raw_Entity_Name
                 (Text, Raw_Referenced_Entity (Text, Entities, Raw_Field (Text, Item, JSON_entity)),
                  Source, Functions, Procedures, Context) = Read_Line
               and then Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_file), Reader.File (Site))
               and then Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_rule), Reader.Rule (Site))
               and then Raw_String_Equal (Text, Raw_Field (Text, Raw_Field (Text, Item, JSON_message), JSON_text), Reader.Message (Site))
               and then Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_severity), Atom_info)
               and then Raw_String_Equal (Text, Raw_Field (Text, Raw_Field (Text, Item, JSON_unproved_status), JSON_status), Atom_unknown)
               and then Raw_Field (Text, Item, JSON_justification) = Raw_Scan.Missing
               and then Raw_Field (Text, Item, JSON_justified) = Raw_Scan.Missing
               and then Raw_Field (Text, Item, JSON_suppressed) = Raw_Scan.Missing
               and then Raw_Field (Text, Item, JSON_annot_kind) = Raw_Scan.Missing
               and then Raw_Field (Text, Item, JSON_justif_msg) = Raw_Scan.Missing));

   function Raw_Record_Policy (Text : Raw_Bytes.Sequence; Item, Entities : Raw_Scan.Span; Kind : List_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope)
     return Boolean
     with Ghost => Static, Global => null;

   function Raw_Record_Policy (Text : Raw_Bytes.Sequence; Item, Entities : Raw_Scan.Span; Kind : List_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope)
     return Boolean is
     (if Kind = References then Raw_Reference_Policy (Text, Entities, Item, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope)
      elsif Kind in Reader_Flow | Reader_Proof | Reader_Witness then
        Raw_Reader_Policy (Text, Item, Entities, Kind, Source, Functions, Procedures, Context)
      elsif Kind in First_Action_Clean | Second_Action_Clean | Third_Action_Clean then
        Raw_Entity_Name (Text, Raw_Referenced_Entity
             (Text, Entities, Raw_Field (Text, Item, JSON_entity)), Source, Functions, Procedures, Context) /=
          Procedure_Entity_Base + (if Kind = First_Action_Clean then 1 elsif Kind = Second_Action_Clean then 2 else 3)
      elsif Kind in Worker_Witness then
        Worker_Proof
          (Kind, Raw_Entity_Name (Text, Raw_Referenced_Entity
             (Text, Entities, Raw_Field (Text, Item, JSON_entity)), Source, Functions, Procedures, Context),
           Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_rule), Atom_VC_Ceiling),
           Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_rule), Atom_VC_Task_Termination),
           Raw_Coordinate_Value (Text, Raw_Field (Text, Item, JSON_line)),
           Raw_Coordinate_Value (Text, Raw_Field (Text, Item, JSON_col)), Source, Context)
      elsif Kind in Local_Witness then
        Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_rule), Atom_UNINITIALIZED)
        and then Local_Slot
          (Raw_Entity_Name (Text, Raw_Referenced_Entity
             (Text, Entities, Raw_Field (Text, Item, JSON_entity)), Source, Functions, Procedures, Context),
           Raw_Coordinate_Value (Text, Raw_Field (Text, Item, JSON_line)),
           Raw_Coordinate_Value (Text, Raw_Field (Text, Item, JSON_col)), Source, Context) = Kind
      elsif Kind = Ceiling_Witness then
        Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_rule), Atom_VC_Ceiling)
      elsif Kind in Termination_Witness then
        Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_rule), Atom_SUBPROGRAM_TERMINATION)
        and then Raw_Entity_Name (Text, Raw_Referenced_Entity
          (Text, Entities, Raw_Field (Text, Item, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) =
            Main_Entity + Kind - Argument_Postconditions
      elsif Kind in Initialization_Witness then
        Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_rule), Atom_UNINITIALIZED)
        and then Raw_Initialization_Index
          (Text, Raw_Field (Text, Raw_Field (Text, Item, JSON_message), JSON_text), Source, Procedures,
           Raw_Entity_Name (Text, Raw_Referenced_Entity (Text, Entities, Raw_Field (Text, Item, JSON_entity)),
             Source => Source, Functions => Functions, Procedures => Procedures, Context => Context), Procedures.Parameter_Count) =
          Kind - Initialization_Witness_Base
      elsif Kind = Main_Advisories then
        (Context.Workers.Count = 0 or else
          (Application_Metadata.Owns_Package (Context)
           and then Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_rule), Atom_operator_reassociation)))
        and then (not Application_Metadata.Owns_Package (Context)
          or else not Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_rule), Atom_array_initialization))
        and then Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_severity), Atom_warning)
        and then Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_how_proved), Atom_trivial)
        and then Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_file), Application_Metadata.Implementation_File (Source, Context))
        and then Raw_Positive_Number (Text, Raw_Field (Text, Item, JSON_line))
        and then Raw_Positive_Number (Text, Raw_Field (Text, Item, JSON_col))
        and then
          ((Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_rule), Atom_imprecise_image)
            and then Raw_Image_Message (Text, Raw_Field
              (Text, Raw_Field (Text, Item, JSON_message), JSON_text)))
           or else
             (Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_rule), Atom_array_initialization)
              and then Raw_String_Equal (Text, Raw_Field
                (Text, Raw_Field (Text, Item, JSON_message), JSON_text), Atom_array_initialization_message))
           or else
             (Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_rule), Atom_operator_reassociation)
              and then Raw_String_Equal (Text, Raw_Field
                (Text, Raw_Field (Text, Item, JSON_message), JSON_text), Atom_operator_reassociation_message)))
        and then Raw_String_Equal (Text, Raw_Field
          (Text, Raw_Field (Text, Item, JSON_unproved_status), JSON_status), Atom_unknown)
        and then Raw_Empty_Object (Text, Raw_Field (Text, Item, JSON_check_tree))
        and then Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_suppressed), Atom_Empty)
        and then Raw_Field (Text, Item, JSON_entity) = Raw_Scan.Missing
        and then Raw_Field (Text, Item, JSON_justification) = Raw_Scan.Missing
        and then Raw_Field (Text, Item, JSON_justified) = Raw_Scan.Missing
        and then Raw_Field (Text, Item, JSON_annot_kind) = Raw_Scan.Missing
        and then Raw_Field (Text, Item, JSON_justif_msg) = Raw_Scan.Missing
      elsif Kind in Main_Diagnostics then
        (not (Task_Reports.Scalar (Context) or else Context.With_Input) or else
          Raw_String_Equal (Text, Raw_Field (Text, Raw_Field (Text, Item, JSON_unproved_status), JSON_status), Atom_unknown))
        and then (Raw_Termination_Policy (Text, Item, Entities, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) or else
        Raw_Initialization_Policy (Text, Item, Entities, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) or else
        (Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_severity), Atom_warning)
        and then Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_how_proved), JSON_flow)
        and then Raw_Positive_Number (Text, Raw_Field (Text, Item, JSON_line))
        and then Raw_Positive_Number (Text, Raw_Field (Text, Item, JSON_col))
        and then Is_Application_Entity (Raw_Entity_Name (Text, Raw_Referenced_Entity
          (Text, Entities, Raw_Field (Text, Item, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context), Functions, Procedures)
        and then Task_Diagnostic_Site
          (Raw_Entity_Name (Text, Raw_Referenced_Entity
             (Text, Entities, Raw_Field (Text, Item, JSON_entity)), Source, Functions, Procedures, Context),
           Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_file), Application_Metadata.Implementation_File (Source, Context)),
           Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_file), Application_Metadata.Declaration_File (Source, Context)),
           Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_rule), Atom_UNUSED_VARIABLE)
             or else Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_rule), Atom_UNUSED_INITIAL_VALUE),
           Raw_Coordinate_Value (Text, Raw_Field (Text, Item, JSON_line)),
           Raw_Coordinate_Value (Text, Raw_Field (Text, Item, JSON_col)), Source, Procedures, Context)
        and then
          Raw_Diagnostic_Message
          (Text, Raw_Field (Text, Item, JSON_rule),
           Raw_Field (Text, Raw_Field (Text, Item, JSON_message), JSON_text), Raw_Field (Text, Item, JSON_file), Kind,
           Raw_Entity_Name (Text, Raw_Referenced_Entity (Text, Entities, Raw_Field (Text, Item, JSON_entity)),
             Source => Source, Functions => Functions, Procedures => Procedures, Context => Context),
           Source, Functions, Procedures, Context => Context)
        and then Raw_Field (Text, Item, JSON_justification) = Raw_Scan.Missing
        and then Raw_Field (Text, Item, JSON_justified) = Raw_Scan.Missing
        and then Raw_Field (Text, Item, JSON_suppressed) = Raw_Scan.Missing
        and then Raw_Field (Text, Item, JSON_annot_kind) = Raw_Scan.Missing
        and then Raw_Field (Text, Item, JSON_justif_msg) = Raw_Scan.Missing))
      elsif Kind in Postconditions | Put_Postconditions | Argument_Postconditions then
        Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_rule), Atom_VC_POSTCONDITION)
        and then Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_how_proved), Atom_prover)
        and then Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_file),
          (if Kind = Argument_Postconditions then Atom_silver_arguments_ads else Atom_silver_io_ads))
        and then Raw_Entity_Name (Text, Raw_Referenced_Entity
          (Text, Entities, Raw_Field (Text, Item, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) =
            (if Kind = Postconditions then Put_Line
             elsif Kind = Put_Postconditions then Put else First_Or_Default)
      else
        Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_severity), Atom_info)
        and then Raw_Positive_Number (Text, Raw_Field (Text, Item, JSON_line))
        and then Raw_Positive_Number (Text, Raw_Field (Text, Item, JSON_col))
        and then Raw_Field (Text, Item, JSON_justification) = Raw_Scan.Missing
        and then Raw_Field (Text, Item, JSON_justified) = Raw_Scan.Missing
        and then Raw_Field (Text, Item, JSON_suppressed) = Raw_Scan.Missing
        and then Raw_Field (Text, Item, JSON_annot_kind) = Raw_Scan.Missing
        and then Raw_Field (Text, Item, JSON_justif_msg) = Raw_Scan.Missing
        and then
          (if Kind = Main_Checks then
             Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_how_proved), Atom_prover)
             and then Application_Check_Site
               (Raw_Check_Rule (Text, Raw_Field (Text, Item, JSON_rule)),
                Raw_Entity_Name (Text, Raw_Referenced_Entity (Text, Entities, Raw_Field (Text, Item, JSON_entity)), Source, Functions, Procedures, Context),
                Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_file), Application_Metadata.Implementation_File (Source, Context)),
                Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_file), Application_Metadata.Declaration_File (Source, Context)),
                Raw_Case_String_Equal (Text, Raw_Field (Text, Raw_Field (Text, Item, JSON_message), JSON_text),
                  Ceiling_Message (Source, Context), Exact_Prefix => Ceiling_Message_Prefix'Length),
                Raw_String_Equal (Text, Raw_Field (Text, Raw_Field (Text, Item, JSON_message), JSON_text), Atom_Nontermination),
                Raw_String_Equal (Text, Raw_Field (Text, Raw_Field (Text, Item, JSON_message), JSON_text), Atom_Time_Range),
                Raw_String_Equal (Text, Raw_Field (Text, Raw_Field (Text, Item, JSON_unproved_status), JSON_status), Atom_unknown),
                Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_check_file), Application_Metadata.Implementation_File (Source, Context)),
                Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_check_file), Application_Metadata.Declaration_File (Source, Context)),
                Raw_Coordinate_Value (Text, Raw_Field (Text, Item, JSON_line)),
                Raw_Coordinate_Value (Text, Raw_Field (Text, Item, JSON_col)),
                Raw_Coordinate_Value (Text, Raw_Field (Text, Item, JSON_check_line)),
                Raw_Coordinate_Value (Text, Raw_Field (Text, Item, JSON_check_col)), Source, Functions, Procedures, Context)
           else
             (Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_how_proved), JSON_flow)
              or else Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_how_proved), Atom_prover)
              or else Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_how_proved), Atom_trivial))
             and then Raw_Nonempty_String (Text, Raw_Field (Text, Item, JSON_rule))
             and then (Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_file), Atom_silver_io_ads)
               or else Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_file), Atom_silver_io_adb)
               or else Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_file), Atom_silver_output_libc_ads)
               or else Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_file), Atom_silver_arguments_ads)
               or else Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_file), Atom_silver_arguments_adb)
               or else Raw_String_Equal (Text, Raw_Field (Text, Item, JSON_file), Atom_silver_runtime_ads))
             and then Raw_Entity_Name (Text, Raw_Referenced_Entity
               (Text, Entities, Raw_Field (Text, Item, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) /= Unknown));

   function Raw_Assumption_Sets_From
     (Text : Raw_Bytes.Sequence; Items, Entities : Raw_Scan.Span; Position : Raw_Scan.Offset;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope; Seen : Assumption_Sets) return Boolean
     with Ghost => Static, Global => null,
       Pre => Raw_Scan.Valid (Text, Items)
         and then Position >= Items.First + 1 and then Position <= Raw_Bytes.Length (Text) + 1,
       Subprogram_Variant => (Decreases => (Raw_Bytes.Length (Text) + 1) - Position);

   function Raw_Assumption_Sets_From
     (Text : Raw_Bytes.Sequence; Items, Entities : Raw_Scan.Span; Position : Raw_Scan.Offset;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope; Seen : Assumption_Sets) return Boolean is
     (declare M : constant Raw_Scan.Member := Raw_Scan.Item_Spec (Text, Items, Position);
      begin
        (case M.State is
           when Raw_Scan.Broken => False,
           when Raw_Scan.Finished => Complete_Assumptions (Seen, Scope, Context),
           when Raw_Scan.Present =>
             (declare Target : constant Entity_Kind :=
                        Raw_Reference_Target (Text, Entities, M.Value, Source, Functions, Procedures, Context);
                      Predicate : constant Raw_Scan.Span := Raw_Field (Text, M.Value, JSON_predicate);
                      Token : constant Assumption_Kind := Token_Kind
                        (Raw_String_Equal (Text, Predicate, Atom_CLAIM_EFFECTS),
                         Raw_String_Equal (Text, Predicate, Atom_CLAIM_POST));
              begin not Seen (Target) (Token)
                and then Raw_Assumption_Sets_From
                  (Text, Items, Entities, M.Next, Source, Functions, Procedures, Context,
                   Scope, Add_Assumption (Seen, Target, Token)))));

   function Raw_List_From
     (Text : Raw_Bytes.Sequence; Items, Entities : Raw_Scan.Span; Kind : List_Kind; Position : Raw_Scan.Offset;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope)
     return List_Summary
     with Ghost => Static, Global => null,
       Pre => Raw_Scan.Valid (Text, Items)
         and then Position >= Items.First + 1 and then Position <= Raw_Bytes.Length (Text) + 1,
       Subprogram_Variant => (Decreases => (Raw_Bytes.Length (Text) + 1) - Position);

   function Raw_List_From
     (Text : Raw_Bytes.Sequence; Items, Entities : Raw_Scan.Span; Kind : List_Kind; Position : Raw_Scan.Offset;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope)
     return List_Summary is
     (declare M : constant Raw_Scan.Member := Raw_Scan.Item_Spec (Text, Items, Position);
      begin
        (case M.State is
           when Raw_Scan.Broken => (False, False, False),
           when Raw_Scan.Finished => (True, True, False),
           when Raw_Scan.Present =>
             (declare Rest : constant List_Summary :=
                 Raw_List_From (Text, Items, Entities, Kind, M.Next, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope);
                      Good : constant Boolean := Raw_Record_Policy (Text, M.Value, Entities, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope);
              begin (Rest.Well_Formed and (Kind not in Exact_Witness or else not (Good and Rest.Has_OK)),
                     Good and Rest.Every_OK, Good or Rest.Has_OK))));

   function Raw_List_Spec
     (Text : Raw_Bytes.Sequence; Items, Entities : Raw_Scan.Span; Kind : List_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope) return Boolean
     with Ghost => Static, Global => null;

   function Raw_List_Spec
     (Text : Raw_Bytes.Sequence; Items, Entities : Raw_Scan.Span; Kind : List_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope) return Boolean is
     (Raw_Scan.Valid (Text, Items) and then Raw_Bytes.Get (Text, Items.First) = '['
        and then Raw_Bytes.Get (Text, Items.Last) = ']'
        and then (if Kind = References and then Scope.Owner in Worker_Entity then
          Raw_Scan.Item_Spec (Text, Items, Items.First + 1).State = Raw_Scan.Present)
        and then (if Protected_Assumptions (Kind, Scope, Context) then Raw_Assumption_Sets_From
          (Text, Items, Entities, Items.First + 1, Source, Functions, Procedures, Context, Scope, No_Assumptions))
        and then List_Policy (Raw_List_From (Text, Items, Entities, Kind, Items.First + 1, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope), Kind));

   function Raw_Required_Effects_Spec
     (Text : Raw_Bytes.Sequence; Flow, Entities : Raw_Scan.Span; Source : String;
      Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
      return Task_Reports.Action_Effects is
     (if Context.Workers.Count = 0 or else not Application_Metadata.Owns_Package (Context) then Task_Reports.No_Actions
      else (First => Raw_List_Spec (Text, Flow, Entities, First_Action_Clean, Source, Functions, Procedures, Context),
            Second => Context.Protected_Routine_Count = 2 and then
              Raw_List_Spec (Text, Flow, Entities, Second_Action_Clean, Source, Functions, Procedures, Context),
            Third => Task_Reports.Scalar (Context) and then
              Raw_List_Spec (Text, Flow, Entities, Third_Action_Clean, Source, Functions, Procedures, Context)))
     with Ghost => Static, Global => null;

   function Raw_Dependencies_From
     (Text : Raw_Bytes.Sequence; Items, Entities : Raw_Scan.Span; Position : Raw_Scan.Offset;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Kind : Audit_Kind; Check : Main_Dependency_Check; Required : Claim_Needs;
      Seen : Claim_Registry) return Boolean
     with Ghost => Static, Global => null,
       Pre => Raw_Scan.Valid (Text, Items)
         and then Position >= Items.First + 1 and then Position <= Raw_Bytes.Length (Text) + 1,
       Subprogram_Variant => (Decreases => (Raw_Bytes.Length (Text) + 1) - Position);

   function Raw_Dependencies_From
     (Text : Raw_Bytes.Sequence; Items, Entities : Raw_Scan.Span; Position : Raw_Scan.Offset;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Kind : Audit_Kind; Check : Main_Dependency_Check; Required : Claim_Needs;
      Seen : Claim_Registry) return Boolean is
     (declare M : constant Raw_Scan.Member := Raw_Scan.Item_Spec (Text, Items, Position);
      begin
        (case M.State is
           when Raw_Scan.Broken => False,
           when Raw_Scan.Finished => Claims_Complete (Seen, Kind, Context, Required),
           when Raw_Scan.Present =>
             (declare Claim : constant Raw_Scan.Span := Raw_Field (Text, M.Value, JSON_claim);
                      Owner : constant Entity_Kind := Raw_Reference_Target
                        (Text, Entities, Claim, Source, Functions, Procedures, Context);
                      Effects : constant Boolean :=
                        Raw_String_Equal (Text, Raw_Field (Text, Claim, JSON_predicate), Atom_CLAIM_EFFECTS);
                      Post : constant Boolean :=
                        Raw_String_Equal (Text, Raw_Field (Text, Claim, JSON_predicate), Atom_CLAIM_POST);
              begin Raw_Reference_Policy (Text, Entities, Claim, Source, Functions, Procedures, Context, Claim_Scope (Kind))
                and then Fresh_Claim (Seen, Kind, Owner, Effects, Post, Context)
                and then Raw_List_Spec
                  (Text, Raw_Field (Text, M.Value, JSON_assumptions), Entities, References,
                   Source, Functions, Procedures, Context,
                   Assumption_Scope (Owner, Kind, Check, Procedures, Context, Effects))
                and then Raw_Dependencies_From
                  (Text, Items, Entities, M.Next, Source, Functions, Procedures, Context, Kind, Check, Required,
                   Add_Claim (Seen, Kind, Owner, Effects, Post, Context)))));

   function Raw_Dependencies_Spec (Text : Raw_Bytes.Sequence; Items, Entities : Raw_Scan.Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Kind : Audit_Kind; Check : Main_Dependency_Check; Required : Claim_Needs) return Boolean
     with Ghost => Static, Global => null;

   function Raw_Dependencies_Spec (Text : Raw_Bytes.Sequence; Items, Entities : Raw_Scan.Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Kind : Audit_Kind; Check : Main_Dependency_Check; Required : Claim_Needs) return Boolean is
     (Raw_Scan.Valid (Text, Items) and then Raw_Bytes.Get (Text, Items.First) = '['
      and then Raw_Bytes.Get (Text, Items.Last) = ']'
      and then Raw_Dependencies_From (Text, Items, Entities, Items.First + 1,
        Source, Functions, Procedures, Context, Kind, Check, Required, No_Registered_Claims));

   function Raw_Map_Name
     (Text : Raw_Bytes.Sequence; Items, Entities : Raw_Scan.Span; M : Raw_Scan.Member;
      Kind : Audit_Kind; Coverage : Boolean;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Entity_Kind
     with Ghost => Static, Global => null,
       Pre => M.State = Raw_Scan.Present and then Raw_Scan.Valid (Text, M.Key)
         and then Raw_Scan.Valid (Text, M.Value);

   function Raw_Map_Name
     (Text : Raw_Bytes.Sequence; Items, Entities : Raw_Scan.Span; M : Raw_Scan.Member;
      Kind : Audit_Kind; Coverage : Boolean;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Entity_Kind is
     (if M.Key.Last - M.Key.First < 1 then Unknown
      elsif Coverage then
        (declare Name : constant Entity_Kind := Raw_Entity_Name
            (Text, Raw_Field_Key (Text, Entities, (M.Key.First + 1, M.Key.Last - 1)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
         begin
           (if Expected_Coverage (Name, Kind, Functions => Functions, Procedures => Procedures)'Length = 0
              or else not Raw_String_Equal (Text, M.Value, Expected_Coverage (Name, Kind, Functions => Functions, Procedures => Procedures))
            then Unknown else Name))
      elsif Raw_Field_Key (Text, Items, (M.Key.First + 1, M.Key.Last - 1)) /= M.Value
      then Unknown
      else Raw_Entity_Name (Text, M.Value, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context));

   function Raw_Map_From (Text : Raw_Bytes.Sequence; Items, Entities : Raw_Scan.Span;
                      Kind : Audit_Kind; Coverage : Boolean; Position : Raw_Scan.Offset;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     return Entity_Summary
     with Ghost => Static, Global => null,
       Pre => Raw_Scan.Valid (Text, Items)
         and then Position >= Items.First + 1 and then Position <= Raw_Bytes.Length (Text) + 1,
       Subprogram_Variant => (Decreases => (Raw_Bytes.Length (Text) + 1) - Position);

   function Raw_Map_From (Text : Raw_Bytes.Sequence; Items, Entities : Raw_Scan.Span;
                      Kind : Audit_Kind; Coverage : Boolean; Position : Raw_Scan.Offset;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     return Entity_Summary is
     (declare M : constant Raw_Scan.Member := Raw_Scan.Member_Spec (Text, Items, Position);
      begin
        (case M.State is
           when Raw_Scan.Broken => (False, False, No_Entities),
           when Raw_Scan.Finished => (True, True, No_Entities),
           when Raw_Scan.Present =>
             (declare Name : constant Entity_Kind := Raw_Map_Name (Text, Items, Entities, M, Kind, Coverage, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
                      Rest : constant Entity_Summary := Raw_Map_From (Text, Items, Entities, Kind, Coverage, M.Next, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
              begin
                (Rest.Well_Formed and Name /= Unknown,
                 Rest.Unique and not Rest.Seen (Name),
                 Remember (Rest.Seen, Name)))));

   function Raw_Map_Spec (Text : Raw_Bytes.Sequence; Items, Entities : Raw_Scan.Span;
                      Kind : Audit_Kind; Coverage : Boolean;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Ghost => Static, Global => null;

   function Raw_Map_Spec (Text : Raw_Bytes.Sequence; Items, Entities : Raw_Scan.Span;
                      Kind : Audit_Kind; Coverage : Boolean;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (Raw_Scan.Valid (Text, Items) and then Raw_Bytes.Get (Text, Items.First) = '{'
      and then Raw_Bytes.Get (Text, Items.Last) = '}'
      and then Map_Policy
        (No_Entities, Raw_Map_From (Text, Items, Entities, Kind, Coverage, Items.First + 1, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context), Kind, Coverage, Functions => Functions, Procedures => Procedures, Context => Context));

   function Raw_Object_Policy (Text : Raw_Bytes.Sequence; Object : Raw_Scan.Span; Kind : Audit_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     return Boolean
     with Ghost => Static, Global => null;

   function Raw_Object_Policy (Text : Raw_Bytes.Sequence; Object : Raw_Scan.Span; Kind : Audit_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     return Boolean is
     (declare Entities : constant Raw_Scan.Span := Raw_Field (Text, Object, JSON_entities);
      begin
        Application_Metadata.Valid (Source, Context)
        and then Application_Metadata.Owned_Views_Match (Context, Functions, Procedures)
        and then Task_Reports.Valid (Source, Context, Functions, Procedures)
        and then Raw_String_Equal (Text, Raw_Field (Text, Object, JSON_progress), Atom_PROGRESS_PROOF)
        and then Raw_String_Equal (Text, Raw_Field (Text, Object, JSON_stop_reason), Atom_STOP_REASON_NONE)
        and then Raw_Empty_Array (Text, Raw_Field (Text, Object, JSON_skip_flow_proof))
        and then Raw_Empty_Array (Text, Raw_Field (Text, Object, JSON_skip_proof))
        and then Raw_Empty_Array (Text, Raw_Field (Text, Object, JSON_pragma_assume))
        and then (if Kind in Application_Audit and then not Context.With_Input then
          Raw_List_Spec (Text, Raw_Field (Text, Object, JSON_warn_error), Entities, Main_Advisories, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
          else Raw_Empty_Array (Text, Raw_Field (Text, Object, JSON_warn_error)))
        and then Raw_Map_Spec (Text, Entities, Entities, Kind, False, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
        and then Raw_Map_Spec (Text, Raw_Field (Text, Object, JSON_spark), Entities, Kind, True, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
        and then Raw_List_Spec (Text, Raw_Field (Text, Object, JSON_flow), Entities,
          Flow_List (Kind), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
        and then Raw_List_Spec (Text, Raw_Field (Text, Object, JSON_proof), Entities,
                           (if Kind in Application_Audit then Main_Checks elsif Kind = Reader_Body then Reader_Proof else Checks), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
        and then (if Kind in Application_Audit then
          (if Application_Metadata.Owns_Package (Context) and then Task_Reports.Scalar (Context) then
             Raw_List_Spec (Text, Raw_Field (Text, Object, JSON_flow), Entities, Request_Witness,
               Source, Functions, Procedures, Context) and then
             Raw_List_Spec (Text, Raw_Field (Text, Object, JSON_flow), Entities, Candidate_Witness,
               Source, Functions, Procedures, Context)) and then
          (for all I in 1 .. Worker_Witness_Count (Context) => Raw_List_Spec
            (Text, Raw_Field (Text, Object, JSON_proof), Entities, Ceiling_Witness + I,
             Source, Functions, Procedures, Context)) and then
          (if Context.Ceiling = Application_Metadata.Required then Raw_List_Spec
            (Text, Raw_Field (Text, Object, JSON_proof), Entities, Ceiling_Witness, Source, Functions, Procedures, Context)) and then
          (for all I in 1 .. Functions.Count => Raw_List_Spec
            (Text, Raw_Field (Text, Object, JSON_flow), Entities, Argument_Postconditions + I, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)) and then
          (for all I in 1 .. Procedures.Parameter_Count =>
             (if Required_Output (I, Procedures) then Raw_List_Spec
               (Text, Raw_Field (Text, Object, JSON_flow), Entities, Initialization_Witness_Base + I,
                Source => Source, Functions => Functions, Procedures => Procedures, Context => Context))))
        and then (for all Check in Main_Dependency_Check =>
          (if Check_Required (Check, Kind, Context) then
            Raw_Dependencies_Spec (Text, Raw_Field (Text, Object, JSON_assumptions), Entities,
              Source, Functions, Procedures, Context, Kind, Check,
              (Actions => Raw_Required_Effects_Spec (Text, Raw_Field (Text, Object, JSON_flow), Entities,
                Source, Functions, Procedures, Context),
               Main_Safety => not Raw_Empty_Array (Text, Raw_Field (Text, Object, JSON_proof)),
               Main_Effects => Raw_Empty_Array (Text, Raw_Field (Text, Object, JSON_flow)))) = (Check = All_Links)))
        and then (if Kind = Input_Libc_Interface then
            Raw_Empty_Array (Text, Raw_Field (Text, Object, JSON_flow))
            and then Raw_Empty_Array (Text, Raw_Field (Text, Object, JSON_proof))
          elsif Kind = Reader_Body then
            (for all I in Reader_Flow_Witness => Raw_List_Spec
              (Text, Raw_Field (Text, Object, JSON_flow), Entities, I, Source, Functions, Procedures, Context))
            and then (for all I in Reader_Proof_Witness => Raw_List_Spec
              (Text, Raw_Field (Text, Object, JSON_proof), Entities, I, Source, Functions, Procedures, Context))
          else Kind in Libc_Interface | Argv_Interface | Application_Audit or else
          (not Raw_Empty_Array (Text, Raw_Field (Text, Object, JSON_flow))
           and then not Raw_Empty_Array (Text, Raw_Field (Text, Object, JSON_proof))
           and then Raw_List_Spec (Text, Raw_Field (Text, Object, JSON_proof), Entities,
             (if Kind = IO_Body then Postconditions else Argument_Postconditions), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
           and then (if Kind = IO_Body then Raw_List_Spec
             (Text, Raw_Field (Text, Object, JSON_proof), Entities, Put_Postconditions, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)))));

   function Raw_Report_Policy (Report : Raw_Bytes.Sequence; Kind : Audit_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (declare Start : constant Raw_Scan.Offset := Raw_Scan.Space_End (Report, 1);
              Last : constant Raw_Scan.Offset := Raw_Scan.Value_Spec (Report, Start);
      begin Last /= 0
        and then Raw_Scan.Space_End (Report, Last + 1) = Raw_Bytes.Length (Report) + 1
        and then Raw_Object_Policy (Report, (Start, Last), Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context))
     with Ghost => Static;

   function Unbounded_Runtime_Report_Policy
     (Report : Raw_Bytes.Sequence; Kind : Report_Kind) return Boolean is
     (Raw_Report_Policy (Report, Audit_Of (Kind), Atom_Empty, Empty_Functions, Empty_Procedures, Context => Empty_Context));

   function Unbounded_Application_Report_Policy
     (Report : Raw_Bytes.Sequence; Kind : Application_Kind := Argument_Output;
      Source : String := ""; Functions : Function_Metadata := Empty_Functions;
      Procedures : Procedure_Metadata := Empty_Procedures; Context : Application_Context := Empty_Context) return Boolean is
     ((if Context.With_Input then
          Input_Context (Kind, Functions, Procedures, Context) and then
          (for some View in Input_Audit =>
             Raw_Report_Policy (Report, View, Source, Functions, Procedures, Context))
       else Raw_Report_Policy (Report, Audit_Of (Kind, False), Source, Functions, Procedures, Context)
      or else Raw_Report_Policy (Report, Audit_Of (Kind, True), Source, Functions, Procedures, Context)));

   --  This agreement is about field bytes and malformed/missing observations.
   --  Raw positions and the original sequence have no storage bound.
   function Mixed_Content
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span) return Boolean is
     (Text'First = 1 and then Raw_Scan.Valid (Raw, L) and then Valid (Text, R)
      and then L.Last - L.First = SPARK.Big_Integers.To_Big_Integer (R.Last - R.First)
      and then Raw_Scan.Window_Matches (Raw, L.First, Text (R.First .. R.Last)))
     with Ghost => Static;

   function Mixed_Field
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span) return Boolean is
     (if L = Raw_Scan.Missing then R = Missing
      elsif L = Raw_Scan.Malformed then R = Malformed
      else Mixed_Content (Raw, L, Text, R))
     with Ghost => Static;

   procedure Literal_Window_Congruence
     (Raw : Raw_Bytes.Sequence; First : Raw_Scan.Offset; Text, Expected : String)
     with Ghost => Static, Global => null,
       Pre => Text'Length = Expected'Length
         and then Raw_Scan.Window_Matches (Raw, First, Text),
       Post => Raw_Literal_At (Raw, First, Expected) = (Text = Expected)
   is
   begin
      if Text = Expected then
         pragma Assert (for all I in Expected'Range =>
           Raw_Bytes.Get (Raw, First + SPARK.Big_Integers.To_Big_Integer (I - Expected'First)) =
             Expected (I));
      elsif Raw_Literal_At (Raw, First, Expected) then
         for I in Text'Range loop
            pragma Assert (I - Text'First < Expected'Length);
            pragma Assert
              (Text (I) = Raw_Bytes.Get
                 (Raw, First + SPARK.Big_Integers.To_Big_Integer (I - Text'First)));
            pragma Assert (Text (I) = Expected (Expected'First + (I - Text'First)));
            pragma Loop_Invariant (for all J in Text'First .. I =>
              Text (J) = Expected (Expected'First + (J - Text'First)));
         end loop;
      end if;
   end Literal_Window_Congruence;

   procedure Mixed_String_Congruence
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span; Expected : String)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, L, Text, R),
       Post => Raw_String_Equal (Raw, L, Expected) = String_Equal (Text, R, Expected)
   is
   begin
      if Mixed_Content (Raw, L, Text, R) then
         pragma Assert (Raw_Bytes.Get (Raw, L.First) = Text (R.First));
         pragma Assert (Raw_Bytes.Get (Raw, L.Last) = Text (R.Last));
         if R.Last - R.First >= 1 and then (R.Last - R.First) - 1 = Expected'Length then
            pragma Assert (Raw_Scan.Window_Matches
              (Raw, L.First + 1, Text (R.First + 1 .. R.Last - 1)));
            Literal_Window_Congruence
              (Raw, L.First + 1, Text (R.First + 1 .. R.Last - 1), Expected);
         end if;
      end if;
   end Mixed_String_Congruence;

   procedure Mixed_Byte_Correspondence
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Content (Raw, L, Text, R),
       Post => (for all I in Raw =>
         (if I >= L.First and then I <= L.Last then
            I - L.First <= SPARK.Big_Integers.To_Big_Integer (R.Last - R.First)
            and then Raw_Bytes.Get (Raw, I) =
              Text (R.First + SPARK.Big_Integers.To_Integer (I - L.First))))
   is
   begin
      pragma Assert (for all I in Raw =>
        (if I >= L.First and then I <= L.Last then
           I - L.First <= SPARK.Big_Integers.To_Big_Integer (R.Last - R.First)));
   end Mixed_Byte_Correspondence;

   procedure Mixed_Coordinate
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length and then Mixed_Field (Raw, L, Text, R),
       Post => Raw_Coordinate_Value (Raw, L) = Coordinate_Value (Text, R)
   is
   begin
      if L = Raw_Scan.Missing or else L = Raw_Scan.Malformed then
         pragma Assert (not Raw_Scan.Valid (Raw, L) and then not Valid (Text, R));
         return;
      end if;
      pragma Assert (Mixed_Content (Raw, L, Text, R));
      pragma Assert (Raw_Scan.Valid (Raw, L) and then Valid (Text, R));
      pragma Assert (L.Last - L.First = To_Big_Integer (R.Last - R.First));
      if R.Last - R.First >= 5 then return; end if;
      declare
         Native : constant String := Coordinate_Digits (Text, R);
         Original : constant String := Raw_Scan.Window (Raw, L.First, Native'Length);
      begin
         Raw_Scan.Matching_Windows (Raw, L.First, Native, Original);
         pragma Assert (Same_Coordinate_Digits (Native, Original));
      end;
   end Mixed_Coordinate;

   procedure Mixed_Basic_Tests
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, L, Text, R),
       Post => Raw_Positive_Number (Raw, L) = Positive_Number (Text, R)
         and then Raw_Nonempty_String (Raw, L) = Nonempty_String (Text, R)
   is
   begin
      if Mixed_Content (Raw, L, Text, R) then
         Mixed_Byte_Correspondence (Raw, L, Text, R);
         pragma Assert (Raw_Bytes.Get (Raw, L.First) = Text (R.First));
         pragma Assert (Raw_Bytes.Get (Raw, L.Last) = Text (R.Last));
      end if;
   end Mixed_Basic_Tests;

   procedure Mixed_Output_Message
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span;
      Callee : String; IO_Loaded : Boolean)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length and then Callee'Length <= 4_096
         and then Mixed_Field (Raw, L, Text, R),
       Post => Raw_Output_Message (Raw, L, Callee, IO_Loaded) = Output_Message (Text, R, Callee, IO_Loaded)
   is
   begin
      for G in Output_Global loop
         Mixed_String_Congruence (Raw, L, Text, R, Ghost_Output_Text (G, Callee, IO_Loaded));
         pragma Loop_Invariant (for all I in Output_Global'First .. G =>
           Raw_String_Equal (Raw, L, Ghost_Output_Text (I, Callee, IO_Loaded)) =
           String_Equal (Text, R, Ghost_Output_Text (I, Callee, IO_Loaded)));
      end loop;
   end Mixed_Output_Message;

   procedure Mixed_Initializer_Message
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span; Unused_Formal : Boolean := False; Call_Name : String := "")
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Call_Name'Length <= 4_096
         and then Mixed_Field (Raw, L, Text, R),
       Post => Raw_Initializer_Message (Raw, L, Unused_Formal, Call_Name) = Initializer_Message (Text, R, Unused_Formal, Call_Name)
   is
      Prefix : constant String :=
        (if Call_Name'Length > 0 then Procedure_Output_Prefix
         elsif Unused_Formal then Unused_Formal_Prefix else Initialization_Prefix);
      Suffix : constant String :=
        (if Call_Name'Length > 0 then Procedure_Output_Middle & Call_Name & Procedure_Output_Suffix
         elsif Unused_Formal then Unused_Formal_Suffix else Initialization_Suffix);
   begin
      if Mixed_Content (Raw, L, Text, R) then
         Mixed_Byte_Correspondence (Raw, L, Text, R);
         if (R.Last - R.First) + 1 > Prefix'Length + Suffix'Length then
            Literal_Window_Congruence
              (Raw, L.First, Text (R.First .. (R.First + Prefix'Length) - 1), Prefix);
            Literal_Window_Congruence
              (Raw, L.Last - SPARK.Big_Integers.To_Big_Integer (Suffix'Length) + 1,
               Text ((R.Last - Suffix'Length) + 1 .. R.Last), Suffix);
         end if;
      end if;
   end Mixed_Initializer_Message;

   procedure Mixed_Procedure_Output_Message
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span;
      Name : Entity_Kind; Source : String; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, L, Text, R),
       Post => Raw_Procedure_Output_Message (Raw, L, Name, Source, Procedures, Context => Context) =
         Procedure_Output_Message (Text, R, Name, Source, Procedures, Context => Context)
   is
   begin
      for P in 1 .. Procedures.Count loop
         pragma Loop_Invariant (for all I in 1 .. P - 1 =>
           (if Source_Name_Valid (Source, Procedures.Items (I)) then
             Raw_Output_Message (Raw, L, Source (Procedures.Items (I).First .. Procedures.Items (I).After - 1), Context.IO_Loaded) =
             Output_Message (Text, R, Source (Procedures.Items (I).First .. Procedures.Items (I).After - 1), Context.IO_Loaded)
             and then Raw_Initializer_Message (Raw, L,
               Call_Name => Source (Procedures.Items (I).First .. Procedures.Items (I).After - 1)) =
             Initializer_Message (Text, R,
               Call_Name => Source (Procedures.Items (I).First .. Procedures.Items (I).After - 1))));
         if Source_Name_Valid (Source, Procedures.Items (P)) then
            Mixed_Output_Message (Raw, L, Text, R, Source (Procedures.Items (P).First .. Procedures.Items (P).After - 1), Context.IO_Loaded);
            Mixed_Initializer_Message (Raw, L, Text, R,
              Call_Name => Source (Procedures.Items (P).First .. Procedures.Items (P).After - 1));
         end if;
      end loop;
      for P in 1 .. Context.Routine_Count loop
         pragma Loop_Invariant (for all I in 1 .. P - 1 =>
           (if Packages.Valid_Name (Source, Context.Routines (I).Name) then
             Raw_Output_Message (Raw, L, Source (Context.Routines (I).Name.First .. Context.Routines (I).Name.After - 1), Context.IO_Loaded) =
             Output_Message (Text, R, Source (Context.Routines (I).Name.First .. Context.Routines (I).Name.After - 1), Context.IO_Loaded)
             and then Raw_Initializer_Message (Raw, L,
               Call_Name => Source
                 (Context.Routines (I).Name.First .. Context.Routines (I).Name.After - 1)) =
             Initializer_Message (Text, R,
               Call_Name => Source
                 (Context.Routines (I).Name.First .. Context.Routines (I).Name.After - 1)))
           and then (for all S in 1 .. Context.State_Count =>
             Raw_String_Equal (Raw, L, Package_Output_Text (Source, Context, I, S)) =
             String_Equal (Text, R, Package_Output_Text (Source, Context, I, S))));
         if Packages.Valid_Name (Source, Context.Routines (P).Name) then
            Mixed_Output_Message (Raw, L, Text, R, Source (Context.Routines (P).Name.First .. Context.Routines (P).Name.After - 1), Context.IO_Loaded);
            Mixed_Initializer_Message (Raw, L, Text, R,
              Call_Name => Source
                (Context.Routines (P).Name.First .. Context.Routines (P).Name.After - 1));
         end if;
         for S in 1 .. Context.State_Count loop
            pragma Loop_Invariant (for all I in 1 .. S - 1 =>
              Raw_String_Equal (Raw, L, Package_Output_Text (Source, Context, P, I)) =
              String_Equal (Text, R, Package_Output_Text (Source, Context, P, I)));
            Mixed_String_Congruence
              (Raw, L, Text, R, Package_Output_Text (Source, Context, P, S));
         end loop;
      end loop;
   end Mixed_Procedure_Output_Message;

   procedure Mixed_Test_Congruence
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, L, Text, R),
       Post => Raw_Positive_Number (Raw, L) = Positive_Number (Text, R)
         and then Raw_Nonempty_String (Raw, L) = Nonempty_String (Text, R)
         and then Raw_Initializer_Message (Raw, L) = Initializer_Message (Text, R)
         and then Raw_Initializer_Message (Raw, L, True) = Initializer_Message (Text, R, True)
   is
   begin
      Mixed_Basic_Tests (Raw, L, Text, R);
      Mixed_Initializer_Message (Raw, L, Text, R);
      Mixed_Initializer_Message (Raw, L, Text, R, True);
   end Mixed_Test_Congruence;

   package Projection_Observations renames Silver_Report_Projection_Observations;
   type Field_Projection_Kind is (Preserved_Value, Check_List_Value);

   function Raw_Field_Agreement
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span;
      Projected : Raw_Bytes.Sequence; R : Raw_Scan.Span;
      Kind : Field_Projection_Kind := Preserved_Value) return Boolean is
     (if L = Raw_Scan.Missing then R = Raw_Scan.Missing
      elsif L = Raw_Scan.Malformed then R = Raw_Scan.Malformed
      elsif Kind = Preserved_Value then Projection_Observations.Same_Content (Raw, L, Projected, R)
      else Projection_Observations.Check_List (Raw, L, Projected, R))
     with Ghost => Static;

   procedure Raw_Merge_Agreement
     (Raw : Raw_Bytes.Sequence; L1, L2 : Raw_Scan.Span;
      Projected : Raw_Bytes.Sequence; R1, R2 : Raw_Scan.Span; Kind : Field_Projection_Kind)
     with Ghost => Static, Global => null,
       Pre => Raw_Field_Agreement (Raw, L1, Projected, R1, Kind)
         and then Raw_Field_Agreement (Raw, L2, Projected, R2, Kind),
       Post => Raw_Field_Agreement
         (Raw, Raw_Merge_Field (L1, L2), Projected, Raw_Merge_Field (R1, R2), Kind)
   is
   begin
      null;
   end Raw_Merge_Agreement;

   --  An observation of one named lookup, before duplicate-sensitive merging.
   --  The result policy is not part of this member relation.
   function Field_Query_Observations
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; LP : Raw_Scan.Offset;
      Projected : Raw_Bytes.Sequence; R : Raw_Scan.Span; RP : Raw_Scan.Offset;
      Name : String; Kind : Field_Projection_Kind) return Boolean
     with Ghost => Static, Global => null,
       Pre => Raw_Scan.Valid (Raw, L) and then Raw_Scan.Valid (Projected, R)
         and then LP >= L.First + 1 and then LP <= Raw_Bytes.Length (Raw) + 1
         and then RP >= R.First + 1 and then RP <= Raw_Bytes.Length (Projected) + 1,
       Subprogram_Variant => (Decreases => Raw_Bytes.Length (Raw) + 1 - LP);

   function Field_Query_Observations
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; LP : Raw_Scan.Offset;
      Projected : Raw_Bytes.Sequence; R : Raw_Scan.Span; RP : Raw_Scan.Offset;
      Name : String; Kind : Field_Projection_Kind) return Boolean is
     (declare LM : constant Raw_Scan.Member := Raw_Scan.Member_Spec (Raw, L, LP);
              RM : constant Raw_Scan.Member := Raw_Scan.Member_Spec (Projected, R, RP);
      begin LM.State = RM.State and then
        (case LM.State is
           when Raw_Scan.Broken | Raw_Scan.Finished => True,
           when Raw_Scan.Present =>
             Raw_String_Equal (Raw, LM.Key, Name) = Raw_String_Equal (Projected, RM.Key, Name)
             and then (if Raw_String_Equal (Raw, LM.Key, Name) then
               Raw_Field_Agreement (Raw, LM.Value, Projected, RM.Value, Kind))
             and then Field_Query_Observations
               (Raw, L, LM.Next, Projected, R, RM.Next, Name, Kind)));

   procedure Field_Query_Congruence
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; LP : Raw_Scan.Offset;
      Projected : Raw_Bytes.Sequence; R : Raw_Scan.Span; RP : Raw_Scan.Offset;
      Name : String; Kind : Field_Projection_Kind)
     with Ghost => Static, Global => null,
       Pre => Raw_Scan.Valid (Raw, L) and then Raw_Scan.Valid (Projected, R)
         and then LP >= L.First + 1 and then LP <= Raw_Bytes.Length (Raw) + 1
         and then RP >= R.First + 1 and then RP <= Raw_Bytes.Length (Projected) + 1
         and then Field_Query_Observations (Raw, L, LP, Projected, R, RP, Name, Kind),
       Post => Raw_Field_Agreement
         (Raw, Raw_Field_From (Raw, L, Name, LP),
          Projected, Raw_Field_From (Projected, R, Name, RP), Kind),
       Subprogram_Variant => (Decreases => Raw_Bytes.Length (Raw) + 1 - LP)
   is
      LM : constant Raw_Scan.Member := Raw_Scan.Member_Spec (Raw, L, LP);
      RM : constant Raw_Scan.Member := Raw_Scan.Member_Spec (Projected, R, RP);
   begin
      if LM.State = Raw_Scan.Present then
         Field_Query_Congruence (Raw, L, LM.Next, Projected, R, RM.Next, Name, Kind);
         Raw_Merge_Agreement
           (Raw, (if Raw_String_Equal (Raw, LM.Key, Name) then LM.Value else Raw_Scan.Missing),
            Raw_Field_From (Raw, L, Name, LM.Next),
            Projected, (if Raw_String_Equal (Projected, RM.Key, Name) then RM.Value else Raw_Scan.Missing),
            Raw_Field_From (Projected, R, Name, RM.Next), Kind);
      end if;
   end Field_Query_Congruence;

   procedure Raw_Word_Congruence
     (Raw : Raw_Bytes.Sequence; Item : Raw_Scan.Span; Expected : String)
     with Ghost => Static, Global => null,
       Post => Raw_String_Equal (Raw, Item, Expected) =
         Projection_Observations.Word (Raw, Item, Expected)
   is
   begin
      null;
   end Raw_Word_Congruence;

   procedure Raw_Expected_Congruence
     (Raw : Raw_Bytes.Sequence; Item : Raw_Scan.Span; Left, Right : String)
     with Ghost => Static, Global => null,
       Pre => Left = Right,
       Post => Raw_String_Equal (Raw, Item, Left) = Raw_String_Equal (Raw, Item, Right)
   is
   begin
      null;
   end Raw_Expected_Congruence;

   procedure Raw_Content_String_Congruence
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span;
      Projected : Raw_Bytes.Sequence; R : Raw_Scan.Span; Expected : String)
     with Ghost => Static, Global => null,
       Pre => Projection_Observations.Same_Content (Raw, L, Projected, R),
       Post => Raw_String_Equal (Raw, L, Expected) = Raw_String_Equal (Projected, R, Expected)
   is
   begin
      pragma Assert (Raw_Bytes.Get (Raw, L.First) = Raw_Bytes.Get (Projected, R.First));
      pragma Assert (Raw_Bytes.Get (Raw, L.Last) = Raw_Bytes.Get (Projected, R.Last));
      if L.Last - L.First = SPARK.Big_Integers.To_Big_Integer (Expected'Length) + 1 then
         pragma Assert (for all I in Expected'Range =>
           Raw_Bytes.Get (Raw, L.First + 1 + SPARK.Big_Integers.To_Big_Integer (I - Expected'First)) =
             Raw_Bytes.Get (Projected, R.First + 1 + SPARK.Big_Integers.To_Big_Integer (I - Expected'First)));
      end if;
   end Raw_Content_String_Congruence;

   procedure Raw_Name_Unique
     (Raw : Raw_Bytes.Sequence; Item : Raw_Scan.Span; First, Second : String)
     with Ghost => Static, Global => null,
       Pre => Raw_String_Equal (Raw, Item, First) and then Raw_String_Equal (Raw, Item, Second),
       Post => First = Second
   is
   begin
      pragma Assert (First'Length = Second'Length);
      for I in 1 .. First'Length loop
         pragma Assert (First (First'First + (I - 1)) = Raw_Bytes.Get (Raw, Item.First + SPARK.Big_Integers.To_Big_Integer (I)));
         pragma Assert (Second (Second'First + (I - 1)) = Raw_Bytes.Get (Raw, Item.First + SPARK.Big_Integers.To_Big_Integer (I)));
         pragma Loop_Invariant (for all J in 1 .. I =>
           First (First'First + (J - 1)) = Second (Second'First + (J - 1)));
      end loop;
   end Raw_Name_Unique;

   procedure Record_Field_Queries
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; LP : Raw_Scan.Offset;
      Projected : Raw_Bytes.Sequence; R : Raw_Scan.Span; RP : Raw_Scan.Offset; Name : String)
     with Ghost => Static, Global => null,
       Pre => Raw_Scan.Valid (Raw, L) and then Raw_Scan.Valid (Projected, R)
         and then LP >= L.First + 1 and then LP <= Raw_Bytes.Length (Raw) + 1
         and then RP >= R.First + 1 and then RP <= Raw_Bytes.Length (Projected) + 1
         and then Name /= Projection_Observations.Tree_Name
         and then Projection_Observations.Record_Members (Raw, L, LP, Projected, R, RP),
       Post => Field_Query_Observations (Raw, L, LP, Projected, R, RP, Name, Preserved_Value),
       Subprogram_Variant => (Decreases => Raw_Bytes.Length (Raw) + 1 - LP)
   is
      LM : constant Raw_Scan.Member := Raw_Scan.Member_Spec (Raw, L, LP);
      RM : constant Raw_Scan.Member := Raw_Scan.Member_Spec (Projected, R, RP);
   begin
      if LM.State = Raw_Scan.Present then
         Record_Field_Queries (Raw, L, LM.Next, Projected, R, RM.Next, Name);
         Raw_Content_String_Congruence (Raw, LM.Key, Projected, RM.Key, Name);
         if Raw_String_Equal (Raw, LM.Key, Name) then
            Raw_Word_Congruence (Raw, LM.Key, Projection_Observations.Tree_Name);
            if Projection_Observations.Word (Raw, LM.Key, Projection_Observations.Tree_Name) then
               Raw_Name_Unique (Raw, LM.Key, Name, Projection_Observations.Tree_Name);
            end if;
         end if;
      end if;
   end Record_Field_Queries;

   procedure Root_Field_Queries
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; LP : Raw_Scan.Offset;
      Projected : Raw_Bytes.Sequence; R : Raw_Scan.Span; RP : Raw_Scan.Offset;
      Name : String; Kind : Field_Projection_Kind)
     with Ghost => Static, Global => null,
       Pre => Raw_Scan.Valid (Raw, L) and then Raw_Scan.Valid (Projected, R)
         and then LP >= L.First + 1 and then LP <= Raw_Bytes.Length (Raw) + 1
         and then RP >= R.First + 1 and then RP <= Raw_Bytes.Length (Projected) + 1
         and then Kind = (if Name = Projection_Observations.Flow_Name
           or else Name = Projection_Observations.Proof_Name then Check_List_Value else Preserved_Value)
         and then Projection_Observations.Root_Members (Raw, L, LP, Projected, R, RP),
       Post => Field_Query_Observations (Raw, L, LP, Projected, R, RP, Name, Kind),
       Subprogram_Variant => (Decreases => Raw_Bytes.Length (Raw) + 1 - LP)
   is
      LM : constant Raw_Scan.Member := Raw_Scan.Member_Spec (Raw, L, LP);
      RM : constant Raw_Scan.Member := Raw_Scan.Member_Spec (Projected, R, RP);
   begin
      if LM.State = Raw_Scan.Present then
         Root_Field_Queries (Raw, L, LM.Next, Projected, R, RM.Next, Name, Kind);
         Raw_Content_String_Congruence (Raw, LM.Key, Projected, RM.Key, Name);
         if Raw_String_Equal (Raw, LM.Key, Name) then
            Raw_Word_Congruence (Raw, LM.Key, Projection_Observations.Flow_Name);
            Raw_Word_Congruence (Raw, LM.Key, Projection_Observations.Proof_Name);
            if Kind = Preserved_Value then
               if Projection_Observations.Word (Raw, LM.Key, Projection_Observations.Flow_Name) then
                  Raw_Name_Unique (Raw, LM.Key, Name, Projection_Observations.Flow_Name);
               end if;
               if Projection_Observations.Word (Raw, LM.Key, Projection_Observations.Proof_Name) then
                  Raw_Name_Unique (Raw, LM.Key, Name, Projection_Observations.Proof_Name);
               end if;
            elsif Name = Projection_Observations.Flow_Name then
               Raw_Expected_Congruence (Raw, LM.Key, Name, Projection_Observations.Flow_Name);
            else
               Raw_Expected_Congruence (Raw, LM.Key, Name, Projection_Observations.Proof_Name);
            end if;
         end if;
      end if;
   end Root_Field_Queries;

   package Windows renames Silver_Report_Observation_Windows;

   procedure Content_Window
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span;
      Projected : Raw_Bytes.Sequence; R : Raw_Scan.Span)
     with Ghost => Static, Global => null,
       Pre => Projection_Observations.Same_Content (Raw, L, Projected, R),
       Post => Windows.Same_Window (Raw, Projected, L.First, L.Last, R.First - L.First)
   is
   begin
      pragma Assert (for all I in Projected =>
        (if I >= R.First and then I <= R.Last then
          I - R.First + L.First >= L.First and then I - R.First + L.First <= L.Last
          and then Raw_Bytes.Get (Raw, I - R.First + L.First) = Raw_Bytes.Get (Projected, I)));
   end Content_Window;

   procedure Member_Inside
     (Raw : Raw_Bytes.Sequence; Object : Raw_Scan.Span; Position : Raw_Scan.Offset)
     with Ghost => Static, Global => null,
       Pre => Raw_Scan.Valid (Raw, Object)
         and then Position >= Object.First + 1 and then Position <= Raw_Bytes.Length (Raw) + 1,
       Post => (if Raw_Scan.Member_Spec (Raw, Object, Position).State = Raw_Scan.Present then
         Raw_Scan.Member_Spec (Raw, Object, Position).Key.First >= Position
         and then Raw_Scan.Member_Spec (Raw, Object, Position).Key.Last < Object.Last
         and then Raw_Scan.Member_Spec (Raw, Object, Position).Value.First >= Position
         and then Raw_Scan.Member_Spec (Raw, Object, Position).Value.Last < Object.Last)
   is
   begin
      null;
   end Member_Inside;

   procedure Window_Part
     (Raw : Raw_Bytes.Sequence; L, Part : Raw_Scan.Span;
      Projected : Raw_Bytes.Sequence; R, Other : Raw_Scan.Span)
     with Ghost => Static, Global => null,
       Pre => Projection_Observations.Same_Content (Raw, L, Projected, R)
         and then Raw_Scan.Valid (Raw, Part) and then Part.First >= L.First and then Part.Last <= L.Last
         and then Windows.Shifted_Span (Part, Other, R.First - L.First),
       Post => Projection_Observations.Same_Content (Raw, Part, Projected, Other)
   is
   begin
      null;
   end Window_Part;

   procedure Window_Field_Queries
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; LP : Raw_Scan.Offset;
      Projected : Raw_Bytes.Sequence; R : Raw_Scan.Span; Name : String)
     with Ghost => Static, Global => null,
       Pre => Projection_Observations.Same_Content (Raw, L, Projected, R)
         and then LP >= L.First + 1 and then LP <= L.Last + 1,
       Post => Field_Query_Observations
         (Raw, L, LP, Projected, R, R.First + LP - L.First, Name, Preserved_Value),
       Subprogram_Variant => (Decreases => Raw_Bytes.Length (Raw) + 1 - LP)
   is
      LM : constant Raw_Scan.Member := Raw_Scan.Member_Spec (Raw, L, LP);
      RM : constant Raw_Scan.Member := Raw_Scan.Member_Spec (Projected, R, R.First + LP - L.First);
   begin
      Content_Window (Raw, L, Projected, R);
      Windows.Member_Window (Raw, Projected, L.First, L.Last, LP, R.First - L.First);
      if LM.State = Raw_Scan.Present then
         Member_Inside (Raw, L, LP);
         Window_Part (Raw, L, LM.Key, Projected, R, RM.Key);
         Window_Part (Raw, L, LM.Value, Projected, R, RM.Value);
         Raw_Content_String_Congruence (Raw, LM.Key, Projected, RM.Key, Name);
         Window_Field_Queries (Raw, L, LM.Next, Projected, R, Name);
      end if;
   end Window_Field_Queries;

   procedure Identity_Field (Text : String; Item : Span)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then (Item = Missing or else Item = Malformed or else Valid (Text, Item)),
       Post => Mixed_Field (Raw_Scan.From_String (Text), Observation_Span (Item), Text, Item)
   is
   begin
      null;
   end Identity_Field;

   procedure Bounded_Merge (Left, Right : Span)
     with Ghost => Static, Global => null,
       Post => Raw_Merge_Field (Observation_Span (Left), Observation_Span (Right)) =
         Observation_Span (Merge_Field (Left, Right))
   is
   begin
      null;
   end Bounded_Merge;

   procedure Bounded_Field_From (Text : String; Object : Span; Name : String; Position : Offset)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Valid (Text, Object) and then Position in Object.First + 1 .. Text'Length + 1,
       Post => Raw_Field_From
         (Raw_Scan.From_String (Text), Observation_Span (Object), Name, To_Big_Integer (Position)) =
           Observation_Span (Field_From (Text, Object, Name, Position)),
       Subprogram_Variant => (Decreases => (Text'Length + 1) - Position)
   is
      M : constant Member := Member_Spec (Text, Object, Position);
   begin
      Member_Observation (Text, Object, Position);
      if M.State = Present then
         Identity_Field (Text, M.Key);
         Mixed_String_Congruence
           (Raw_Scan.From_String (Text), Observation_Span (M.Key), Text, M.Key, Name);
         Bounded_Field_From (Text, Object, Name, M.Next);
         Bounded_Merge ((if String_Equal (Text, M.Key, Name) then M.Value else Missing),
                        Field_From (Text, Object, Name, M.Next));
      end if;
   end Bounded_Field_From;

   procedure Bounded_Field (Text : String; Object : Span; Name : String)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => Raw_Field (Raw_Scan.From_String (Text), Observation_Span (Object), Name) =
         Observation_Span (Field_Spec (Text, Object, Name))
   is
   begin
      if Valid (Text, Object) and then Text (Object.First) = '{' and then Text (Object.Last) = '}' then
         Bounded_Field_From (Text, Object, Name, Object.First + 1);
      end if;
   end Bounded_Field;

   procedure Content_Bounded
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Projection_Observations.Same_Content
           (Raw, L, Raw_Scan.From_String (Text), Observation_Span (R)),
       Post => Mixed_Content (Raw, L, Text, R)
   is
   begin
      pragma Assert (for all I in R.First .. R.Last =>
        Raw_Bytes.Get (Raw, L.First + To_Big_Integer (I - R.First)) = Text (I));
   end Content_Bounded;

   procedure Mixed_To_Content
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Content (Raw, L, Text, R),
       Post => Projection_Observations.Same_Content
         (Raw, L, Raw_Scan.From_String (Text), Observation_Span (R))
   is
   begin
      Mixed_Byte_Correspondence (Raw, L, Text, R);
   end Mixed_To_Content;

   procedure Field_Bounded
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Raw_Field_Agreement
           (Raw, L, Raw_Scan.From_String (Text), Observation_Span (R)),
       Post => Mixed_Field (Raw, L, Text, R)
   is
   begin
      if L /= Raw_Scan.Missing and then L /= Raw_Scan.Malformed then
         Content_Bounded (Raw, L, Text, R);
      end if;
   end Field_Bounded;

   procedure Mixed_Preserved_Field
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span; Name : String)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, L, Text, R),
       Post => Mixed_Field
         (Raw, Raw_Field (Raw, L, Name), Text, Field_Spec (Text, R, Name))
   is
   begin
      if Mixed_Content (Raw, L, Text, R) then
         Mixed_To_Content (Raw, L, Text, R);
         if Raw_Bytes.Get (Raw, L.First) = '{' and then Raw_Bytes.Get (Raw, L.Last) = '}' then
            Window_Field_Queries (Raw, L, L.First + 1, Raw_Scan.From_String (Text), Observation_Span (R), Name);
            Field_Query_Congruence
              (Raw, L, L.First + 1, Raw_Scan.From_String (Text), Observation_Span (R),
               To_Big_Integer (R.First) + 1, Name, Preserved_Value);
            Bounded_Field (Text, R, Name);
            Field_Bounded (Raw, Raw_Field (Raw, L, Name), Text, Field_Spec (Text, R, Name));
         end if;
      end if;
   end Mixed_Preserved_Field;

   procedure Mixed_Coordinate_Field
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span; Name : String)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, L, Text, R),
       Post => Mixed_Field (Raw, Raw_Field (Raw, L, Name), Text, Field_Spec (Text, R, Name))
         and then Raw_Coordinate_Value (Raw, Raw_Field (Raw, L, Name)) =
           Coordinate_Value (Text, Field_Spec (Text, R, Name))
         and then Raw_Positive_Number (Raw, Raw_Field (Raw, L, Name)) =
           Positive_Number (Text, Field_Spec (Text, R, Name))
         and then Raw_Nonempty_String (Raw, Raw_Field (Raw, L, Name)) =
           Nonempty_String (Text, Field_Spec (Text, R, Name))
   is
   begin
      Mixed_Preserved_Field (Raw, L, Text, R, Name);
      Mixed_Coordinate (Raw, Raw_Field (Raw, L, Name), Text, Field_Spec (Text, R, Name));
      Mixed_Basic_Tests (Raw, Raw_Field (Raw, L, Name), Text, Field_Spec (Text, R, Name));
   end Mixed_Coordinate_Field;

   procedure Mixed_Record_Field
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span; Name : String)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Name /= Projection_Observations.Tree_Name
         and then Projection_Observations.Check_Record
           (Raw, L, Raw_Scan.From_String (Text), Observation_Span (R)),
       Post => Mixed_Field (Raw, Raw_Field (Raw, L, Name), Text, Field_Spec (Text, R, Name))
   is
   begin
      Record_Field_Queries
        (Raw, L, L.First + 1, Raw_Scan.From_String (Text), Observation_Span (R), To_Big_Integer (R.First) + 1, Name);
      Field_Query_Congruence
        (Raw, L, L.First + 1, Raw_Scan.From_String (Text), Observation_Span (R),
         To_Big_Integer (R.First) + 1, Name, Preserved_Value);
      Bounded_Field (Text, R, Name);
      Field_Bounded (Raw, Raw_Field (Raw, L, Name), Text, Field_Spec (Text, R, Name));
   end Mixed_Record_Field;

   procedure Raw_Dynamic_Key
     (Raw : Raw_Bytes.Sequence; Key, Name : Raw_Scan.Span; Expected : String)
     with Ghost => Static, Global => null,
       Pre => Raw_Name_Range (Raw, Name)
         and then Name.Last + 1 - Name.First = To_Big_Integer (Expected'Length)
         and then Raw_Scan.Window_Matches (Raw, Name.First, Expected),
       Post => Raw_Key_Equal (Raw, Key, Name, False) = Raw_String_Equal (Raw, Key, Expected)
   is
   begin
      if Raw_Scan.Valid (Raw, Key) and then Key.Last - Key.First = To_Big_Integer (Expected'Length) + 1 then
         pragma Assert (for all I in Expected'Range =>
           Raw_Bytes.Get (Raw, Name.First + To_Big_Integer (I - Expected'First)) = Expected (I));
         pragma Assert (for all I in Raw =>
           (if I >= Name.First and then I <= Name.Last then
             I - Name.First < To_Big_Integer (Expected'Length)
             and then Raw_Bytes.Get (Raw, I) = Expected (Expected'First + To_Integer (I - Name.First))));
      end if;
   end Raw_Dynamic_Key;

   procedure Raw_Padded_Dynamic_Key
     (Raw : Raw_Bytes.Sequence; Key, Name : Raw_Scan.Span; Text : String; R : Span)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Content (Raw, Name, Text, R),
       Post => Raw_Key_Equal (Raw, Key, Name, True) = Raw_String_Equal (Raw, Key, Padded_Key (Text, R))
   is
      Expected : constant String := Padded_Key (Text, R);
   begin
      Mixed_Byte_Correspondence (Raw, Name, Text, R);
      if Raw_Scan.Valid (Raw, Key) and then Key.Last - Key.First = To_Big_Integer (Expected'Length) + 1 then
         pragma Assert (for all I in R.First .. R.Last =>
           Expected (2 + (I - R.First)) = Raw_Bytes.Get (Raw, Name.First + To_Big_Integer (I - R.First)));
         pragma Assert (for all I in Raw =>
           (if I >= Name.First and then I <= Name.Last then
             Raw_Bytes.Get (Raw, I) = Expected (2 + To_Integer (I - Name.First))));
      end if;
   end Raw_Padded_Dynamic_Key;

   procedure Raw_Dynamic_Field_From
     (Raw : Raw_Bytes.Sequence; Object, Name : Raw_Scan.Span; Expected : String;
      Position : Raw_Scan.Offset)
     with Ghost => Static, Global => null,
       Pre => Raw_Scan.Valid (Raw, Object) and then Raw_Name_Range (Raw, Name)
         and then Name.Last + 1 - Name.First = To_Big_Integer (Expected'Length)
         and then Raw_Scan.Window_Matches (Raw, Name.First, Expected)
         and then Position >= Object.First + 1 and then Position <= Raw_Bytes.Length (Raw) + 1,
       Post => Raw_Field_Key_From (Raw, Object, Name, False, Position) =
         Raw_Field_From (Raw, Object, Expected, Position),
       Subprogram_Variant => (Decreases => Raw_Bytes.Length (Raw) + 1 - Position)
   is
      M : constant Raw_Scan.Member := Raw_Scan.Member_Spec (Raw, Object, Position);
   begin
      if M.State = Raw_Scan.Present then
         Raw_Dynamic_Key (Raw, M.Key, Name, Expected);
         Raw_Dynamic_Field_From (Raw, Object, Name, Expected, M.Next);
      end if;
   end Raw_Dynamic_Field_From;

   procedure Raw_Dynamic_Field
     (Raw : Raw_Bytes.Sequence; Object, Name : Raw_Scan.Span; Expected : String)
     with Ghost => Static, Global => null,
       Pre => Raw_Name_Range (Raw, Name)
         and then Name.Last + 1 - Name.First = To_Big_Integer (Expected'Length)
         and then Raw_Scan.Window_Matches (Raw, Name.First, Expected),
       Post => Raw_Field_Key (Raw, Object, Name) = Raw_Field (Raw, Object, Expected)
   is
   begin
      if Raw_Scan.Valid (Raw, Object) and then Raw_Bytes.Get (Raw, Object.First) = '{'
        and then Raw_Bytes.Get (Raw, Object.Last) = '}'
      then
         Raw_Dynamic_Field_From (Raw, Object, Name, Expected, Object.First + 1);
      end if;
   end Raw_Dynamic_Field;

   procedure Raw_Padded_Field_From
     (Raw : Raw_Bytes.Sequence; Object, Name : Raw_Scan.Span; Text : String; R : Span;
      Position : Raw_Scan.Offset)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Content (Raw, Name, Text, R)
         and then Raw_Scan.Valid (Raw, Object)
         and then Position >= Object.First + 1 and then Position <= Raw_Bytes.Length (Raw) + 1,
       Post => Raw_Field_Key_From (Raw, Object, Name, True, Position) =
         Raw_Field_From (Raw, Object, Padded_Key (Text, R), Position),
       Subprogram_Variant => (Decreases => Raw_Bytes.Length (Raw) + 1 - Position)
   is
      M : constant Raw_Scan.Member := Raw_Scan.Member_Spec (Raw, Object, Position);
   begin
      if M.State = Raw_Scan.Present then
         Raw_Padded_Dynamic_Key (Raw, M.Key, Name, Text, R);
         Raw_Padded_Field_From (Raw, Object, Name, Text, R, M.Next);
      end if;
   end Raw_Padded_Field_From;

   procedure Raw_Padded_Field
     (Raw : Raw_Bytes.Sequence; Object, Name : Raw_Scan.Span; Text : String; R : Span)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Content (Raw, Name, Text, R),
       Post => Raw_Field_Key (Raw, Object, Name, True) = Raw_Field (Raw, Object, Padded_Key (Text, R))
   is
   begin
      if Raw_Scan.Valid (Raw, Object) and then Raw_Bytes.Get (Raw, Object.First) = '{'
        and then Raw_Bytes.Get (Raw, Object.Last) = '}'
      then
         Raw_Padded_Field_From (Raw, Object, Name, Text, R, Object.First + 1);
      end if;
   end Raw_Padded_Field;

   procedure Mixed_Referenced_Entity
     (Raw : Raw_Bytes.Sequence; Entities, Arg : Raw_Scan.Span; Text : String; RE, RA : Span)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, Entities, Text, RE) and then Mixed_Field (Raw, Arg, Text, RA),
       Post => Mixed_Field
         (Raw, Raw_Referenced_Entity (Raw, Entities, Arg), Text, Referenced_Entity_Spec (Text, RE, RA))
   is
   begin
      if Mixed_Content (Raw, Arg, Text, RA) then
         Mixed_Byte_Correspondence (Raw, Arg, Text, RA);
         if (for all I in RA.First .. RA.Last => Text (I) in '0' .. '9') then
            Raw_Padded_Field (Raw, Entities, Arg, Text, RA);
            Mixed_Preserved_Field (Raw, Entities, Text, RE, Padded_Key (Text, RA));
            Raw_Dynamic_Field (Raw, Entities, Arg, Text (RA.First .. RA.Last));
            Mixed_Preserved_Field (Raw, Entities, Text, RE, Text (RA.First .. RA.Last));
         end if;
      end if;
   end Mixed_Referenced_Entity;

   procedure Space_Before
     (Raw : Raw_Bytes.Sequence; Position, Stop : Raw_Scan.Offset)
     with Ghost => Static, Global => null,
       Pre => Position >= 1 and then Position <= Stop and then Stop <= Raw_Bytes.Length (Raw)
         and then not Raw_Scan.Space (Raw_Bytes.Get (Raw, Stop)),
       Post => Raw_Scan.Space_End (Raw, Position) <= Stop,
       Subprogram_Variant => (Decreases => Stop + 1 - Position)
   is
   begin
      if Raw_Scan.Space (Raw_Bytes.Get (Raw, Position)) then
         Space_Before (Raw, Position + 1, Stop);
      end if;
   end Space_Before;

   procedure Mixed_Location
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span; Name : Entity_Kind; Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, L, Text, R),
       Post => Raw_Location (Raw, L, Name, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) = Location_Policy (Text, R, Name, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
   is
      LL : constant Raw_Scan.Span := Raw_Field (Raw, L, JSON_sloc);
      RR : constant Span := Field_Spec (Text, R, JSON_sloc);
      LP, LE : Raw_Scan.Offset := 0;
      RP, RE : Offset := 0;
      Projected : constant Raw_Bytes.Sequence := Raw_Scan.From_String (Text);
   begin
      if Name = Unknown then
         pragma Assert (not Raw_Location (Raw, L, Name, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context));
         pragma Assert (not Location_Policy (Text, R, Name, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context));
         return;
      end if;
      Mixed_Preserved_Field (Raw, L, Text, R, JSON_sloc);
      pragma Assert (Raw_Scan.Valid (Raw, LL) = Valid (Text, RR));
      if not Raw_Scan.Valid (Raw, LL) then
         pragma Assert (not Raw_Location (Raw, L, Name, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context));
         pragma Assert (not Location_Policy (Text, R, Name, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context));
         return;
      end if;
      pragma Assert (Mixed_Content (Raw, LL, Text, RR));
      pragma Assert (Raw_Bytes.Get (Raw, LL.First) = Text (RR.First));
      pragma Assert (Raw_Bytes.Get (Raw, LL.Last) = Text (RR.Last));
      Mixed_To_Content (Raw, LL, Text, RR);
      if Raw_Bytes.Get (Raw, LL.First) /= '[' or else Raw_Bytes.Get (Raw, LL.Last) /= ']' then
         pragma Assert (not Raw_Location (Raw, L, Name, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context));
         pragma Assert (not Location_Policy (Text, R, Name, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context));
         return;
      end if;
      Content_Window (Raw, LL, Projected, Observation_Span (RR));
      Space_Before (Raw, LL.First + 1, LL.Last);
      Windows.Space_End_Window (Raw, Projected, LL.First, LL.Last, LL.First + 1,
                                To_Big_Integer (RR.First) - LL.First);
      Space_End_Observation (Text, RR.First + 1);
      LP := Raw_Scan.Space_End (Raw, LL.First + 1);
      RP := Space_End (Text, RR.First + 1);
      Windows.Value_Spec_Equivalent (Raw, Projected, LL.First, LL.Last, LP,
                                     To_Big_Integer (RR.First) - LL.First);
      Value_Spec_Observation (Text, RP);
      LE := Raw_Scan.Value_Spec (Raw, LP);
      RE := Value_Spec (Text, RP);
      pragma Assert ((LE /= 0 and then LE < LL.Last) = (RE /= 0 and then RE < RR.Last));
      if LE = 0 or else LE >= LL.Last then
         pragma Assert (not Raw_Location (Raw, L, Name, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context));
         pragma Assert (not Location_Policy (Text, R, Name, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context));
         return;
      end if;
      Windows.Space_End_Equivalent (Raw, Projected, LL.First, LL.Last, LE + 1,
                                    To_Big_Integer (RR.First) - LL.First);
      Space_End_Observation (Text, RE + 1);
      pragma Assert ((Raw_Scan.Space_End (Raw, LE + 1) = LL.Last) =
                       (Space_End (Text, RE + 1) = RR.Last));
      if Raw_Scan.Space_End (Raw, LE + 1) /= LL.Last then
         pragma Assert (not Raw_Location (Raw, L, Name, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context));
         pragma Assert (not Location_Policy (Text, R, Name, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context));
         return;
      end if;
      Window_Part (Raw, LL, (LP, LE), Projected, Observation_Span (RR), Observation_Span ((RP, RE)));
      Content_Bounded (Raw, (LP, LE), Text, (RP, RE));
      Mixed_Preserved_Field (Raw, (LP, LE), Text, (RP, RE), JSON_file);
      Mixed_Coordinate_Field (Raw, (LP, LE), Text, (RP, RE), JSON_line);
      Mixed_Coordinate_Field (Raw, (LP, LE), Text, (RP, RE), JSON_column);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, (LP, LE), JSON_file), Text,
         Field_Spec (Text, (RP, RE), JSON_file), Entity_File (Name, Source => Source, Context => Context));
   end Mixed_Location;

   procedure Mixed_Main_Spelling
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, L, Text, R),
       Post => Raw_Main_Spelling (Raw, L) = Main_Spelling (Text, R)
   is
   begin
      if Mixed_Content (Raw, L, Text, R) then
         Mixed_Byte_Correspondence (Raw, L, Text, R);
      end if;
   end Mixed_Main_Spelling;

   procedure Mixed_Case_String_Equal
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span;
      Expected : String; Exact_Prefix : Natural := 0)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, L, Text, R),
       Post => Raw_Case_String_Equal (Raw, L, Expected, Exact_Prefix) =
         Case_String_Equal (Text, R, Expected, Exact_Prefix)
   is
   begin
      if Mixed_Content (Raw, L, Text, R) then
         Mixed_Byte_Correspondence (Raw, L, Text, R);
      end if;
   end Mixed_Case_String_Equal;

   procedure Mixed_Owner_Spelling
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span;
      Source : String; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, L, Text, R),
       Post => Raw_Owner_Spelling (Raw, L, Source, Context) =
         Owner_Spelling (Text, R, Source, Context)
   is
   begin
      Mixed_Main_Spelling (Raw, L, Text, R);
      Mixed_Case_String_Equal
        (Raw, L, Text, R, Application_Metadata.Owner_Name (Source, Context));
   end Mixed_Owner_Spelling;

   function Ghost_Joined_Name (Left, Right : String) return String is
     (Left & Name_Separator & Right)
     with Ghost => Static, Global => null,
       Pre => Right'Length < Natural'Last
         and then (Left'Length = 0 or else Left'Last <= Natural'Last - Right'Length - 1),
       Post => Same_Coordinate_Digits (Ghost_Joined_Name'Result, Left & Name_Separator & Right);

   function Ghost_Routine_Name
     (Source : String; Context : Application_Context; First, After : Natural;
      Imported : Boolean := False) return String is
     (Ghost_Joined_Name (Application_Metadata.Routine_Prefix (Source, Context, First, Imported),
                         Source (First .. After - 1)))
     with Ghost => Static, Global => null,
       Pre => Source'First = 1 and then Source'Length <= 4_096
         and then First >= 1 and then First < After and then After <= Source'Length + 1,
       Post => Same_Coordinate_Digits
         (Ghost_Routine_Name'Result,
          Application_Metadata.Routine_Prefix (Source, Context, First, Imported) & Name_Separator &
          Source (First .. After - 1));

   procedure Mixed_Imported_Name
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span;
      Source : String; Context : Application_Context; Count : Packages.Routine_Count_Type)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, L, Text, R) and then Count <= Context.Routine_Count,
       Post => Raw_Imported_Name (Raw, L, Source, Context, Count) =
         Imported_Name_Model (Text, R, Source, Context, Count),
       Subprogram_Variant => (Decreases => Count)
   is
   begin
      if Count = 0 then return; end if;
      if Context.Enabled and then Context.Scope = Application_Metadata.Main_Report
        and then Packages.Valid_Name (Source, Context.Package_Name)
        and then Packages.Valid_Name (Source, Context.Routines (Count).Name)
      then
         declare
            Expected : constant String :=
              Ghost_Routine_Name (Source, Context, Context.Routines (Count).Name.First,
                                  Context.Routines (Count).Name.After, Imported => True);
         begin
            pragma Assert (Same_Coordinate_Digits
              (Expected, Application_Metadata.Routine_Prefix
                (Source, Context, Context.Routines (Count).Name.First, Imported => True) & Name_Separator &
                Source (Context.Routines (Count).Name.First .. Context.Routines (Count).Name.After - 1)));
            Mixed_Case_String_Equal (Raw, L, Text, R, Expected);
            pragma Assert (Raw_Imported_Spelling (Raw, L, Source, Context, Count) =
              Raw_Case_String_Equal (Raw, L, Expected));
            pragma Assert (Imported_Spelling (Text, R, Source, Context, Count) =
              Case_String_Equal (Text, R, Expected));
         end;
      else
         pragma Assert (not Raw_Imported_Spelling (Raw, L, Source, Context, Count));
         pragma Assert (not Imported_Spelling (Text, R, Source, Context, Count));
      end if;
      pragma Assert (Raw_Imported_Spelling (Raw, L, Source, Context, Count) =
        Imported_Spelling (Text, R, Source, Context, Count));
      Mixed_Imported_Name (Raw, L, Text, R, Source, Context, Count - 1);
   end Mixed_Imported_Name;

   procedure Mixed_Function_Name
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span;
      Source : String; Functions : Function_Metadata; Count : Function_Bindings.Function_Count; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, L, Text, R) and then Count <= Functions.Count,
       Post => Raw_Function_Name (Raw, L, Source, Functions, Count, Context => Context) =
         Function_Name_Model (Text, R, Source, Functions, Count, Context => Context),
       Subprogram_Variant => (Decreases => Count)
   is
   begin
      if Count = 0 then return; end if;
      if Mixed_Content (Raw, L, Text, R) then
         Mixed_Byte_Correspondence (Raw, L, Text, R);
      end if;
      if Source_Name_Valid (Source, Functions.Items (Count)) then
         declare
            Expected : constant String :=
              Ghost_Routine_Name (Source, Context, Functions.Items (Count).First, Functions.Items (Count).After);
         begin
            pragma Assert (Same_Coordinate_Digits
              (Expected, Application_Metadata.Routine_Prefix (Source, Context, Functions.Items (Count).First) & Name_Separator &
                Source (Functions.Items (Count).First .. Functions.Items (Count).After - 1)));
            Mixed_Case_String_Equal (Raw, L, Text, R, Expected);
            pragma Assert (Raw_Function_Spelling (Raw, L, Source, Functions.Items (Count), Context => Context) =
              Raw_Case_String_Equal (Raw, L, Expected));
            pragma Assert (Function_Spelling (Text, R, Source, Functions.Items (Count), Context => Context) =
              Case_String_Equal (Text, R, Expected));
         end;
      else
         pragma Assert (not Raw_Function_Spelling
           (Raw, L, Source, Functions.Items (Count), Context => Context));
         pragma Assert (not Function_Spelling
           (Text, R, Source, Functions.Items (Count), Context => Context));
      end if;
      pragma Assert (Raw_Function_Spelling (Raw, L, Source, Functions.Items (Count), Context => Context) =
        Function_Spelling (Text, R, Source, Functions.Items (Count), Context => Context));
      Mixed_Function_Name (Raw, L, Text, R, Source, Functions, Count - 1, Context => Context);
   end Mixed_Function_Name;

   procedure Mixed_Procedure_Name
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span;
      Source : String; Procedures : Procedure_Metadata; Count : Procedure_Bindings.Procedure_Count; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, L, Text, R) and then Count <= Procedures.Count,
       Post => Raw_Procedure_Name (Raw, L, Source, Procedures, Count, Context => Context) =
         Procedure_Name_Model (Text, R, Source, Procedures, Count, Context => Context),
       Subprogram_Variant => (Decreases => Count)
   is
   begin
      if Count = 0 then return; end if;
      if Mixed_Content (Raw, L, Text, R) then
         Mixed_Byte_Correspondence (Raw, L, Text, R);
      end if;
      if Source_Name_Valid (Source, Procedures.Items (Count)) then
         Mixed_Case_String_Equal
           (Raw, L, Text, R, Application_Metadata.Routine_Prefix (Source, Context, Procedures.Items (Count).First) & Name_Separator &
            Source (Procedures.Items (Count).First .. Procedures.Items (Count).After - 1));
      end if;
      pragma Assert (Raw_Procedure_Spelling (Raw, L, Source, Procedures.Items (Count), Context => Context) =
        Procedure_Spelling (Text, R, Source, Procedures.Items (Count), Context => Context));
      Mixed_Procedure_Name (Raw, L, Text, R, Source, Procedures, Count - 1, Context => Context);
   end Mixed_Procedure_Name;

   procedure Mixed_Entity_Name
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, L, Text, R),
       Post => Raw_Entity_Name (Raw, L, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) = Entity_Name_Spec (Text, R, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
   is
      Name : constant Raw_Scan.Span := Raw_Field (Raw, L, JSON_name);
      Other : constant Span := Field_Spec (Text, R, JSON_name);
              Kind : constant Entity_Kind := (
          if Raw_Owner_Spelling (Raw, Name, Source, Context) then Main_Entity
          elsif Application_Metadata.Owns_Package (Context) and then Context.Protected_Object /= Packages.No_Name
            and then Raw_Case_String_Equal (Raw, Name, Application_Metadata.Protected_Name (Source, Context))
          then Protected_Entity
          elsif Application_Metadata.Owns_Package (Context) and then Context.Workers.Count >= 1
            and then Raw_Case_String_Equal (Raw, Name, Task_Reports.Worker_Name (Source, Context, 1))
          then Protected_Entity + 1
          elsif Application_Metadata.Owns_Package (Context) and then Context.Workers.Count = 2
            and then Raw_Case_String_Equal (Raw, Name, Task_Reports.Worker_Name (Source, Context, 2))
          then Protected_Entity + 2
          elsif Raw_String_Equal (Raw, Name, Atom_Time_Add) then Time_Add
          elsif Raw_String_Equal (Raw, Name, Atom_Time_Subtract) then Time_Subtract
          elsif Raw_String_Equal (Raw, Name, Atom_Time_Clock) then Time_Clock
          elsif Raw_String_Equal (Raw, Name, Atom_Time_Milliseconds) then Time_Milliseconds
          elsif Raw_String_Equal (Raw, Name, Atom_Time_Seconds) then Time_Seconds
          elsif Raw_String_Equal (Raw, Name, Atom_Silver_IO) then IO_Package
          elsif Raw_String_Equal (Raw, Name, Atom_Silver_IO_Put_Line) then Put_Line
          elsif Raw_String_Equal (Raw, Name, Atom_Silver_IO_Put) then Put
          elsif Raw_String_Equal (Raw, Name, Atom_Silver_Output_Libc) then Libc_Package
          elsif Raw_String_Equal (Raw, Name, Atom_Silver_Output_Libc_Put_Byte) then Put_Byte
          elsif Raw_String_Equal (Raw, Name, Atom_Silver_Output_Libc_Flush) then Flush
          elsif Raw_String_Equal (Raw, Name, Atom_Silver_Output_Libc_Set_Exit_Status) then Set_Exit_Status
          elsif Raw_String_Equal (Raw, Name, Atom_Silver_Arguments) then Arguments_Package
          elsif Raw_String_Equal (Raw, Name, Atom_Silver_Arguments_Input_Is_Valid) then Input_Is_Valid
          elsif Raw_String_Equal (Raw, Name, Atom_Silver_Arguments_First_Or_Default) then First_Or_Default
          elsif Raw_String_Equal (Raw, Name, Atom_Silver_Arguments_Reject) then Reject
          elsif Raw_String_Equal (Raw, Name, Atom_Silver_Arguments_Is_Message) then Is_Message
          elsif Raw_String_Equal (Raw, Name, Atom_Silver_Runtime) then Runtime_Package
          elsif Raw_String_Equal (Raw, Name, Atom_Silver_Runtime_Argument_Count) then Argument_Count
          elsif Raw_String_Equal (Raw, Name, Atom_Silver_Runtime_Argument) then Argument
          elsif Raw_String_Equal (Raw, Name, Atom_Silver_Runtime_Set_Exit_Status) then Runtime_Exit_Status
          elsif Raw_String_Equal (Raw, Name, Atom_Silver_IO_Input) then Input_Package
          elsif Raw_String_Equal (Raw, Name, Atom_Silver_IO_Input_Read_Line) then Read_Line
          elsif not Context.Enabled and then Raw_String_Equal (Raw, Name, Atom_Silver_Input_Libc) then Input_Libc_Package
          elsif not Context.Enabled and then Raw_String_Equal (Raw, Name, Atom_Silver_Input_Libc_Read_Byte) then Read_Byte
          elsif Raw_Imported_Name (Raw, Name, Source, Context, Context.Routine_Count) /= Unknown then
            Raw_Imported_Name (Raw, Name, Source, Context, Context.Routine_Count)
          else (if Raw_Function_Name (Raw, Name, Source, Functions, Functions.Count, Context => Context) /= Unknown then Raw_Function_Name (Raw, Name, Source, Functions, Functions.Count, Context => Context)
           else Raw_Procedure_Name (Raw, Name, Source, Procedures, Procedures.Count, Context => Context)));
   begin
      Mixed_Preserved_Field (Raw, L, Text, R, JSON_name);
      Mixed_Owner_Spelling (Raw, Name, Text, Other, Source, Context);
      Mixed_Case_String_Equal (Raw, Name, Text, Other, Application_Metadata.Protected_Name (Source, Context));
      Mixed_Case_String_Equal (Raw, Name, Text, Other, Task_Reports.Worker_Name (Source, Context, 1));
      Mixed_Case_String_Equal (Raw, Name, Text, Other, Task_Reports.Worker_Name (Source, Context, 2));
      Mixed_Imported_Name (Raw, Name, Text, Other, Source, Context, Context.Routine_Count);
      Mixed_Function_Name (Raw, Name, Text, Other, Source, Functions, Functions.Count, Context => Context);
      Mixed_Procedure_Name (Raw, Name, Text, Other, Source, Procedures, Procedures.Count, Context => Context);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Time_Add);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Time_Subtract);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Time_Clock);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Time_Milliseconds);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Time_Seconds);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Silver_IO);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Silver_IO_Put_Line);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Silver_IO_Put);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Silver_Output_Libc);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Silver_Output_Libc_Put_Byte);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Silver_Output_Libc_Flush);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Silver_Output_Libc_Set_Exit_Status);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Silver_Arguments);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Silver_Arguments_Input_Is_Valid);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Silver_Arguments_First_Or_Default);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Silver_Arguments_Reject);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Silver_Arguments_Is_Message);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Silver_Runtime);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Silver_Runtime_Argument_Count);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Silver_Runtime_Argument);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Silver_Runtime_Set_Exit_Status);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Silver_IO_Input);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Silver_IO_Input_Read_Line);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Silver_Input_Libc);
      Mixed_String_Congruence (Raw, Name, Text, Other, Atom_Silver_Input_Libc_Read_Byte);
      Mixed_Location (Raw, L, Text, R, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
   end Mixed_Entity_Name;

   procedure Raw_Field_Inside
     (Raw : Raw_Bytes.Sequence; Object : Raw_Scan.Span; Name : String; Position : Raw_Scan.Offset)
     with Ghost => Static, Global => null,
       Pre => Raw_Scan.Valid (Raw, Object)
         and then Position >= Object.First + 1 and then Position <= Raw_Bytes.Length (Raw) + 1,
       Post => (if Raw_Field_From (Raw, Object, Name, Position).First /= 0 then
         Raw_Field_From (Raw, Object, Name, Position).First >= Position
         and then Raw_Field_From (Raw, Object, Name, Position).Last < Object.Last),
       Subprogram_Variant => (Decreases => Raw_Bytes.Length (Raw) + 1 - Position)
   is
      M : constant Raw_Scan.Member := Raw_Scan.Member_Spec (Raw, Object, Position);
   begin
      if M.State = Raw_Scan.Present then
         Member_Inside (Raw, Object, Position);
         Raw_Field_Inside (Raw, Object, Name, M.Next);
      end if;
   end Raw_Field_Inside;

   procedure Shifted_Merge
     (Left_One, Left_Two, Right_One, Right_Two : Raw_Scan.Span; Shift : Big_Integer)
     with Ghost => Static, Global => null,
       Pre => Windows.Shifted_Span (Left_One, Right_One, Shift)
         and then Windows.Shifted_Span (Left_Two, Right_Two, Shift)
         and then (if Left_One.First /= 0 then Right_One.First >= 1)
         and then (if Left_Two.First /= 0 then Right_Two.First >= 1),
       Post => Windows.Shifted_Span
         (Raw_Merge_Field (Left_One, Left_Two), Raw_Merge_Field (Right_One, Right_Two), Shift)
   is
   begin
      null;
   end Shifted_Merge;

   procedure Window_Field_Shift
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; LP : Raw_Scan.Offset;
      Projected : Raw_Bytes.Sequence; R : Raw_Scan.Span; Name : String)
     with Ghost => Static, Global => null,
       Pre => Projection_Observations.Same_Content (Raw, L, Projected, R)
         and then LP >= L.First + 1 and then LP <= L.Last + 1,
       Post => Windows.Shifted_Span
         (Raw_Field_From (Raw, L, Name, LP),
          Raw_Field_From (Projected, R, Name, R.First + LP - L.First), R.First - L.First),
       Subprogram_Variant => (Decreases => Raw_Bytes.Length (Raw) + 1 - LP)
   is
      LM : constant Raw_Scan.Member := Raw_Scan.Member_Spec (Raw, L, LP);
      RM : constant Raw_Scan.Member := Raw_Scan.Member_Spec (Projected, R, R.First + LP - L.First);
   begin
      Content_Window (Raw, L, Projected, R);
      Windows.Member_Window (Raw, Projected, L.First, L.Last, LP, R.First - L.First);
      if LM.State = Raw_Scan.Present then
         Member_Inside (Raw, L, LP);
         Window_Part (Raw, L, LM.Key, Projected, R, RM.Key);
         Raw_Content_String_Congruence (Raw, LM.Key, Projected, RM.Key, Name);
         Window_Field_Shift (Raw, L, LM.Next, Projected, R, Name);
         Raw_Field_Inside (Raw, L, Name, LM.Next);
         Shifted_Merge
           ((if Raw_String_Equal (Raw, LM.Key, Name) then LM.Value else Raw_Scan.Missing),
            Raw_Field_From (Raw, L, Name, LM.Next),
            (if Raw_String_Equal (Projected, RM.Key, Name) then RM.Value else Raw_Scan.Missing),
            Raw_Field_From (Projected, R, Name, RM.Next), R.First - L.First);
      end if;
   end Window_Field_Shift;

   procedure Mixed_Field_Shift
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span; Name : String)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Content (Raw, L, Text, R),
       Post => Windows.Shifted_Span
         (Raw_Field (Raw, L, Name), Observation_Span (Field_Spec (Text, R, Name)),
          To_Big_Integer (R.First) - L.First)
   is
   begin
      Mixed_To_Content (Raw, L, Text, R);
      if Raw_Bytes.Get (Raw, L.First) = '{' and then Raw_Bytes.Get (Raw, L.Last) = '}' then
         Window_Field_Shift (Raw, L, L.First + 1, Raw_Scan.From_String (Text), Observation_Span (R), Name);
         Bounded_Field (Text, R, Name);
      end if;
   end Mixed_Field_Shift;

   --  This relation records byte observations and resolved entity identity.
   --  It contains no policy acceptance result.
   function Record_Observation_Agreement
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span;
      For_Image : Boolean := False;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function Record_Observation_Agreement
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span;
      For_Image : Boolean := False;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (Mixed_Field
        (Raw, Raw_Field (Raw, L, JSON_severity),
         Text, Field_Spec (Text, R, JSON_severity))
      and then Mixed_Field
        (Raw, Raw_Field (Raw, L, JSON_how_proved),
         Text, Field_Spec (Text, R, JSON_how_proved))
      and then Mixed_Field
        (Raw, Raw_Field (Raw, L, JSON_file),
         Text, Field_Spec (Text, R, JSON_file))
      and then Mixed_Field
        (Raw, Raw_Field (Raw, L, JSON_line),
         Text, Field_Spec (Text, R, JSON_line))
      and then Mixed_Field
        (Raw, Raw_Field (Raw, L, JSON_col),
         Text, Field_Spec (Text, R, JSON_col))
      and then Mixed_Field
        (Raw, Raw_Field (Raw, L, JSON_check_file),
         Text, Field_Spec (Text, R, JSON_check_file))
      and then Mixed_Field
        (Raw, Raw_Field (Raw, L, JSON_check_line),
         Text, Field_Spec (Text, R, JSON_check_line))
      and then Mixed_Field
        (Raw, Raw_Field (Raw, L, JSON_check_col),
         Text, Field_Spec (Text, R, JSON_check_col))
      and then Mixed_Field
        (Raw, Raw_Field (Raw, L, JSON_rule),
         Text, Field_Spec (Text, R, JSON_rule))
      and then Mixed_Field
        (Raw, Raw_Field (Raw, L, JSON_entity),
         Text, Field_Spec (Text, R, JSON_entity))
      and then Mixed_Field
        (Raw, Raw_Field (Raw, L, JSON_justification),
         Text, Field_Spec (Text, R, JSON_justification))
      and then Mixed_Field
        (Raw, Raw_Field (Raw, L, JSON_justified),
         Text, Field_Spec (Text, R, JSON_justified))
      and then Mixed_Field
        (Raw, Raw_Field (Raw, L, JSON_suppressed),
         Text, Field_Spec (Text, R, JSON_suppressed))
      and then Mixed_Field
        (Raw, Raw_Field (Raw, L, JSON_annot_kind),
         Text, Field_Spec (Text, R, JSON_annot_kind))
      and then Mixed_Field
        (Raw, Raw_Field (Raw, L, JSON_justif_msg),
         Text, Field_Spec (Text, R, JSON_justif_msg))
      and then Mixed_Field
        (Raw, Raw_Field (Raw, Raw_Field (Raw, L, JSON_message), JSON_text),
         Text, Field_Spec (Text, Field_Spec (Text, R, JSON_message), JSON_text))
      and then Mixed_Field
          (Raw, Raw_Field (Raw, Raw_Field (Raw, L, JSON_unproved_status), JSON_status),
           Text, Field_Spec (Text, Field_Spec (Text, R, JSON_unproved_status), JSON_status))
      and then (if For_Image then
        Mixed_Field (Raw, Raw_Field (Raw, L, JSON_check_tree), Text, Field_Spec (Text, R, JSON_check_tree)))
      and then Raw_Entity_Name
        (Raw, Raw_Referenced_Entity (Raw, LE, Raw_Field (Raw, L, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) =
          Entity_Name_Spec
            (Text, Referenced_Entity_Spec (Text, RE, Field_Spec (Text, R, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context));

   procedure Mixed_Empty_Object
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length and then Mixed_Field (Raw, L, Text, R),
       Post => Raw_Empty_Object (Raw, L) = Empty_Object_Spec (Text, R)
   is
   begin
      if Mixed_Content (Raw, L, Text, R) and then Raw_Bytes.Get (Raw, L.First) = '{'
        and then Raw_Bytes.Get (Raw, L.Last) = '}'
      then
         Mixed_To_Content (Raw, L, Text, R);
         Content_Window (Raw, L, Raw_Scan.From_String (Text), Observation_Span (R));
         Windows.Space_End_Equivalent
           (Raw, Raw_Scan.From_String (Text), L.First, L.Last, L.First + 1, To_Big_Integer (R.First) - L.First);
         Space_End_Observation (Text, R.First + 1);
      end if;
   end Mixed_Empty_Object;

   procedure Mixed_Initialization_Index
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span;
      Source : String; Procedures : Procedure_Metadata;
      Name : Entity_Kind; Count : Procedure_Bindings.Formal_Count)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, L, Text, R) and then Count <= Procedures.Parameter_Count,
       Post => Raw_Initialization_Index (Raw, L, Source, Procedures, Name, Count) =
         Initialization_Index_Model (Text, R, Source, Procedures, Name, Count),
       Subprogram_Variant => (Decreases => Count)
   is
   begin
      if Count = 0 then return; end if;
      Mixed_String_Congruence
        (Raw, L, Text, R, Initialization_Message (Source, Procedures.Parameters (Count)));
      Mixed_Initialization_Index (Raw, L, Text, R, Source, Procedures, Name, Count - 1);
   end Mixed_Initialization_Index;

   procedure Mixed_Formal_Advisory_Message
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span;
      Name : Entity_Kind; Source : String; Functions : Function_Metadata;
      Procedures : Procedure_Metadata; Only_Read : Boolean)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, L, Text, R),
       Post => Raw_Formal_Advisory_Message (Raw, L, Name, Source, Functions, Procedures, Only_Read) =
         Formal_Advisory_Message (Text, R, Name, Source, Functions, Procedures, Only_Read)
   is
   begin
      for P in 1 .. Procedures.Parameter_Count loop
         pragma Loop_Invariant (for all I in 1 .. P - 1 =>
           Raw_String_Equal (Raw, L, Formal_Advisory_Text
             (Source, Procedures.Parameters (I).First, Procedures.Parameters (I).After, Only_Read)) =
           String_Equal (Text, R, Formal_Advisory_Text
             (Source, Procedures.Parameters (I).First, Procedures.Parameters (I).After, Only_Read)));
         Mixed_String_Congruence (Raw, L, Text, R, Formal_Advisory_Text
           (Source, Procedures.Parameters (P).First, Procedures.Parameters (P).After, Only_Read));
      end loop;
      for P in 1 .. Functions.Parameter_Count loop
         pragma Loop_Invariant (for all I in 1 .. P - 1 =>
           Raw_String_Equal (Raw, L, Formal_Advisory_Text
             (Source, Functions.Parameters (I).First, Functions.Parameters (I).After, False)) =
           String_Equal (Text, R, Formal_Advisory_Text
             (Source, Functions.Parameters (I).First, Functions.Parameters (I).After, False)));
         Mixed_String_Congruence (Raw, L, Text, R, Formal_Advisory_Text
           (Source, Functions.Parameters (P).First, Functions.Parameters (P).After, False));
      end loop;
   end Mixed_Formal_Advisory_Message;

   procedure Mixed_Diagnostic_Message
     (Raw : Raw_Bytes.Sequence; L_Rule, L_Message, L_File : Raw_Scan.Span;
      Text : String; R_Rule, R_Message, R_File : Span; Kind : List_Kind; Name : Entity_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, L_Rule, Text, R_Rule)
         and then Mixed_Field (Raw, L_Message, Text, R_Message)
         and then Mixed_Field (Raw, L_File, Text, R_File),
       Post => Raw_Diagnostic_Message
         (Raw, L_Rule, L_Message, L_File, Kind, Name, Source, Functions, Procedures, Context => Context) =
           Diagnostic_Message
             (Text, R_Rule, R_Message, R_File, Kind, Name, Source, Functions, Procedures, Context => Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Initializer_Message);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Raw_Initializer_Message);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Procedure_Output_Message);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Raw_Procedure_Output_Message);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Formal_Advisory_Message);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Raw_Formal_Advisory_Message);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Output_Message);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Raw_Output_Message);
   begin
      Mixed_String_Congruence (Raw, L_Rule, Text, R_Rule, Atom_UNUSED_VARIABLE);
      Mixed_String_Congruence (Raw, L_Rule, Text, R_Rule, Atom_INOUT_ONLY_READ);
      Mixed_String_Congruence (Raw, L_Rule, Text, R_Rule, Atom_UNUSED_INITIAL_VALUE);
      Mixed_String_Congruence (Raw, L_Rule, Text, R_Rule, Atom_INEFFECTIVE);
      Mixed_String_Congruence (Raw, L_Rule, Text, R_Rule, Atom_DEAD_CODE);
      Mixed_Initializer_Message (Raw, L_Message, Text, R_Message, Call_Name => Atom_Empty);
      Mixed_Initializer_Message (Raw, L_Message, Text, R_Message, Call_Name => Read_Line_Name);
      Mixed_Initializer_Message (Raw, L_Message, Text, R_Message, True, Call_Name => Atom_Empty);
      Mixed_String_Congruence (Raw, L_Message, Text, R_Message, Unused_Scalar_Input (Name, Source, Procedures));
      Mixed_String_Congruence (Raw, L_File, Text, R_File, Application_Metadata.Declaration_File (Source, Context));
      Mixed_String_Congruence (Raw, L_File, Text, R_File, Application_Metadata.Implementation_File (Source, Context));
      Mixed_String_Congruence (Raw, L_Message, Text, R_Message, No_Effect_Text (Name, Source, Procedures));
      Mixed_Output_Message (Raw, L_Message, Text, R_Message, Put_Name, Context.IO_Loaded);
      Mixed_Output_Message (Raw, L_Message, Text, R_Message, Put_Line_Name, Context.IO_Loaded);
      Mixed_Procedure_Output_Message (Raw, L_Message, Text, R_Message, Name, Source, Procedures, Context => Context);
      Mixed_Formal_Advisory_Message (Raw, L_Message, Text, R_Message, Name, Source, Functions, Procedures, True);
      Mixed_Formal_Advisory_Message (Raw, L_Message, Text, R_Message, Name, Source, Functions, Procedures, False);
      Mixed_String_Congruence (Raw, L_Message, Text, R_Message, Atom_unused_assignment);
      Mixed_String_Congruence (Raw, L_Message, Text, R_Message, Atom_statement_no_effect);
      Mixed_String_Congruence (Raw, L_Message, Text, R_Message, Atom_statement_unreachable);
   end Mixed_Diagnostic_Message;

   procedure Mixed_Reader
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span; Kind : List_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Record_Observation_Agreement
           (Raw, L, LE, Text, R, RE, False, Source, Functions, Procedures, Context),
       Post => Raw_Reader_Policy (Raw, L, LE, Kind, Source, Functions, Procedures, Context) =
         Reader_Policy (Text, R, RE, Kind, Source, Functions, Procedures, Context)
   is
      Site : constant Reader.Duty := Reader.Site
        (Coordinate_Value (Text, Field_Spec (Text, R, JSON_line)),
         Coordinate_Value (Text, Field_Spec (Text, R, JSON_col)),
         String_Equal (Text, Field_Spec (Text, R, JSON_rule), Reader.Preservation));
   begin
      Mixed_Coordinate (Raw, Raw_Field (Raw, L, JSON_line), Text, Field_Spec (Text, R, JSON_line));
      Mixed_Coordinate (Raw, Raw_Field (Raw, L, JSON_col), Text, Field_Spec (Text, R, JSON_col));
      Mixed_Coordinate (Raw, Raw_Field (Raw, L, JSON_check_line), Text, Field_Spec (Text, R, JSON_check_line));
      Mixed_Coordinate (Raw, Raw_Field (Raw, L, JSON_check_col), Text, Field_Spec (Text, R, JSON_check_col));
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_file),
         Text, Field_Spec (Text, R, JSON_file), Reader.File (Site));
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_check_file),
         Text, Field_Spec (Text, R, JSON_check_file), Reader.File (Site));
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_rule),
         Text, Field_Spec (Text, R, JSON_rule), Reader.Preservation);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_rule),
         Text, Field_Spec (Text, R, JSON_rule), Reader.Rule (Site));
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, Raw_Field (Raw, L, JSON_message), JSON_text),
         Text, Field_Spec (Text, Field_Spec (Text, R, JSON_message), JSON_text), Reader.Message (Site));
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_severity),
         Text, Field_Spec (Text, R, JSON_severity), Atom_info);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, Raw_Field (Raw, L, JSON_unproved_status), JSON_status),
         Text, Field_Spec (Text, Field_Spec (Text, R, JSON_unproved_status), JSON_status), Atom_unknown);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_how_proved),
         Text, Field_Spec (Text, R, JSON_how_proved), JSON_flow);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_how_proved),
         Text, Field_Spec (Text, R, JSON_how_proved), Atom_prover);
   end Mixed_Reader;

   procedure Mixed_Record_Congruence
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span; Kind : List_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Kind /= References
         and then Record_Observation_Agreement (Raw, L, LE, Text, R, RE, Kind = Main_Advisories, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context),
       Post => Raw_Record_Policy (Raw, L, LE, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope) = Record_Policy (Text, R, RE, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Diagnostic_Message);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Raw_Diagnostic_Message);
      --  The helper lemmas below establish exact classifier equalities.
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Reader_Policy);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Raw_Reader_Policy);
      --  This caller only combines those facts into the complete record policy.
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Initializer_Message);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Raw_Initializer_Message);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Procedure_Output_Message);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Raw_Procedure_Output_Message);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Initialization_Index_Model);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Raw_Initialization_Index);
   begin
      if Kind in Reader_Flow | Reader_Proof | Reader_Witness then
         Mixed_Reader (Raw, L, LE, Text, R, RE, Kind, Source, Functions, Procedures, Context);
         return;
      end if;
      Mixed_Coordinate (Raw, Raw_Field (Raw, L, JSON_line), Text, Field_Spec (Text, R, JSON_line));
      Mixed_Coordinate (Raw, Raw_Field (Raw, L, JSON_col), Text, Field_Spec (Text, R, JSON_col));
      Mixed_Coordinate (Raw, Raw_Field (Raw, L, JSON_check_line), Text, Field_Spec (Text, R, JSON_check_line));
      Mixed_Coordinate (Raw, Raw_Field (Raw, L, JSON_check_col), Text, Field_Spec (Text, R, JSON_check_col));
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_check_file), Text, Field_Spec (Text, R, JSON_check_file),
         Application_Metadata.Implementation_File (Source, Context));
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_check_file), Text, Field_Spec (Text, R, JSON_check_file),
         Application_Metadata.Declaration_File (Source, Context));
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_rule), Text, Field_Spec (Text, R, JSON_rule), Atom_VC_Task_Termination);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, Raw_Field (Raw, L, JSON_message), JSON_text),
         Text, Field_Spec (Text, Field_Spec (Text, R, JSON_message), JSON_text), Atom_Nontermination);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, Raw_Field (Raw, L, JSON_message), JSON_text),
         Text, Field_Spec (Text, Field_Spec (Text, R, JSON_message), JSON_text), Atom_Time_Range);
      Mixed_String_Congruence (Raw, Raw_Field (Raw, L, JSON_rule), Text, Field_Spec (Text, R, JSON_rule), Atom_VC_Ceiling);
      Mixed_Case_String_Equal
        (Raw, Raw_Field (Raw, Raw_Field (Raw, L, JSON_message), JSON_text),
         Text, Field_Spec (Text, Field_Spec (Text, R, JSON_message), JSON_text),
         Ceiling_Message (Source, Context), Exact_Prefix => Ceiling_Message_Prefix'Length);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, Raw_Field (Raw, L, JSON_unproved_status), JSON_status),
         Text, Field_Spec (Text, Field_Spec (Text, R, JSON_unproved_status), JSON_status), Atom_unknown);
      Mixed_Initialization_Index
        (Raw, Raw_Field (Raw, Raw_Field (Raw, L, JSON_message), JSON_text),
         Text, Field_Spec (Text, Field_Spec (Text, R, JSON_message), JSON_text), Source, Procedures,
         Raw_Entity_Name (Raw, Raw_Referenced_Entity (Raw, LE, Raw_Field (Raw, L, JSON_entity)),
           Source => Source, Functions => Functions, Procedures => Procedures, Context => Context), Procedures.Parameter_Count);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, Raw_Field (Raw, L, JSON_message), JSON_text),
         Text, Field_Spec (Text, Field_Spec (Text, R, JSON_message), JSON_text),
         Local_Initialization_Message (Local_Slot
           (Raw_Entity_Name (Raw, Raw_Referenced_Entity (Raw, LE, Raw_Field (Raw, L, JSON_entity)),
              Source, Functions, Procedures, Context),
            Raw_Coordinate_Value (Raw, Raw_Field (Raw, L, JSON_line)),
            Raw_Coordinate_Value (Raw, Raw_Field (Raw, L, JSON_col)), Source, Context), Source, Context));
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_rule),
         Text, Field_Spec (Text, R, JSON_rule), Atom_UNUSED_VARIABLE);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_rule),
         Text, Field_Spec (Text, R, JSON_rule), Atom_UNUSED_INITIAL_VALUE);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_rule),
         Text, Field_Spec (Text, R, JSON_rule), Atom_UNINITIALIZED);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_rule),
         Text, Field_Spec (Text, R, JSON_rule), Atom_SUBPROGRAM_TERMINATION);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, Raw_Field (Raw, L, JSON_message), JSON_text),
         Text, Field_Spec (Text, Field_Spec (Text, R, JSON_message), JSON_text),
         Termination_Message (Raw_Entity_Name
           (Raw, Raw_Referenced_Entity (Raw, LE, Raw_Field (Raw, L, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context), Source => Source, Functions => Functions));
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_severity),
         Text, Field_Spec (Text, R, JSON_severity), Atom_warning);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_severity),
         Text, Field_Spec (Text, R, JSON_severity), Atom_info);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_how_proved),
         Text, Field_Spec (Text, R, JSON_how_proved), JSON_flow);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_how_proved),
         Text, Field_Spec (Text, R, JSON_how_proved), Atom_prover);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_how_proved),
         Text, Field_Spec (Text, R, JSON_how_proved), Atom_trivial);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_file),
         Text, Field_Spec (Text, R, JSON_file), Atom_main_adb);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_file),
         Text, Field_Spec (Text, R, JSON_file), Application_Metadata.Declaration_File (Source, Context));
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_file),
         Text, Field_Spec (Text, R, JSON_file), Application_Metadata.Implementation_File (Source, Context));
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_rule),
         Text, Field_Spec (Text, R, JSON_rule), Atom_UNUSED_VARIABLE);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_rule),
         Text, Field_Spec (Text, R, JSON_rule), Atom_INOUT_ONLY_READ);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_rule),
         Text, Field_Spec (Text, R, JSON_rule), Atom_UNUSED_INITIAL_VALUE);

      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_file),
         Text, Field_Spec (Text, R, JSON_file), Atom_silver_io_ads);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_file),
         Text, Field_Spec (Text, R, JSON_file), Atom_silver_io_adb);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_file),
         Text, Field_Spec (Text, R, JSON_file), Atom_silver_output_libc_ads);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_file),
         Text, Field_Spec (Text, R, JSON_file), Atom_silver_arguments_ads);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_file),
         Text, Field_Spec (Text, R, JSON_file), Atom_silver_arguments_adb);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_file),
         Text, Field_Spec (Text, R, JSON_file), Atom_silver_runtime_ads);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_rule),
         Text, Field_Spec (Text, R, JSON_rule), Atom_VC_POSTCONDITION);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_rule),
         Text, Field_Spec (Text, R, JSON_rule), Atom_VC_RANGE_CHECK);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_rule),
         Text, Field_Spec (Text, R, JSON_rule), Atom_VC_LENGTH_CHECK);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_rule),
         Text, Field_Spec (Text, R, JSON_rule), Atom_VC_OVERFLOW_CHECK);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_rule),
         Text, Field_Spec (Text, R, JSON_rule), Atom_VC_DIVISION_CHECK);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_rule),
         Text, Field_Spec (Text, R, JSON_rule), Atom_VC_INDEX_CHECK);
      Mixed_Test_Congruence
        (Raw, Raw_Field (Raw, L, JSON_line),
         Text, Field_Spec (Text, R, JSON_line));
      Mixed_Test_Congruence
        (Raw, Raw_Field (Raw, L, JSON_col),
         Text, Field_Spec (Text, R, JSON_col));
      Mixed_Test_Congruence
        (Raw, Raw_Field (Raw, L, JSON_rule),
         Text, Field_Spec (Text, R, JSON_rule));
      if Kind = Main_Advisories then
         Mixed_String_Congruence
           (Raw, Raw_Field (Raw, L, JSON_rule), Text, Field_Spec (Text, R, JSON_rule), Atom_imprecise_image);
         Mixed_String_Congruence
           (Raw, Raw_Field (Raw, L, JSON_rule), Text, Field_Spec (Text, R, JSON_rule), Atom_array_initialization);
         Mixed_String_Congruence
           (Raw, Raw_Field (Raw, L, JSON_rule), Text, Field_Spec (Text, R, JSON_rule), Atom_operator_reassociation);
         Mixed_String_Congruence
           (Raw, Raw_Field (Raw, Raw_Field (Raw, L, JSON_message), JSON_text),
            Text, Field_Spec (Text, Field_Spec (Text, R, JSON_message), JSON_text), Atom_operator_reassociation_message);
         Mixed_String_Congruence
           (Raw, Raw_Field (Raw, Raw_Field (Raw, L, JSON_message), JSON_text),
            Text, Field_Spec (Text, Field_Spec (Text, R, JSON_message), JSON_text), Atom_array_initialization_message);
         Mixed_String_Congruence
           (Raw, Raw_Field (Raw, L, JSON_suppressed), Text, Field_Spec (Text, R, JSON_suppressed), Atom_Empty);
         Mixed_String_Congruence
           (Raw, Raw_Field (Raw, Raw_Field (Raw, L, JSON_message), JSON_text),
            Text, Field_Spec (Text, Field_Spec (Text, R, JSON_message), JSON_text), Atom_image_message);
         Mixed_String_Congruence
           (Raw, Raw_Field (Raw, Raw_Field (Raw, L, JSON_message), JSON_text),
            Text, Field_Spec (Text, Field_Spec (Text, R, JSON_message), JSON_text), Atom_image_message_lower);
         Mixed_String_Congruence
           (Raw, Raw_Field (Raw, Raw_Field (Raw, L, JSON_message), JSON_text),
            Text, Field_Spec (Text, Field_Spec (Text, R, JSON_message), JSON_text), Atom_image_message_upper);
         Mixed_String_Congruence
           (Raw, Raw_Field (Raw, Raw_Field (Raw, L, JSON_unproved_status), JSON_status),
            Text, Field_Spec (Text, Field_Spec (Text, R, JSON_unproved_status), JSON_status), Atom_unknown);
         Mixed_Empty_Object
           (Raw, Raw_Field (Raw, L, JSON_check_tree), Text, Field_Spec (Text, R, JSON_check_tree));
      end if;
      pragma Assert
        (Raw_Termination_Policy (Raw, L, LE, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) =
           Termination_Policy (Text, R, RE, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context));
      pragma Assert
        (Raw_Initialization_Policy (Raw, L, LE, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) =
           Initialization_Policy (Text, R, RE, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context));
      if Kind in Main_Diagnostics then
         Mixed_Diagnostic_Message
           (Raw, Raw_Field (Raw, L, JSON_rule),
            Raw_Field (Raw, Raw_Field (Raw, L, JSON_message), JSON_text), Raw_Field (Raw, L, JSON_file),
            Text, Field_Spec (Text, R, JSON_rule),
            Field_Spec (Text, Field_Spec (Text, R, JSON_message), JSON_text), Field_Spec (Text, R, JSON_file), Kind,
            Raw_Entity_Name (Raw, Raw_Referenced_Entity (Raw, LE, Raw_Field (Raw, L, JSON_entity)),
              Source => Source, Functions => Functions, Procedures => Procedures, Context => Context),
            Source, Functions, Procedures, Context => Context);
         pragma Assert
           (Raw_Record_Policy (Raw, L, LE, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope) =
              Record_Policy (Text, R, RE, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope));
      end if;
   end Mixed_Record_Congruence;
   function Reference_Observation_Agreement
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function Reference_Observation_Agreement
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (Mixed_Field
        (Raw, Raw_Field (Raw, L, JSON_predicate),
         Text, Field_Spec (Text, R, JSON_predicate))
      and then Mixed_Field
        (Raw, Raw_Field (Raw, L, JSON_arg),
         Text, Field_Spec (Text, R, JSON_arg))
      and then Raw_Entity_Name
        (Raw, Raw_Referenced_Entity (Raw, LE, Raw_Field (Raw, L, JSON_arg)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) =
          Entity_Name_Spec
            (Text, Referenced_Entity_Spec (Text, RE, Field_Spec (Text, R, JSON_arg)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context));

   procedure Mixed_Reference_Congruence
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Reference_Observation_Agreement (Raw, L, LE, Text, R, RE, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context),
       Post => Raw_Reference_Policy (Raw, LE, L, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope) = Reference_Policy (Text, RE, R, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope)
   is
   begin
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_predicate),
         Text, Field_Spec (Text, R, JSON_predicate), Atom_CLAIM_POST);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_predicate),
         Text, Field_Spec (Text, R, JSON_predicate), Atom_CLAIM_AORTE);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_predicate),
         Text, Field_Spec (Text, R, JSON_predicate), Atom_CLAIM_EFFECTS);
   end Mixed_Reference_Congruence;

   function Raw_State (State : Member_State) return Raw_Scan.Member_State is
     (case State is
        when Broken => Raw_Scan.Broken,
        when Finished => Raw_Scan.Finished,
        when Present => Raw_Scan.Present)
     with Ghost => Static;

   --  Item correspondence preserves record order and malformed/finished states.
   --  It is independent of the result of List_Policy or Record_Policy.
   function List_Items_Agreement
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; LP : Raw_Scan.Offset;
      Text : String; R, RE : Span; RP : Offset;
      For_References : Boolean; For_Image : Boolean := False;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Raw_Scan.Valid (Raw, L) and then Valid (Text, R)
         and then LP >= L.First + 1 and then LP <= Raw_Bytes.Length (Raw) + 1
         and then RP in R.First + 1 .. Text'Length + 1,
       Subprogram_Variant => (Decreases => (Raw_Bytes.Length (Raw) + 1) - LP);

   function List_Items_Agreement
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; LP : Raw_Scan.Offset;
      Text : String; R, RE : Span; RP : Offset;
      For_References : Boolean; For_Image : Boolean := False;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (declare LM : constant Raw_Scan.Member := Raw_Scan.Item_Spec (Raw, L, LP);
              RM : constant Member := Item_Spec (Text, R, RP);
      begin
        LM.State = Raw_State (RM.State) and then
          (case LM.State is
             when Raw_Scan.Broken | Raw_Scan.Finished => True,
             when Raw_Scan.Present =>
               (if For_References then
                  Reference_Observation_Agreement (Raw, LM.Value, LE, Text, RM.Value, RE, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
                else Record_Observation_Agreement (Raw, LM.Value, LE, Text, RM.Value, RE, For_Image, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context))
               and then List_Items_Agreement
                 (Raw, L, LE, LM.Next, Text, R, RE, RM.Next, For_References, For_Image, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)));

   --  An observed reference preserves its resolved identity and the two
   --  predicate comparisons. Both folds therefore take the same next step
   --  for any prefix, including a duplicate in either representation.
   procedure Mixed_Assumption_Sets
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; LP : Raw_Scan.Offset;
      Text : String; R, RE : Span; RP : Offset;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope; Seen : Assumption_Sets)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Raw_Scan.Valid (Raw, L) and then Valid (Text, R)
         and then LP >= L.First + 1 and then LP <= Raw_Bytes.Length (Raw) + 1
         and then RP in R.First + 1 .. Text'Length + 1
         and then List_Items_Agreement
           (Raw, L, LE, LP, Text, R, RE, RP, True, False, Source, Functions, Procedures, Context),
       Post => Raw_Assumption_Sets_From (Raw, L, LE, LP, Source, Functions, Procedures, Context, Scope, Seen) =
                 Assumption_Sets_From (Text, R, RE, RP, Source, Functions, Procedures, Context, Scope, Seen),
       Subprogram_Variant => (Decreases => (Raw_Bytes.Length (Raw) + 1) - LP)
   is
      LM : constant Raw_Scan.Member := Raw_Scan.Item_Spec (Raw, L, LP);
      RM : constant Member := Item_Spec (Text, R, RP);
   begin
      if LM.State = Raw_Scan.Present then
         declare
            Target : constant Entity_Kind :=
              Reference_Target_Spec (Text, RE, RM.Value, Source, Functions, Procedures, Context);
            Predicate : constant Span := Field_Spec (Text, RM.Value, JSON_predicate);
            Token : constant Assumption_Kind := Token_Kind
              (String_Equal (Text, Predicate, Atom_CLAIM_EFFECTS),
               String_Equal (Text, Predicate, Atom_CLAIM_POST));
         begin
            Mixed_String_Congruence
              (Raw, Raw_Field (Raw, LM.Value, JSON_predicate), Text, Predicate, Atom_CLAIM_EFFECTS);
            Mixed_String_Congruence
              (Raw, Raw_Field (Raw, LM.Value, JSON_predicate), Text, Predicate, Atom_CLAIM_POST);
            Mixed_Assumption_Sets
              (Raw, L, LE, LM.Next, Text, R, RE, RM.Next, Source, Functions, Procedures, Context,
               Scope, Add_Assumption (Seen, Target, Token));
         end;
      end if;
   end Mixed_Assumption_Sets;

   procedure Mixed_List_Items_Congruence
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; LP : Raw_Scan.Offset;
      Text : String; R, RE : Span; RP : Offset; Kind : List_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Raw_Scan.Valid (Raw, L) and then Valid (Text, R)
         and then LP >= L.First + 1 and then LP <= Raw_Bytes.Length (Raw) + 1
         and then RP in R.First + 1 .. Text'Length + 1
         and then List_Items_Agreement
           (Raw, L, LE, LP, Text, R, RE, RP, Kind = References, Kind = Main_Advisories, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context),
       Post => Raw_List_From (Raw, L, LE, Kind, LP, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope) = List_From (Text, R, RE, Kind, RP, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope),
       Subprogram_Variant => (Decreases => (Raw_Bytes.Length (Raw) + 1) - LP)
   is
      LM : constant Raw_Scan.Member := Raw_Scan.Item_Spec (Raw, L, LP);
      RM : constant Member := Item_Spec (Text, R, RP);
   begin
      if LM.State = Raw_Scan.Present then
         if Kind = References then
            Mixed_Reference_Congruence (Raw, LM.Value, LE, Text, RM.Value, RE, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope);
         else
            Mixed_Record_Congruence (Raw, LM.Value, LE, Text, RM.Value, RE, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope);
         end if;
         Mixed_List_Items_Congruence
           (Raw, L, LE, LM.Next, Text, R, RE, RM.Next, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope);
      end if;
   end Mixed_List_Items_Congruence;

   function List_Observation_Agreement
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span;
      For_References : Boolean; For_Image : Boolean := False;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;

   function List_Observation_Agreement
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span;
      For_References : Boolean; For_Image : Boolean := False;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (Raw_Scan.Valid (Raw, L) = Valid (Text, R)
      and then (if Raw_Scan.Valid (Raw, L) then
        Raw_Bytes.Get (Raw, L.First) = Text (R.First) and then Raw_Bytes.Get (Raw, L.Last) = Text (R.Last)
        and then (if Raw_Bytes.Get (Raw, L.First) = '[' and then Raw_Bytes.Get (Raw, L.Last) = ']' then
          List_Items_Agreement
            (Raw, L, LE, L.First + 1, Text, R, RE, R.First + 1, For_References, For_Image, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context))));

   procedure Mixed_List_Congruence
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span; Kind : List_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then List_Observation_Agreement (Raw, L, LE, Text, R, RE, Kind = References, Kind = Main_Advisories, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context),
       Post => Raw_List_Spec (Raw, L, LE, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope) = List_Spec (Text, R, RE, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope)
   is
   begin
      if Raw_Scan.Valid (Raw, L) and then Raw_Bytes.Get (Raw, L.First) = '[' and then Raw_Bytes.Get (Raw, L.Last) = ']' then
         if Protected_Assumptions (Kind, Scope, Context) then
            Mixed_Assumption_Sets
              (Raw, L, LE, L.First + 1, Text, R, RE, R.First + 1, Source, Functions, Procedures, Context,
               Scope, No_Assumptions);
         end if;
         Mixed_List_Items_Congruence (Raw, L, LE, L.First + 1, Text, R, RE, R.First + 1, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope);
      end if;
   end Mixed_List_Congruence;

   procedure Observe_Check_Record
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, LE, Text, RE)
         and then Projection_Observations.Check_Record
           (Raw, L, Raw_Scan.From_String (Text), Observation_Span (R)),
       Post => Record_Observation_Agreement (Raw, L, LE, Text, R, RE, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
   is
   begin
      Mixed_Record_Field (Raw, L, Text, R, JSON_severity);
      Mixed_Record_Field (Raw, L, Text, R, JSON_how_proved);
      Mixed_Record_Field (Raw, L, Text, R, JSON_file);
      Mixed_Record_Field (Raw, L, Text, R, JSON_line);
      Mixed_Record_Field (Raw, L, Text, R, JSON_col);
      Mixed_Record_Field (Raw, L, Text, R, JSON_check_file);
      Mixed_Record_Field (Raw, L, Text, R, JSON_check_line);
      Mixed_Record_Field (Raw, L, Text, R, JSON_check_col);
      Mixed_Record_Field (Raw, L, Text, R, JSON_rule);
      Mixed_Record_Field (Raw, L, Text, R, JSON_entity);
      Mixed_Record_Field (Raw, L, Text, R, JSON_justification);
      Mixed_Record_Field (Raw, L, Text, R, JSON_justified);
      Mixed_Record_Field (Raw, L, Text, R, JSON_suppressed);
      Mixed_Record_Field (Raw, L, Text, R, JSON_annot_kind);
      Mixed_Record_Field (Raw, L, Text, R, JSON_justif_msg);
      Mixed_Record_Field (Raw, L, Text, R, JSON_unproved_status);
      Mixed_Preserved_Field
        (Raw, Raw_Field (Raw, L, JSON_unproved_status), Text, Field_Spec (Text, R, JSON_unproved_status), JSON_status);
      Mixed_Record_Field (Raw, L, Text, R, JSON_message);
      Mixed_Preserved_Field
        (Raw, Raw_Field (Raw, L, JSON_message), Text, Field_Spec (Text, R, JSON_message), JSON_text);
      Mixed_Referenced_Entity
        (Raw, LE, Raw_Field (Raw, L, JSON_entity), Text, RE, Field_Spec (Text, R, JSON_entity));
      Mixed_Entity_Name
        (Raw, Raw_Referenced_Entity (Raw, LE, Raw_Field (Raw, L, JSON_entity)),
         Text, Referenced_Entity_Spec (Text, RE, Field_Spec (Text, R, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
   end Observe_Check_Record;

   procedure Observe_Preserved_Record
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span;
      For_Image : Boolean := False;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, LE, Text, RE)
         and then Mixed_Field (Raw, L, Text, R),
       Post => Record_Observation_Agreement (Raw, L, LE, Text, R, RE, For_Image, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
   is
   begin
      Mixed_Preserved_Field (Raw, L, Text, R, JSON_severity);
      Mixed_Preserved_Field (Raw, L, Text, R, JSON_how_proved);
      Mixed_Preserved_Field (Raw, L, Text, R, JSON_file);
      Mixed_Preserved_Field (Raw, L, Text, R, JSON_line);
      Mixed_Preserved_Field (Raw, L, Text, R, JSON_col);
      Mixed_Preserved_Field (Raw, L, Text, R, JSON_check_file);
      Mixed_Preserved_Field (Raw, L, Text, R, JSON_check_line);
      Mixed_Preserved_Field (Raw, L, Text, R, JSON_check_col);
      Mixed_Preserved_Field (Raw, L, Text, R, JSON_rule);
      Mixed_Preserved_Field (Raw, L, Text, R, JSON_entity);
      Mixed_Preserved_Field (Raw, L, Text, R, JSON_justification);
      Mixed_Preserved_Field (Raw, L, Text, R, JSON_justified);
      Mixed_Preserved_Field (Raw, L, Text, R, JSON_suppressed);
      Mixed_Preserved_Field (Raw, L, Text, R, JSON_annot_kind);
      Mixed_Preserved_Field (Raw, L, Text, R, JSON_justif_msg);
      Mixed_Preserved_Field (Raw, L, Text, R, JSON_message);
      Mixed_Preserved_Field
        (Raw, Raw_Field (Raw, L, JSON_message), Text, Field_Spec (Text, R, JSON_message), JSON_text);
      Mixed_Referenced_Entity
        (Raw, LE, Raw_Field (Raw, L, JSON_entity), Text, RE, Field_Spec (Text, R, JSON_entity));
      Mixed_Entity_Name
        (Raw, Raw_Referenced_Entity (Raw, LE, Raw_Field (Raw, L, JSON_entity)),
         Text, Referenced_Entity_Spec (Text, RE, Field_Spec (Text, R, JSON_entity)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      if For_Image then
         Mixed_Preserved_Field (Raw, L, Text, R, JSON_check_tree);
      end if;
      Mixed_Preserved_Field (Raw, L, Text, R, JSON_unproved_status);
      Mixed_Preserved_Field
        (Raw, Raw_Field (Raw, L, JSON_unproved_status), Text, Field_Spec (Text, R, JSON_unproved_status), JSON_status);
   end Observe_Preserved_Record;

   procedure Observe_Reference
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, LE, Text, RE) and then Mixed_Field (Raw, L, Text, R),
       Post => Reference_Observation_Agreement (Raw, L, LE, Text, R, RE, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
   is
   begin
      Mixed_Preserved_Field (Raw, L, Text, R, JSON_predicate);
      Mixed_Preserved_Field (Raw, L, Text, R, JSON_arg);
      Mixed_Referenced_Entity
        (Raw, LE, Raw_Field (Raw, L, JSON_arg), Text, RE, Field_Spec (Text, R, JSON_arg));
      Mixed_Entity_Name
        (Raw, Raw_Referenced_Entity (Raw, LE, Raw_Field (Raw, L, JSON_arg)),
         Text, Referenced_Entity_Spec (Text, RE, Field_Spec (Text, R, JSON_arg)), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
   end Observe_Reference;

   procedure Item_Inside
     (Raw : Raw_Bytes.Sequence; Items : Raw_Scan.Span; Position : Raw_Scan.Offset)
     with Ghost => Static, Global => null,
       Pre => Raw_Scan.Valid (Raw, Items)
         and then Position >= Items.First + 1 and then Position <= Raw_Bytes.Length (Raw) + 1,
       Post => (if Raw_Scan.Item_Spec (Raw, Items, Position).State = Raw_Scan.Present then
         Raw_Scan.Item_Spec (Raw, Items, Position).Value.First >= Position
         and then Raw_Scan.Item_Spec (Raw, Items, Position).Value.Last < Items.Last)
   is
   begin
      null;
   end Item_Inside;

   procedure Observe_Preserved_Items
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; LP : Raw_Scan.Offset;
      Text : String; R, RE : Span; RP : Offset;
      For_References : Boolean; For_Image : Boolean := False;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Content (Raw, L, Text, R) and then Mixed_Field (Raw, LE, Text, RE)
         and then RP in R.First + 1 .. R.Last + 1
         and then LP = L.First + To_Big_Integer (RP - R.First),
       Post => List_Items_Agreement (Raw, L, LE, LP, Text, R, RE, RP, For_References, For_Image, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context),
       Subprogram_Variant => (Decreases => (Raw_Bytes.Length (Raw) + 1) - LP)
   is
      LM : constant Raw_Scan.Member := Raw_Scan.Item_Spec (Raw, L, LP);
      RM : constant Member := Item_Spec (Text, R, RP);
      Projected : constant Raw_Bytes.Sequence := Raw_Scan.From_String (Text);
   begin
      Mixed_To_Content (Raw, L, Text, R);
      Content_Window (Raw, L, Projected, Observation_Span (R));
      Windows.Item_Window (Raw, Projected, L.First, L.Last, LP, To_Big_Integer (R.First) - L.First);
      Item_Observation (Text, R, RP);
      if LM.State = Raw_Scan.Present then
         Item_Inside (Raw, L, LP);
         Window_Part (Raw, L, LM.Value, Projected, Observation_Span (R), Observation_Span (RM.Value));
         Content_Bounded (Raw, LM.Value, Text, RM.Value);
         if For_References then
            Observe_Reference (Raw, LM.Value, LE, Text, RM.Value, RE, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
         else
            Observe_Preserved_Record (Raw, LM.Value, LE, Text, RM.Value, RE, For_Image, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
         end if;
         Observe_Preserved_Items (Raw, L, LE, LM.Next, Text, R, RE, RM.Next, For_References, For_Image, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      end if;
   end Observe_Preserved_Items;

   procedure Observe_Preserved_List
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span;
      For_References : Boolean; For_Image : Boolean := False;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, L, Text, R) and then Mixed_Field (Raw, LE, Text, RE),
       Post => List_Observation_Agreement (Raw, L, LE, Text, R, RE, For_References, For_Image, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
   is
   begin
      if Mixed_Content (Raw, L, Text, R) and then Raw_Bytes.Get (Raw, L.First) = '['
        and then Raw_Bytes.Get (Raw, L.Last) = ']'
      then
         Observe_Preserved_Items (Raw, L, LE, L.First + 1, Text, R, RE, R.First + 1, For_References, For_Image, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      end if;
   end Observe_Preserved_List;

   procedure Observe_Check_Items
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; LP : Raw_Scan.Offset;
      Text : String; R, RE : Span; RP : Offset;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Raw_Scan.Valid (Raw, L) and then Valid (Text, R)
         and then Mixed_Field (Raw, LE, Text, RE)
         and then LP >= L.First + 1 and then LP <= Raw_Bytes.Length (Raw) + 1
         and then RP in R.First + 1 .. Text'Length + 1
         and then Projection_Observations.List_Items
           (Raw, L, LP, Raw_Scan.From_String (Text), Observation_Span (R), To_Big_Integer (RP)),
       Post => List_Items_Agreement (Raw, L, LE, LP, Text, R, RE, RP, False, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context),
       Subprogram_Variant => (Decreases => (Raw_Bytes.Length (Raw) + 1) - LP)
   is
      LM : constant Raw_Scan.Member := Raw_Scan.Item_Spec (Raw, L, LP);
      RM : constant Member := Item_Spec (Text, R, RP);
   begin
      Item_Observation (Text, R, RP);
      if LM.State = Raw_Scan.Present then
         Observe_Check_Record (Raw, LM.Value, LE, Text, RM.Value, RE, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
         Observe_Check_Items (Raw, L, LE, LM.Next, Text, R, RE, RM.Next, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      end if;
   end Observe_Check_Items;

   procedure Observe_Check_List
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, LE, Text, RE)
         and then Raw_Field_Agreement
           (Raw, L, Raw_Scan.From_String (Text), Observation_Span (R), Check_List_Value),
       Post => List_Observation_Agreement (Raw, L, LE, Text, R, RE, False, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
   is
   begin
      if Raw_Scan.Valid (Raw, L) and then Raw_Bytes.Get (Raw, L.First) = '['
        and then Raw_Bytes.Get (Raw, L.Last) = ']'
      then
         Observe_Check_Items (Raw, L, LE, L.First + 1, Text, R, RE, R.First + 1, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      end if;
   end Observe_Check_List;

   procedure Mixed_Map_Name
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; LM : Raw_Scan.Member;
      Text : String; R, RE : Span; RM : Member; Kind : Audit_Kind; Coverage : Boolean;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Content (Raw, L, Text, R) and then Mixed_Field (Raw, LE, Text, RE)
         and then LM.State = Raw_Scan.Present and then RM.State = Present
         and then Mixed_Content (Raw, LM.Key, Text, RM.Key)
         and then Mixed_Content (Raw, LM.Value, Text, RM.Value)
         and then Windows.Shifted_Span
           (LM.Value, Observation_Span (RM.Value), To_Big_Integer (R.First) - L.First),
       Post => Raw_Map_Name (Raw, L, LE, LM, Kind, Coverage, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) =
         Map_Name (Text, R, RE, RM, Kind, Coverage, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
   is
   begin
      if RM.Key.Last - RM.Key.First < 1 then return; end if;
      declare
         Name : constant String := Text (RM.Key.First + 1 .. RM.Key.Last - 1);
         LN : constant Raw_Scan.Span := (LM.Key.First + 1, LM.Key.Last - 1);
      begin
         if Coverage then
            Raw_Dynamic_Field (Raw, LE, LN, Name);
            Mixed_Preserved_Field (Raw, LE, Text, RE, Name);
            Mixed_Entity_Name (Raw, Raw_Field (Raw, LE, Name), Text, Field_Spec (Text, RE, Name), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
            Mixed_String_Congruence
              (Raw, LM.Value, Text, RM.Value,
               Expected_Coverage (Raw_Entity_Name (Raw, Raw_Field (Raw, LE, Name), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context), Kind, Functions => Functions, Procedures => Procedures));
         else
            Raw_Dynamic_Field (Raw, L, LN, Name);
            Mixed_Field_Shift (Raw, L, Text, R, Name);
            Mixed_Preserved_Field (Raw, L, Text, R, Name);
            pragma Assert ((Raw_Field (Raw, L, Name) = LM.Value) =
                           (Field_Spec (Text, R, Name) = RM.Value));
            Mixed_Entity_Name (Raw, LM.Value, Text, RM.Value, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
         end if;
      end;
   end Mixed_Map_Name;

   procedure Mixed_Map_From
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; LP : Raw_Scan.Offset;
      Text : String; R, RE : Span; RP : Offset; Kind : Audit_Kind; Coverage : Boolean;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Content (Raw, L, Text, R) and then Mixed_Field (Raw, LE, Text, RE)
         and then RP in R.First + 1 .. R.Last + 1
         and then LP = L.First + To_Big_Integer (RP - R.First),
       Post => Raw_Map_From (Raw, L, LE, Kind, Coverage, LP, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) =
         Map_From (Text, R, RE, Kind, Coverage, RP, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context),
       Subprogram_Variant => (Decreases => (Raw_Bytes.Length (Raw) + 1) - LP)
   is
      --  Mixed_Map_Name proves equality of the two member classifiers.
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Map_Name);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Raw_Map_Name);
      LM : constant Raw_Scan.Member := Raw_Scan.Member_Spec (Raw, L, LP);
      RM : constant Member := Member_Spec (Text, R, RP);
      Projected : constant Raw_Bytes.Sequence := Raw_Scan.From_String (Text);
   begin
      Mixed_To_Content (Raw, L, Text, R);
      Content_Window (Raw, L, Projected, Observation_Span (R));
      Windows.Member_Window (Raw, Projected, L.First, L.Last, LP, To_Big_Integer (R.First) - L.First);
      Member_Observation (Text, R, RP);
      if LM.State = Raw_Scan.Present then
         Member_Inside (Raw, L, LP);
         Window_Part (Raw, L, LM.Key, Projected, Observation_Span (R), Observation_Span (RM.Key));
         Content_Bounded (Raw, LM.Key, Text, RM.Key);
         Window_Part (Raw, L, LM.Value, Projected, Observation_Span (R), Observation_Span (RM.Value));
         Content_Bounded (Raw, LM.Value, Text, RM.Value);
         Mixed_Map_Name (Raw, L, LE, LM, Text, R, RE, RM, Kind, Coverage, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
         Mixed_Map_From (Raw, L, LE, LM.Next, Text, R, RE, RM.Next, Kind, Coverage, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      end if;
   end Mixed_Map_From;

   procedure Mixed_Map
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span;
      Kind : Audit_Kind; Coverage : Boolean;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, L, Text, R) and then Mixed_Field (Raw, LE, Text, RE),
       Post => Raw_Map_Spec (Raw, L, LE, Kind, Coverage, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) = Map_Spec (Text, R, RE, Kind, Coverage, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
   is
   begin
      if Mixed_Content (Raw, L, Text, R) and then Raw_Bytes.Get (Raw, L.First) = '{'
        and then Raw_Bytes.Get (Raw, L.Last) = '}'
      then
         Mixed_Map_From (Raw, L, LE, L.First + 1, Text, R, RE, R.First + 1, Kind, Coverage, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      end if;
   end Mixed_Map;

   procedure Mixed_Dependencies_From
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; LP : Raw_Scan.Offset;
      Text : String; R, RE : Span; RP : Offset;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Kind : Audit_Kind; Check : Main_Dependency_Check; Required : Claim_Needs;
      Seen : Claim_Registry)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Content (Raw, L, Text, R) and then Mixed_Field (Raw, LE, Text, RE)
         and then RP in R.First + 1 .. R.Last + 1
         and then LP = L.First + To_Big_Integer (RP - R.First),
       Post => Raw_Dependencies_From (Raw, L, LE, LP,
         Source, Functions, Procedures, Context, Kind, Check, Required, Seen) =
         Dependencies_From (Text, R, RE, RP,
         Source, Functions, Procedures, Context, Kind, Check, Required, Seen),
       Subprogram_Variant => (Decreases => (Raw_Bytes.Length (Raw) + 1) - LP)
   is
      LM : constant Raw_Scan.Member := Raw_Scan.Item_Spec (Raw, L, LP);
      RM : constant Member := Item_Spec (Text, R, RP);
      Projected : constant Raw_Bytes.Sequence := Raw_Scan.From_String (Text);
   begin
      Mixed_To_Content (Raw, L, Text, R);
      Content_Window (Raw, L, Projected, Observation_Span (R));
      Windows.Item_Window (Raw, Projected, L.First, L.Last, LP, To_Big_Integer (R.First) - L.First);
      Item_Observation (Text, R, RP);
      if LM.State = Raw_Scan.Present then
         pragma Assert
           (LM.Next = L.First + To_Big_Integer (RM.Next - R.First));
         Item_Inside (Raw, L, LP);
         Window_Part (Raw, L, LM.Value, Projected, Observation_Span (R), Observation_Span (RM.Value));
         Content_Bounded (Raw, LM.Value, Text, RM.Value);
         Mixed_Preserved_Field (Raw, LM.Value, Text, RM.Value, JSON_claim);
         declare
            Left_Claim : constant Raw_Scan.Span := Raw_Field (Raw, LM.Value, JSON_claim);
            Right_Claim : constant Span := Field_Spec (Text, RM.Value, JSON_claim);
         begin
            Observe_Reference
              (Raw, Left_Claim, LE, Text, Right_Claim, RE, Source, Functions, Procedures, Context);
            Mixed_Reference_Congruence
              (Raw, Left_Claim, LE, Text, Right_Claim, RE, Source, Functions, Procedures, Context,
               Scope => Claim_Scope (Kind));
            Mixed_String_Congruence
              (Raw, Raw_Field (Raw, Left_Claim, JSON_predicate),
               Text, Field_Spec (Text, Right_Claim, JSON_predicate), Atom_CLAIM_EFFECTS);
            Mixed_String_Congruence
              (Raw, Raw_Field (Raw, Left_Claim, JSON_predicate),
               Text, Field_Spec (Text, Right_Claim, JSON_predicate), Atom_CLAIM_POST);
            Mixed_Preserved_Field (Raw, LM.Value, Text, RM.Value, JSON_assumptions);
            Observe_Preserved_List
              (Raw, Raw_Field (Raw, LM.Value, JSON_assumptions), LE,
               Text, Field_Spec (Text, RM.Value, JSON_assumptions), RE, True, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
            Mixed_List_Congruence
              (Raw, Raw_Field (Raw, LM.Value, JSON_assumptions), LE,
               Text, Field_Spec (Text, RM.Value, JSON_assumptions), RE, References, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context,
               Scope => Assumption_Scope
                 (Reference_Target_Spec (Text, RE, Right_Claim, Source, Functions, Procedures, Context),
                  Kind, Check, Procedures, Context,
                  Effects_Claim => String_Equal (Text, Field_Spec (Text, Right_Claim, JSON_predicate), Atom_CLAIM_EFFECTS)));
            Mixed_Dependencies_From
              (Raw, L, LE, LM.Next, Text, R, RE, RM.Next, Source, Functions, Procedures, Context, Kind, Check, Required,
               Add_Claim
                 (Seen, Kind, Reference_Target_Spec (Text, RE, Right_Claim, Source, Functions, Procedures, Context),
                  String_Equal (Text, Field_Spec (Text, Right_Claim, JSON_predicate), Atom_CLAIM_EFFECTS),
                  String_Equal (Text, Field_Spec (Text, Right_Claim, JSON_predicate), Atom_CLAIM_POST), Context));
         end;
      end if;
   end Mixed_Dependencies_From;

   procedure Mixed_Dependencies
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Kind : Audit_Kind; Check : Main_Dependency_Check; Required : Claim_Needs)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Mixed_Field (Raw, L, Text, R) and then Mixed_Field (Raw, LE, Text, RE),
       Post => Raw_Dependencies_Spec (Raw, L, LE,
         Source, Functions, Procedures, Context, Kind, Check, Required) =
         Dependencies_Spec (Text, R, RE,
         Source, Functions, Procedures, Context, Kind, Check, Required)
   is
   begin
      pragma Assert (Raw_Scan.Valid (Raw, L) = Valid (Text, R));
      if not Raw_Scan.Valid (Raw, L) then
         pragma Assert (not Raw_Dependencies_Spec (Raw, L, LE,
           Source, Functions, Procedures, Context, Kind, Check, Required));
         pragma Assert (not Dependencies_Spec (Text, R, RE,
           Source, Functions, Procedures, Context, Kind, Check, Required));
         return;
      end if;
      pragma Assert (Mixed_Content (Raw, L, Text, R));
      pragma Assert (Raw_Bytes.Get (Raw, L.First) = Text (R.First));
      pragma Assert (Raw_Bytes.Get (Raw, L.Last) = Text (R.Last));
      if Raw_Bytes.Get (Raw, L.First) /= '[' or else Raw_Bytes.Get (Raw, L.Last) /= ']' then
         pragma Assert (not Raw_Dependencies_Spec (Raw, L, LE,
           Source, Functions, Procedures, Context, Kind, Check, Required));
         pragma Assert (not Dependencies_Spec (Text, R, RE,
           Source, Functions, Procedures, Context, Kind, Check, Required));
         return;
      end if;
      Mixed_Dependencies_From (Raw, L, LE, L.First + 1, Text, R, RE, R.First + 1,
        Source, Functions, Procedures, Context, Kind, Check, Required, No_Registered_Claims);
      pragma Assert (Raw_Dependencies_Spec (Raw, L, LE,
        Source, Functions, Procedures, Context, Kind, Check, Required) =
                      Raw_Dependencies_From (Raw, L, LE, L.First + 1,
                        Source, Functions, Procedures, Context, Kind, Check, Required, No_Registered_Claims));
      pragma Assert (Dependencies_Spec (Text, R, RE, Source, Functions, Procedures, Context, Kind, Check, Required) =
                      Dependencies_From (Text, R, RE, R.First + 1,
                        Source, Functions, Procedures, Context, Kind, Check, Required, No_Registered_Claims));
   end Mixed_Dependencies;

   function Object_Observation_Agreement
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span) return Boolean is
     (Mixed_Content (Raw, L, Text, R) or else Projection_Observations.Root_Objects
       (Raw, L, Raw_Scan.From_String (Text), Observation_Span (R)))
     with Ghost => Static;

   procedure Mixed_Object_Field
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span; Name : String)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Name /= Projection_Observations.Flow_Name and then Name /= Projection_Observations.Proof_Name
         and then Object_Observation_Agreement (Raw, L, Text, R),
       Post => Mixed_Field (Raw, Raw_Field (Raw, L, Name), Text, Field_Spec (Text, R, Name))
   is
   begin
      if Mixed_Content (Raw, L, Text, R) then
         Mixed_Preserved_Field (Raw, L, Text, R, Name);
      else
         Root_Field_Queries
           (Raw, L, L.First + 1, Raw_Scan.From_String (Text), Observation_Span (R),
            To_Big_Integer (R.First) + 1, Name, Preserved_Value);
         Field_Query_Congruence
           (Raw, L, L.First + 1, Raw_Scan.From_String (Text), Observation_Span (R),
            To_Big_Integer (R.First) + 1, Name, Preserved_Value);
         Bounded_Field (Text, R, Name);
         Field_Bounded (Raw, Raw_Field (Raw, L, Name), Text, Field_Spec (Text, R, Name));
      end if;
   end Mixed_Object_Field;

   procedure Observe_Object_List
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span; Name : String;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then (Name = Projection_Observations.Flow_Name or else Name = Projection_Observations.Proof_Name)
         and then Object_Observation_Agreement (Raw, L, Text, R) and then Mixed_Field (Raw, LE, Text, RE),
       Post => List_Observation_Agreement
         (Raw, Raw_Field (Raw, L, Name), LE, Text, Field_Spec (Text, R, Name), RE, False, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
   is
   begin
      if Mixed_Content (Raw, L, Text, R) then
         Mixed_Preserved_Field (Raw, L, Text, R, Name);
         Observe_Preserved_List
           (Raw, Raw_Field (Raw, L, Name), LE, Text, Field_Spec (Text, R, Name), RE, False, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      else
         Root_Field_Queries
           (Raw, L, L.First + 1, Raw_Scan.From_String (Text), Observation_Span (R),
            To_Big_Integer (R.First) + 1, Name, Check_List_Value);
         Field_Query_Congruence
           (Raw, L, L.First + 1, Raw_Scan.From_String (Text), Observation_Span (R),
            To_Big_Integer (R.First) + 1, Name, Check_List_Value);
         Bounded_Field (Text, R, Name);
         Observe_Check_List (Raw, Raw_Field (Raw, L, Name), LE, Text, Field_Spec (Text, R, Name), RE, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      end if;
   end Observe_Object_List;

   procedure Mixed_Empty_Preserved
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length and then Mixed_Field (Raw, L, Text, R),
       Post => Raw_Empty_Array (Raw, L) = Empty_Array_Spec (Text, R)
   is
   begin
      if Mixed_Content (Raw, L, Text, R) and then Raw_Bytes.Get (Raw, L.First) = '['
        and then Raw_Bytes.Get (Raw, L.Last) = ']'
      then
         Mixed_To_Content (Raw, L, Text, R);
         Content_Window (Raw, L, Raw_Scan.From_String (Text), Observation_Span (R));
         Windows.Space_End_Equivalent
           (Raw, Raw_Scan.From_String (Text), L.First, L.Last, L.First + 1, To_Big_Integer (R.First) - L.First);
         Space_End_Observation (Text, R.First + 1);
      end if;
   end Mixed_Empty_Preserved;

   procedure Mixed_Empty_Observed
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then List_Observation_Agreement (Raw, L, LE, Text, R, RE, False, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context),
       Post => Raw_Empty_Array (Raw, L) = Empty_Array_Spec (Text, R)
   is
   begin
      null;
   end Mixed_Empty_Observed;

   procedure Projection_Field_Names
     with Ghost => Static, Global => null,
       Post => JSON_flow = Projection_Observations.Flow_Name
         and then JSON_proof = Projection_Observations.Proof_Name
   is
   begin
      null;
   end Projection_Field_Names;

   procedure Observe_Proof_List
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Object_Observation_Agreement (Raw, L, Text, R)
         and then Mixed_Field (Raw, LE, Text, RE),
       Post => List_Observation_Agreement
         (Raw, Raw_Field (Raw, L, JSON_proof), LE,
          Text, Field_Spec (Text, R, JSON_proof), RE, False, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
   is
   begin
      Projection_Field_Names;
      Observe_Object_List (Raw, L, LE, Text, R, RE, JSON_proof, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
   end Observe_Proof_List;

   procedure Observe_Flow_List
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Object_Observation_Agreement (Raw, L, Text, R)
         and then Mixed_Field (Raw, LE, Text, RE),
       Post => List_Observation_Agreement
         (Raw, Raw_Field (Raw, L, JSON_flow), LE,
          Text, Field_Spec (Text, R, JSON_flow), RE, False, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
   is
   begin
      Projection_Field_Names;
      Observe_Object_List (Raw, L, LE, Text, R, RE, JSON_flow, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
   end Observe_Flow_List;

   --  Transfer the complete function witness requirement in a small proof
   --  context, then use its Boolean equality in the complete object policy.
   procedure Mixed_Termination_Witnesses
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then List_Observation_Agreement
           (Raw, L, LE, Text, R, RE, False, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context),
       Post =>
         (for all I in 1 .. Functions.Count => Raw_List_Spec
           (Raw, L, LE, Argument_Postconditions + I, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)) =
         (for all I in 1 .. Functions.Count => List_Spec
           (Text, R, RE, Argument_Postconditions + I, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context))
   is
      --  The callee proves exact predicate equality. Keep the quantified
      --  transfer at that predicate boundary instead of expanding its bodies.
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Raw_List_Spec);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", List_Spec);
   begin
      for I in 1 .. Functions.Count loop
         Mixed_List_Congruence
           (Raw, L, LE, Text, R, RE, Argument_Postconditions + I,
            Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
         pragma Loop_Invariant (for all J in 1 .. I =>
           Raw_List_Spec (Raw, L, LE, Argument_Postconditions + J,
             Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) =
           List_Spec (Text, R, RE, Argument_Postconditions + J,
             Source => Source, Functions => Functions, Procedures => Procedures, Context => Context));
      end loop;
   end Mixed_Termination_Witnesses;

   procedure Mixed_Worker_Witnesses
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then List_Observation_Agreement
           (Raw, L, LE, Text, R, RE, False, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context),
       Post =>
         (for all I in 1 .. Worker_Witness_Count (Context) => Raw_List_Spec
           (Raw, L, LE, Ceiling_Witness + I, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)) =
         (for all I in 1 .. Worker_Witness_Count (Context) => List_Spec
           (Text, R, RE, Ceiling_Witness + I, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context))
   is
      --  The callee proves exact predicate equality. Keep the quantified
      --  transfer at that predicate boundary instead of expanding its bodies.
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Raw_List_Spec);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", List_Spec);
   begin
      for I in 1 .. Worker_Witness_Count (Context) loop
         Mixed_List_Congruence
           (Raw, L, LE, Text, R, RE, Ceiling_Witness + I,
            Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
         pragma Loop_Invariant (for all J in 1 .. I =>
           Raw_List_Spec (Raw, L, LE, Ceiling_Witness + J,
             Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) =
           List_Spec (Text, R, RE, Ceiling_Witness + J,
             Source => Source, Functions => Functions, Procedures => Procedures, Context => Context));
      end loop;
   end Mixed_Worker_Witnesses;

   procedure Mixed_Initialization_Witnesses
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then List_Observation_Agreement
           (Raw, L, LE, Text, R, RE, False, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context),
       Post =>
         (for all I in 1 .. Procedures.Parameter_Count =>
           (if Required_Output (I, Procedures) then Raw_List_Spec
             (Raw, L, LE, Initialization_Witness_Base + I, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context))) =
         (for all I in 1 .. Procedures.Parameter_Count =>
           (if Required_Output (I, Procedures) then List_Spec
             (Text, R, RE, Initialization_Witness_Base + I, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)))
   is
      --  The callee proves exact predicate equality. Keep the quantified
      --  transfer at that predicate boundary instead of expanding its bodies.
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Raw_List_Spec);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", List_Spec);
   begin
      for I in 1 .. Procedures.Parameter_Count loop
         Mixed_List_Congruence
           (Raw, L, LE, Text, R, RE, Initialization_Witness_Base + I,
            Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
         pragma Loop_Invariant (for all J in 1 .. I =>
           Raw_List_Spec (Raw, L, LE, Initialization_Witness_Base + J,
             Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) =
           List_Spec (Text, R, RE, Initialization_Witness_Base + J,
             Source => Source, Functions => Functions, Procedures => Procedures, Context => Context));
      end loop;
   end Mixed_Initialization_Witnesses;

   procedure Mixed_Required_Effects
     (Raw : Raw_Bytes.Sequence; L, LE : Raw_Scan.Span; Text : String; R, RE : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then List_Observation_Agreement
           (Raw, L, LE, Text, R, RE, False, False, Source, Functions, Procedures, Context),
       Post => Raw_Required_Effects_Spec (Raw, L, LE, Source, Functions, Procedures, Context) =
         Required_Effects_Spec (Text, R, RE, Source, Functions, Procedures, Context)
   is
   begin
      Mixed_List_Congruence (Raw, L, LE, Text, R, RE, First_Action_Clean, Source, Functions, Procedures, Context);
      Mixed_List_Congruence (Raw, L, LE, Text, R, RE, Second_Action_Clean, Source, Functions, Procedures, Context);
      Mixed_List_Congruence (Raw, L, LE, Text, R, RE, Third_Action_Clean, Source, Functions, Procedures, Context);
   end Mixed_Required_Effects;

   procedure Mixed_Object
     (Raw : Raw_Bytes.Sequence; L : Raw_Scan.Span; Text : String; R : Span; Kind : Audit_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Object_Observation_Agreement (Raw, L, Text, R),
       Post => Raw_Object_Policy (Raw, L, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) = Object_Policy (Text, R, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
   is
      --  Mixed_Dependencies proves the two predicates equal for each Check.
      --  Keep that equality available as the loop accumulates its prefix.
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Raw_Dependencies_Spec);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Dependencies_Spec);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Raw_List_Spec);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", List_Spec);
      LE : constant Raw_Scan.Span := Raw_Field (Raw, L, JSON_entities);
      RE : constant Span := Field_Spec (Text, R, JSON_entities);
      Flow_Kind : constant List_Kind :=
          Flow_List (Kind);
   begin
      Projection_Field_Names;
      Mixed_Object_Field (Raw, L, Text, R, JSON_entities);
      Mixed_Object_Field (Raw, L, Text, R, JSON_progress);
      Mixed_Object_Field (Raw, L, Text, R, JSON_stop_reason);
      Mixed_Object_Field (Raw, L, Text, R, JSON_skip_flow_proof);
      Mixed_Object_Field (Raw, L, Text, R, JSON_skip_proof);
      Mixed_Object_Field (Raw, L, Text, R, JSON_pragma_assume);
      Mixed_Object_Field (Raw, L, Text, R, JSON_warn_error);
      Mixed_Object_Field (Raw, L, Text, R, JSON_spark);
      Mixed_Object_Field (Raw, L, Text, R, JSON_assumptions);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_progress), Text, Field_Spec (Text, R, JSON_progress), Atom_PROGRESS_PROOF);
      Mixed_String_Congruence
        (Raw, Raw_Field (Raw, L, JSON_stop_reason), Text, Field_Spec (Text, R, JSON_stop_reason), Atom_STOP_REASON_NONE);
      Mixed_Empty_Preserved (Raw, Raw_Field (Raw, L, JSON_skip_flow_proof), Text, Field_Spec (Text, R, JSON_skip_flow_proof));
      Mixed_Empty_Preserved (Raw, Raw_Field (Raw, L, JSON_skip_proof), Text, Field_Spec (Text, R, JSON_skip_proof));
      Mixed_Empty_Preserved (Raw, Raw_Field (Raw, L, JSON_pragma_assume), Text, Field_Spec (Text, R, JSON_pragma_assume));
      Mixed_Empty_Preserved (Raw, Raw_Field (Raw, L, JSON_warn_error), Text, Field_Spec (Text, R, JSON_warn_error));
      Observe_Preserved_List
        (Raw, Raw_Field (Raw, L, JSON_warn_error), LE, Text, Field_Spec (Text, R, JSON_warn_error), RE, False, True, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      Mixed_List_Congruence
        (Raw, Raw_Field (Raw, L, JSON_warn_error), LE, Text, Field_Spec (Text, R, JSON_warn_error), RE, Main_Advisories, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      Mixed_Map (Raw, LE, LE, Text, RE, RE, Kind, False, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      Mixed_Map (Raw, Raw_Field (Raw, L, JSON_spark), LE, Text, Field_Spec (Text, R, JSON_spark), RE, Kind, True, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      Observe_Flow_List (Raw, L, LE, Text, R, RE, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      Observe_Proof_List (Raw, L, LE, Text, R, RE, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      Mixed_Empty_Observed (Raw, Raw_Field (Raw, L, JSON_flow), LE, Text, Field_Spec (Text, R, JSON_flow), RE, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      Mixed_Empty_Observed (Raw, Raw_Field (Raw, L, JSON_proof), LE, Text, Field_Spec (Text, R, JSON_proof), RE, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      Mixed_Required_Effects (Raw, Raw_Field (Raw, L, JSON_flow), LE,
                              Text, Field_Spec (Text, R, JSON_flow), RE,
                              Source, Functions, Procedures, Context);
      for Check in Main_Dependency_Check loop
         Mixed_Dependencies (Raw, Raw_Field (Raw, L, JSON_assumptions), LE,
           Text, Field_Spec (Text, R, JSON_assumptions), RE,
           Source, Functions, Procedures, Context, Kind, Check,
           (Actions => Required_Effects_Spec (Text, Field_Spec (Text, R, JSON_flow), RE, Source, Functions, Procedures, Context),
              Main_Safety => not Empty_Array_Spec (Text, Field_Spec (Text, R, JSON_proof)),
              Main_Effects => Empty_Array_Spec (Text, Field_Spec (Text, R, JSON_flow))));
         pragma Loop_Invariant (for all Seen in Main_Dependency_Check'First .. Check =>
           Raw_Dependencies_Spec (Raw, Raw_Field (Raw, L, JSON_assumptions), LE,
             Source, Functions, Procedures, Context, Kind, Seen,
             (Actions => Raw_Required_Effects_Spec (Raw, Raw_Field (Raw, L, JSON_flow), LE, Source, Functions, Procedures, Context),
              Main_Safety => not Raw_Empty_Array (Raw, Raw_Field (Raw, L, JSON_proof)),
              Main_Effects => Raw_Empty_Array (Raw, Raw_Field (Raw, L, JSON_flow)))) =
           Dependencies_Spec (Text, Field_Spec (Text, R, JSON_assumptions), RE,
             Source, Functions, Procedures, Context, Kind, Seen,
             (Actions => Required_Effects_Spec (Text, Field_Spec (Text, R, JSON_flow), RE, Source, Functions, Procedures, Context),
              Main_Safety => not Empty_Array_Spec (Text, Field_Spec (Text, R, JSON_proof)),
              Main_Effects => Empty_Array_Spec (Text, Field_Spec (Text, R, JSON_flow)))));
      end loop;
      Mixed_Termination_Witnesses
        (Raw, Raw_Field (Raw, L, JSON_flow), LE,
         Text, Field_Spec (Text, R, JSON_flow), RE, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      Mixed_List_Congruence (Raw, Raw_Field (Raw, L, JSON_flow), LE,
                             Text, Field_Spec (Text, R, JSON_flow), RE, Request_Witness,
                             Source, Functions, Procedures, Context);
      Mixed_List_Congruence (Raw, Raw_Field (Raw, L, JSON_flow), LE,
                             Text, Field_Spec (Text, R, JSON_flow), RE, Candidate_Witness,
                             Source, Functions, Procedures, Context);
      Mixed_Initialization_Witnesses
        (Raw, Raw_Field (Raw, L, JSON_flow), LE,
         Text, Field_Spec (Text, R, JSON_flow), RE, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      Mixed_Worker_Witnesses (Raw, Raw_Field (Raw, L, JSON_proof), LE,
                              Text, Field_Spec (Text, R, JSON_proof), RE,
                              Source, Functions, Procedures, Context);
      Mixed_List_Congruence (Raw, Raw_Field (Raw, L, JSON_proof), LE,
                             Text, Field_Spec (Text, R, JSON_proof), RE, Ceiling_Witness,
                             Source, Functions, Procedures, Context);
      for I in Reader_Flow_Witness loop
         Mixed_List_Congruence
           (Raw, Raw_Field (Raw, L, JSON_flow), LE, Text, Field_Spec (Text, R, JSON_flow), RE,
            I, Source, Functions, Procedures, Context);
         pragma Loop_Invariant (for all J in Reader_Flow_Witness'First .. I =>
           Raw_List_Spec (Raw, Raw_Field (Raw, L, JSON_flow), LE, J, Source, Functions, Procedures, Context) =
           List_Spec (Text, Field_Spec (Text, R, JSON_flow), RE, J, Source, Functions, Procedures, Context));
      end loop;
      for I in Reader_Proof_Witness loop
         Mixed_List_Congruence
           (Raw, Raw_Field (Raw, L, JSON_proof), LE, Text, Field_Spec (Text, R, JSON_proof), RE,
            I, Source, Functions, Procedures, Context);
         pragma Loop_Invariant (for all J in Reader_Proof_Witness'First .. I =>
           Raw_List_Spec (Raw, Raw_Field (Raw, L, JSON_proof), LE, J, Source, Functions, Procedures, Context) =
           List_Spec (Text, Field_Spec (Text, R, JSON_proof), RE, J, Source, Functions, Procedures, Context));
      end loop;
      Mixed_List_Congruence (Raw, Raw_Field (Raw, L, JSON_flow), LE,
                             Text, Field_Spec (Text, R, JSON_flow), RE, Flow_Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      Mixed_List_Congruence (Raw, Raw_Field (Raw, L, JSON_proof), LE,
                             Text, Field_Spec (Text, R, JSON_proof), RE,
                             (if Kind in Application_Audit then Main_Checks elsif Kind = Reader_Body then Reader_Proof else Checks), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      Mixed_List_Congruence (Raw, Raw_Field (Raw, L, JSON_proof), LE,
                             Text, Field_Spec (Text, R, JSON_proof), RE,
                             (if Kind = IO_Body then Postconditions else Argument_Postconditions), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      Mixed_List_Congruence (Raw, Raw_Field (Raw, L, JSON_proof), LE,
                             Text, Field_Spec (Text, R, JSON_proof), RE, Put_Postconditions, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
   end Mixed_Object;

   procedure Mixed_Report
     (Raw : Raw_Bytes.Sequence; Text : String; Kind : Audit_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Projection_Observations.Audit_Projection_Observations (Raw, Raw_Scan.From_String (Text)),
       Post => Raw_Report_Policy (Raw, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) = Report_Policy (Text, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
   is
      --  Reuse Mixed_Object's exact policy equality at the report boundary.
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Raw_Object_Policy);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Object_Policy);
      use type Raw_Bytes.Sequence;
      Start : constant Offset := Space_End (Text, 1);
      Last : constant Offset := Value_Spec (Text, Start);
      Raw_Start : constant Raw_Scan.Offset := Raw_Scan.Space_End (Raw, 1);
      Raw_Last : constant Raw_Scan.Offset := Raw_Scan.Value_Spec (Raw, Raw_Start);
   begin
      Space_End_Observation (Text, 1);
      Value_Spec_Observation (Text, Start);
      if Last /= 0 then Space_End_Observation (Text, Last + 1); end if;
      if Raw = Raw_Scan.From_String (Text) then
         if Last /= 0 and then Space_End (Text, Last + 1) = Text'Length + 1 then
            Identity_Field (Text, (Start, Last));
            Mixed_Object (Raw, (Raw_Start, Raw_Last), Text, (Start, Last), Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
         end if;
      else
         Mixed_Object (Raw, (Raw_Start, Raw_Last), Text, (Start, Last), Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      end if;
   end Mixed_Report;

   function Runtime_Report_Policy (Report : String; Kind : Report_Kind)
     return Boolean is
     (Report'Length <= Max_Runtime_Report_Length
      and then Report_Policy (Report, Audit_Of (Kind), Atom_Empty, Empty_Functions, Empty_Procedures, Context => Empty_Context));

   function Application_Report_Policy
     (Report : String; Kind : Application_Kind := Argument_Output;
      Source : String := ""; Functions : Function_Metadata := Empty_Functions;
      Procedures : Procedure_Metadata := Empty_Procedures; Context : Application_Context := Empty_Context) return Boolean is
     ((if Context.With_Input then
          Input_Context (Kind, Functions, Procedures, Context) and then
          (for some View in Input_Audit =>
             Report_Policy (Report, View, Source, Functions, Procedures, Context))
       else Report_Policy (Report, Audit_Of (Kind, False), Source, Functions, Procedures, Context)
      or else Report_Policy (Report, Audit_Of (Kind, True), Source, Functions, Procedures, Context)));

   procedure Application_Projection_Correspondence
     (Original : Raw_Bytes.Sequence; Projected : String; Kind : Application_Kind := Argument_Output;
      Source : String := ""; Functions : Function_Metadata := Empty_Functions;
      Procedures : Procedure_Metadata := Empty_Procedures; Context : Application_Context := Empty_Context)
   is
      --  Mixed_Report already proves equality for each retained view.
      --  Keep these predicates abstract while lifting that equality over Main.
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Raw_Report_Policy);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Report_Policy);
   begin
      if Context.With_Input then
         for View in Input_Audit loop
            Mixed_Report (Original, Projected, View, Source, Functions, Procedures, Context);
            pragma Loop_Invariant (for all Done in Input_Audit'First .. View =>
              Raw_Report_Policy (Original, Done, Source, Functions, Procedures, Context) =
              Report_Policy (Projected, Done, Source, Functions, Procedures, Context));
         end loop;
      else
         Mixed_Report (Original, Projected, Audit_Of (Kind, False), Source, Functions, Procedures, Context);
         Mixed_Report (Original, Projected, Audit_Of (Kind, True), Source, Functions, Procedures, Context);
      end if;
   end Application_Projection_Correspondence;

   procedure Runtime_Projection_Correspondence
     (Original : Raw_Bytes.Sequence; Projected : String; Kind : Report_Kind)
   is
   begin
      Mixed_Report (Original, Projected, Audit_Of (Kind), Atom_Empty, Empty_Functions, Empty_Procedures, Context => Empty_Context);
   end Runtime_Projection_Correspondence;

   procedure Dependency_Checks_Agree
     (Text : String; Items, Entities : Span; Source : String;
      Functions : Function_Metadata; Procedures : Procedure_Metadata;
      Context : Application_Context; Kind : Audit_Kind; Required : Claim_Needs)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static =>
         (for all Check in Main_Dependency_Check =>
            (if Check_Required (Check, Kind, Context) then
               Dependencies_OK (Text, Items, Entities, Source, Functions, Procedures,
                                Context, Kind, Check, Required) = (Check = All_Links))) =
         (for all Check in Main_Dependency_Check =>
            (if Check_Required (Check, Kind, Context) then
               Dependencies_Spec (Text, Items, Entities, Source, Functions, Procedures,
                                  Context, Kind, Check, Required) = (Check = All_Links))))
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Dependencies_Spec);
   begin
      for Check in Main_Dependency_Check loop
         pragma Assert
           (Static => Dependencies_OK (Text, Items, Entities, Source, Functions, Procedures,
                                       Context, Kind, Check, Required) =
                      Dependencies_Spec (Text, Items, Entities, Source, Functions, Procedures,
                                         Context, Kind, Check, Required));
         pragma Loop_Invariant
           (Static => (for all Done in Main_Dependency_Check'First .. Check =>
              Dependencies_OK (Text, Items, Entities, Source, Functions, Procedures,
                               Context, Kind, Done, Required) =
              Dependencies_Spec (Text, Items, Entities, Source, Functions, Procedures,
                                 Context, Kind, Done, Required)));
      end loop;
   end Dependency_Checks_Agree;

   procedure Indexed_Witnesses_Agree
     (Text : String; Items, Entities : Span; Source : String;
      Functions : Function_Metadata; Procedures : Procedure_Metadata;
      Context : Application_Context; Base : List_Kind; Count : Natural)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length
         and then Count <= List_Kind'Last - Base,
       Post => (Static =>
         (for all I in 1 .. Count => List_OK
           (Text, Items, Entities, Base + I,
            Source, Functions, Procedures, Context)) =
         (for all I in 1 .. Count => List_Spec
           (Text, Items, Entities, Base + I,
            Source, Functions, Procedures, Context)))
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", List_Spec);
   begin
      for I in 1 .. Count loop
         pragma Assert
           (Static => List_OK (Text, Items, Entities, Base + I,
                               Source, Functions, Procedures, Context) =
                      List_Spec (Text, Items, Entities, Base + I,
                                 Source, Functions, Procedures, Context));
         pragma Loop_Invariant
           (Static => (for all J in 1 .. I =>
              List_OK (Text, Items, Entities, Base + J,
                       Source, Functions, Procedures, Context) =
              List_Spec (Text, Items, Entities, Base + J,
                         Source, Functions, Procedures, Context)));
      end loop;
   end Indexed_Witnesses_Agree;

   procedure Initialization_Witnesses_Agree
     (Text : String; Items, Entities : Span; Source : String;
      Functions : Function_Metadata; Procedures : Procedure_Metadata;
      Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static =>
         (for all I in 1 .. Procedures.Parameter_Count =>
            (if Required_Output (I, Procedures) then List_OK
              (Text, Items, Entities, Initialization_Witness_Base + I,
               Source, Functions, Procedures, Context))) =
         (for all I in 1 .. Procedures.Parameter_Count =>
            (if Required_Output (I, Procedures) then List_Spec
              (Text, Items, Entities, Initialization_Witness_Base + I,
               Source, Functions, Procedures, Context))))
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", List_Spec);
   begin
      for I in 1 .. Procedures.Parameter_Count loop
         pragma Assert
           (Static => List_OK (Text, Items, Entities, Initialization_Witness_Base + I,
                               Source, Functions, Procedures, Context) =
                      List_Spec (Text, Items, Entities, Initialization_Witness_Base + I,
                                 Source, Functions, Procedures, Context));
         pragma Loop_Invariant
           (Static => (for all J in 1 .. I =>
              List_OK (Text, Items, Entities, Initialization_Witness_Base + J,
                       Source, Functions, Procedures, Context) =
              List_Spec (Text, Items, Entities, Initialization_Witness_Base + J,
                         Source, Functions, Procedures, Context)));
      end loop;
   end Initialization_Witnesses_Agree;

   procedure Reader_Witnesses_Agree
     (Text : String; Items, Entities : Span; Source : String;
      Functions : Function_Metadata; Procedures : Procedure_Metadata;
      Context : Application_Context; First, Last : Reader_Witness)
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length,
       Post => (Static =>
         (for all I in First .. Last => List_OK
           (Text, Items, Entities, I, Source, Functions, Procedures, Context)) =
         (for all I in First .. Last => List_Spec
           (Text, Items, Entities, I, Source, Functions, Procedures, Context)))
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", List_Spec);
   begin
      for I in First .. Last loop
         pragma Assert
           (Static => List_OK (Text, Items, Entities, I, Source, Functions, Procedures, Context) =
                      List_Spec (Text, Items, Entities, I, Source, Functions, Procedures, Context));
         pragma Loop_Invariant
           (Static => (for all J in First .. I =>
              List_OK (Text, Items, Entities, J, Source, Functions, Procedures, Context) =
              List_Spec (Text, Items, Entities, J, Source, Functions, Procedures, Context)));
      end loop;
   end Reader_Witnesses_Agree;

   function Audit_Normalized_Report (Text : String; Kind : Audit_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Pre => Text'First = 1,
       Post => (Static => Audit_Normalized_Report'Result = Report_Policy (Text, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context))
   is
      --  This boundary uses these predicates through identical arguments in
      --  the executable guard and the declarative object policy. Their full
      --  quantified metadata definitions are proved in their owning unit.
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Application_Metadata.Valid);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Application_Metadata.Owned_Views_Match);
      --  Dependencies_OK returns the exact predicate used by Object_Policy.
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Dependencies_Spec);
      --  List_OK establishes List_Spec for each witness in Object_Policy.
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", List_Spec);
   begin
      if not Application_Metadata.Valid (Source, Context)
        or else not Application_Metadata.Owned_Views_Match (Context, Functions, Procedures)
        or else not Task_Reports.Valid (Source, Context, Functions, Procedures)
      then return False; end if;
      if Text'Length not in 1 .. Max_Report_Length then return False; end if;
      declare
         Start : Offset := 1;
         Last : Offset;
         Tail : Offset;
         Object, Entities : Span;
         Required : Claim_Needs;
         Accepted : Boolean;
      begin
         Skip_Space (Text, Start);
         Last := Value_End (Text, Start);
         if Last = 0 then return False; end if;
         Tail := Last + 1;
         Skip_Space (Text, Tail);
         if Tail /= Text'Length + 1 then return False; end if;
         Object := (Start, Last);
         Entities := Field (Text, Object, JSON_entities);
         Required := (Actions => Required_Effects (Text, Field (Text, Object, JSON_flow), Entities,
                                                 Source, Functions, Procedures, Context),
                      Main_Safety => not Empty_Array (Text, Field (Text, Object, JSON_proof)),
                      Main_Effects => Empty_Array (Text, Field (Text, Object, JSON_flow)));
         Dependency_Checks_Agree (Text, Field (Text, Object, JSON_assumptions), Entities,
                                  Source, Functions, Procedures, Context, Kind, Required);
         Indexed_Witnesses_Agree
           (Text, Field (Text, Object, JSON_proof), Entities, Source, Functions, Procedures,
            Context, Ceiling_Witness, Worker_Witness_Count (Context));
         Indexed_Witnesses_Agree
           (Text, Field (Text, Object, JSON_flow), Entities, Source, Functions, Procedures,
            Context, Argument_Postconditions, Functions.Count);
         Initialization_Witnesses_Agree
           (Text, Field (Text, Object, JSON_flow), Entities, Source, Functions, Procedures, Context);
         Reader_Witnesses_Agree
           (Text, Field (Text, Object, JSON_flow), Entities, Source, Functions, Procedures,
            Context, Reader_Flow_Witness'First, Reader_Flow_Witness'Last);
         Reader_Witnesses_Agree
           (Text, Field (Text, Object, JSON_proof), Entities, Source, Functions, Procedures,
            Context, Reader_Proof_Witness'First, Reader_Proof_Witness'Last);
         Accepted := String_Equal (Text, Field (Text, Object, JSON_progress), Atom_PROGRESS_PROOF)
           and then String_Equal (Text, Field (Text, Object, JSON_stop_reason), Atom_STOP_REASON_NONE)
           and then Empty_Array (Text, Field (Text, Object, JSON_skip_flow_proof))
           and then Empty_Array (Text, Field (Text, Object, JSON_skip_proof))
           and then Empty_Array (Text, Field (Text, Object, JSON_pragma_assume))
           and then (if Kind in Application_Audit and then not Context.With_Input then
             List_OK (Text, Field (Text, Object, JSON_warn_error), Entities, Main_Advisories, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
             else Empty_Array (Text, Field (Text, Object, JSON_warn_error)))
           and then Entities_OK (Text, Entities, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
           and then Coverage_OK (Text, Field (Text, Object, JSON_spark), Entities, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
           and then List_OK (Text, Field (Text, Object, JSON_flow), Entities,
             Flow_List (Kind), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
           and then List_OK (Text, Field (Text, Object, JSON_proof), Entities,
                             (if Kind in Application_Audit then Main_Checks elsif Kind = Reader_Body then Reader_Proof else Checks), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
           and then (if Kind in Application_Audit then
          (if Application_Metadata.Owns_Package (Context) and then Task_Reports.Scalar (Context) then
             List_OK (Text, Field (Text, Object, JSON_flow), Entities, Request_Witness,
               Source, Functions, Procedures, Context) and then
             List_OK (Text, Field (Text, Object, JSON_flow), Entities, Candidate_Witness,
               Source, Functions, Procedures, Context)) and then
          (for all I in 1 .. Worker_Witness_Count (Context) => List_OK
            (Text, Field (Text, Object, JSON_proof), Entities, Ceiling_Witness + I,
             Source, Functions, Procedures, Context)) and then
          (if Context.Ceiling = Application_Metadata.Required then List_OK
            (Text, Field (Text, Object, JSON_proof), Entities, Ceiling_Witness, Source, Functions, Procedures, Context)) and then
          (for all I in 1 .. Functions.Count => List_OK
            (Text, Field (Text, Object, JSON_flow), Entities, Argument_Postconditions + I, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)) and then
          (for all I in 1 .. Procedures.Parameter_Count =>
             (if Required_Output (I, Procedures) then List_OK
               (Text, Field (Text, Object, JSON_flow), Entities, Initialization_Witness_Base + I,
                Source => Source, Functions => Functions, Procedures => Procedures, Context => Context))))
        and then (for all Check in Main_Dependency_Check =>
          (if Check_Required (Check, Kind, Context) then
            Dependencies_OK (Text, Field (Text, Object, JSON_assumptions), Entities,
              Source, Functions, Procedures, Context, Kind, Check, Required) = (Check = All_Links)))
           and then (if Kind = Input_Libc_Interface then
            Empty_Array (Text, Field (Text, Object, JSON_flow))
            and then Empty_Array (Text, Field (Text, Object, JSON_proof))
          elsif Kind = Reader_Body then
            (for all I in Reader_Flow_Witness => List_OK
              (Text, Field (Text, Object, JSON_flow), Entities, I, Source, Functions, Procedures, Context))
            and then (for all I in Reader_Proof_Witness => List_OK
              (Text, Field (Text, Object, JSON_proof), Entities, I, Source, Functions, Procedures, Context))
          else Kind in Libc_Interface | Argv_Interface | Application_Audit or else
             (not Empty_Array (Text, Field (Text, Object, JSON_flow))
              and then not Empty_Array (Text, Field (Text, Object, JSON_proof))
              and then List_OK (Text, Field (Text, Object, JSON_proof), Entities,
                (if Kind = IO_Body then Postconditions else Argument_Postconditions), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
              and then (if Kind = IO_Body then List_OK
                (Text, Field (Text, Object, JSON_proof), Entities, Put_Postconditions, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context))));
         --  Establish the object result on the parsed text before the
         --  enclosing report policy rebases that text to its one-based copy.
         pragma Assert
           (Static => Accepted = Object_Policy
              (Text, Object, Kind, Source, Functions, Procedures, Context));
         return Accepted;
      end;
   end Audit_Normalized_Report;

   procedure Report_Rebase_Policy
     (Report : String; Kind : Audit_Kind; Source : String;
      Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
     with Ghost => Static, Global => null,
       Pre => Report'Length in 1 .. Max_Report_Length,
       Post =>
         (declare Text : constant String (1 .. Report'Length) := Report;
          begin Report_Policy (Report, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context) =
            Report_Policy (Text, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context))
   is
   begin
      null;
   end Report_Rebase_Policy;

   --  Keep the uncommon rebasing copy in its own call frame. The driver and
   --  runtime-evidence reader already supply slices starting at one.
   function Audit_Rebased_Report (Report : String; Kind : Audit_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Pre => Report'Length in 1 .. Max_Report_Length,
       Post => (Static => Audit_Rebased_Report'Result = Report_Policy (Report, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context))
   is
      Text : constant String (1 .. Report'Length) := Report;
   begin
      Report_Rebase_Policy (Report, Kind, Source, Functions, Procedures, Context => Context);
      return Audit_Normalized_Report (Text, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
   end Audit_Rebased_Report;

   function Audit_Report (Report : String; Kind : Audit_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context) return Boolean
     with Post => (Static => Audit_Report'Result = Report_Policy (Report, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context))
   is
   begin
      if Report'Length not in 1 .. Max_Report_Length then return False; end if;
      if Report'First = 1 then
         return Audit_Normalized_Report (Report, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      else
         return Audit_Rebased_Report (Report, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context);
      end if;
   end Audit_Report;

   function Complete_Runtime_Proof
     (Report : String; Kind : Report_Kind) return Boolean is
   begin
      return Report'Length <= Max_Runtime_Report_Length and then Audit_Report (Report, Audit_Of (Kind), Atom_Empty, Empty_Functions, Empty_Procedures, Context => Empty_Context);
   end Complete_Runtime_Proof;
   function Complete_Application_Proof
     (Report : String; Kind : Application_Kind := Argument_Output;
      Source : String := ""; Functions : Function_Metadata := Empty_Functions;
      Procedures : Procedure_Metadata := Empty_Procedures; Context : Application_Context := Empty_Context) return Boolean is
      --  Audit_Report establishes Report_Policy for each retained view.
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Report_Policy);
   begin
      return (if Context.With_Input then
          Input_Context (Kind, Functions, Procedures, Context) and then
          (for some View in Input_Audit =>
             Audit_Report (Report, View, Source, Functions, Procedures, Context))
       else Audit_Report (Report, Audit_Of (Kind, False), Source, Functions, Procedures, Context)
        or else Audit_Report (Report, Audit_Of (Kind, True), Source, Functions, Procedures, Context));
   end Complete_Application_Proof;
end Silver_Library_Reports;
