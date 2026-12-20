with Interfaces.C;
with System;
with Silver_Libc;
with Silver_Report_Projection;
with Silver_Report_Projection_Types;

package body Silver_Proof_Outcomes with SPARK_Mode => On is
   use type Interfaces.C.int;
   use type System.Address;
   use Silver_Libc;
   use Silver_Report_Projection_Types;
   package JSON renames Silver_Report_Projection;

   --  Follow the raw token stream, before the success audit's projection
   --  replaces check_tree. Keep one frame per JSON container, with no
   --  report length counter. Unrelated members cannot name a prover goal.
   type Role is
     (Ignored, Report, Checks, Check_Row, Goals, Goal, Solvers, Attempt,
      Transformations, Searches, Search, CE_Solvers, CE_Attempt,
      Flows, Flow_Row, Warnings, Warning_Row, Exclusions, Unproved_Info,
      Entities, Entity, Locations, Location, Coverage, Dependencies);
   type Field is
     (Unknown, Proof, Flow, Warn_Error, Skip_Proof, Skip_Flow, Assumptions, Claims,
      Progress, Stop_Reason, Severity, Tree, Proof_Attempts, Children,
      Premises, CVC5, Z3, Alt_Ergo, Trivial, CVC5_CE, Answer, Steps, Duration,
      Origin, Check_Origin, Rule, Method, Unproved_Status, Verdict, Entity_Map, Source_Locations, Spark);
   type Field_Set is array (Field) of Boolean;
   type Frame_Data is record
      Kind : Role := Ignored;
      Key : Field := Unknown;
      Seen : Field_Set := (others => False);
      Nonempty, Invalid, Synthetic : Boolean := False;
      Info, Unresolved, Has_Goal, Has_Verdict, Claims_Failure : Boolean := False;
      Local_Source, Has_All, Has_Spec : Boolean := False;
      Votes : Attempts;
   end record;
   type Path is array (Depth_Range) of Frame_Data;

   --  Match only exact producer spellings. A long token cannot alias
   --  its prefix. Escapes remain encoded, including the LF in two labels.
   --  Fits each selected file stem (at most 64 bytes) and extension.
   subtype Word is String (1 .. 68);
   type Token is record
      Bytes : Word := (others => ' ');
      Last : Natural range 0 .. Word'Length := 0;
      Long : Boolean := False;
   end record;

   function Identify (Kind : Role; Key : String) return Field is
     (case Kind is
         when Report =>
           (if Key = "entities" then Entity_Map
            elsif Key = "spark" then Spark
            elsif Key = "proof" then Proof
            elsif Key = "flow" then Flow
            elsif Key = "warn_error" then Warn_Error
            elsif Key = "skip_proof" then Skip_Proof
            elsif Key = "skip_flow_proof" then Skip_Flow
            elsif Key = "pragma_assume" then Assumptions
            elsif Key = "assumptions" then Claims
            elsif Key = "progress" then Progress
            elsif Key = "stop_reason" then Stop_Reason
            else Unknown),
         when Entity => (if Key = "sloc" then Source_Locations else Unknown),
         when Location => (if Key = "file" then Origin else Unknown),
         when Unproved_Info => (if Key = "status" then Verdict else Unknown),
         when Check_Row | Warning_Row | Flow_Row =>
           (if Key = "severity" then Severity
            elsif Kind = Check_Row and then Key = "check_tree" then Tree
            elsif Kind = Check_Row and then Key = "check_file" then Check_Origin
            elsif Kind = Check_Row and then Key = "how_proved" then Method
            elsif Kind = Check_Row and then Key = "unproved_status" then Unproved_Status
            elsif Kind /= Warning_Row and then Key = "file" then Origin
            elsif Kind /= Warning_Row and then Key = "rule" then Rule
            else Unknown),
         when Goal | Search =>
           (if Key = "proof_attempts" then Proof_Attempts
            elsif Key = "transformations" then Children
            else Unknown),
         when Transformations =>
           (if Key = "introduce_premises" then Premises else Unknown),
         when Solvers | CE_Solvers =>
           (if Key = "CVC5_CE" then CVC5_CE
            elsif Key = "CVC5" then CVC5
            elsif Key = "Z3" then Z3
            elsif Key = "altergo" then Alt_Ergo
            elsif Key = "Trivial" then Trivial
            else Unknown),
         when Attempt | CE_Attempt =>
           (if Key = "result" then Answer
            elsif Key = "steps" then Steps
            elsif Key = "time" then Duration
            else Unknown),
         when others => Unknown);

   function Nested (Parent : Frame_Data) return Role is
     (case Parent.Kind is
         when Entities => Entity,
         when Locations => Location,
         when Checks => Check_Row,
         when Flows => Flow_Row,
         when Warnings => Warning_Row,
         when Goals => Goal,
         when Searches => Search,
         when others =>
           (case Parent.Key is
               when Entity_Map => Entities,
               when Source_Locations => Locations,
               when Spark => Coverage,
               when Claims => Dependencies,
               when Unproved_Status => Unproved_Info,
               when Proof => Checks,
               when Flow => Flows,
               when Warn_Error => Warnings,
               when Skip_Proof | Skip_Flow | Assumptions => Exclusions,
               when Tree => Goals,
               when Children => Transformations,
               when Premises => Searches,
               when Proof_Attempts =>
                 (if Parent.Kind = Search then CE_Solvers else Solvers),
               when CVC5_CE => CE_Attempt,
               when CVC5 .. Trivial =>
                 (if Parent.Kind = CE_Solvers then CE_Attempt else Attempt),
               when others => Ignored));

   procedure Observe_Key (F : in out Frame_Data; Name : String; Result : in out Summary)
     with Post => Result.Readable = Result.Readable'Old
       and then Result.Complete = Result.Complete'Old
   is
      Key : constant Field := Identify (F.Kind, Name);
   begin
      F.Key := Key;
      if Key = Unknown then
         if F.Kind in Check_Row | Flow_Row and then
           Name in "suppressed" | "justification" | "justified" | "annot_kind" | "justif_msg"
         then
            Result.Unproved := True;
         end if;
         if F.Kind in Goal | Search | Transformations | Solvers | CE_Solvers | Attempt | CE_Attempt
           or else (F.Kind /= Ignored and then (for some C of Name => C = '\'))
         then
            Result.Malformed := True;
            F.Invalid := True;
         end if;
      else
         if F.Seen (Key) then
            Result.Malformed := True;
            F.Invalid := True;
         end if;
         if F.Kind = CE_Solvers and then Key /= CVC5_CE then
            Result.Malformed := True;
         end if;
         F.Seen (Key) := True;
      end if;
   end Observe_Key;

   procedure Observe_Text
     (F : in out Frame_Data; Text, Body_Name, Spec_Name : String; Result : in out Summary)
     with Post => Result.Readable = Result.Readable'Old
       and then Result.Complete = Result.Complete'Old
   is
   begin
      if F.Kind = Coverage then
         if Text = "all" then
            F.Has_All := True;
         elsif Text = "spec" and then Body_Name'Length = 0 then
            F.Has_Spec := True;
         else
            Result.Missing := True;
         end if;
      end if;
      case F.Key is
         when Progress =>
            if Text /= "PROGRESS_PROOF" then Result.Missing := True; end if;
         when Stop_Reason =>
            if Text /= "STOP_REASON_NONE" then Result.Missing := True; end if;
         when Origin | Check_Origin =>
            if Text'Length > 0 and then (Text = Body_Name or else Text = Spec_Name) then
               F.Local_Source := True;
            elsif F.Kind /= Location then
               Result.Foreign_Row := True;
            end if;
         when Rule =>
            if Text'Length = 0 then Result.Malformed := True; end if;
         when Method =>
            if Text /= "prover" then Result.Conflict := True; end if;
         when Verdict =>
            F.Has_Verdict := True;
            F.Claims_Failure := Text /= "unknown";
            if Text'Length = 0 then Result.Malformed := True; end if;
         when Severity =>
            F.Info := Text = "info";
            if Text not in "info" | "low" | "medium" | "high" | "warning" | "error" then
               Result.Malformed := True;
            end if;
            --  A warning can be an advisory, including one permitted by
            --  the success policy. Keep it in the raw report for review.
            if (F.Kind = Flow_Row and then Text not in "info" | "warning")
              or else (F.Kind = Warning_Row and then Text = "error")
            then
               Result.Unproved := True;
            end if;
         when Answer =>
            if F.Kind = CE_Attempt then
               Result.Counterexample_Search := True;
            elsif Text = "Valid" then
               F.Votes.Valid := True;
            elsif Text = "Timeout" then
               F.Votes.Timeout := True;
            elsif Text = "Step limit\nexceeded" then
               F.Votes.Step_Limit := True;
            elsif Text = "Out of\nmemory" then
               F.Votes.Memory_Limit := True;
            else
               F.Votes.Other := True;
            end if;
         when others => null;
      end case;
   end Observe_Text;

   procedure Finish
     (F : Frame_Data; Parent : in out Frame_Data; Imports : Boolean;
      Result : in out Summary)
     with Post => Result.Readable = Result.Readable'Old
       and then Result.Complete = Result.Complete'Old
   is
   begin
      case F.Kind is
         when Report =>
            if not F.Seen (Entity_Map) or else not F.Seen (Spark) or else not F.Seen (Claims)
              or else not F.Seen (Proof) or else not F.Seen (Flow)
              or else not F.Seen (Progress) or else not F.Seen (Stop_Reason)
              or else not F.Seen (Skip_Proof) or else not F.Seen (Skip_Flow)
              or else not F.Seen (Assumptions) or else not F.Seen (Warn_Error)
            then
               Result.Missing := True;
            end if;
         when Location | Locations | Entity =>
            --  A runtime report can mention imported declarations too.
            Parent.Local_Source := Parent.Local_Source or else F.Local_Source;
            if (F.Kind = Location and then not F.Seen (Origin))
              or else (F.Kind = Locations and then not F.Nonempty)
              or else (F.Kind = Entity and then not F.Seen (Source_Locations))
            then
               Result.Missing := True;
            end if;
         when Entities =>
            if not F.Nonempty then
               Result.Missing := True;
            elsif not F.Local_Source then
               Result.Foreign_Row := True;
            end if;
         when Coverage =>
            --  An imported declaration needs its spec and an analyzed
            --  package. The success audit checks each exact entity.
            if not F.Has_All or else (Imports and then not F.Has_Spec) then
               Result.Missing := True;
            end if;
         when Check_Row | Flow_Row | Warning_Row =>
            if not F.Seen (Severity) or else
              (F.Kind /= Warning_Row and then (not F.Seen (Origin) or else not F.Seen (Rule)))
            then
               Result.Missing := True;
            end if;
            if F.Kind = Check_Row then
               if not F.Seen (Tree) or else not F.Seen (Check_Origin)
                 or else not F.Seen (Method) or else not F.Has_Verdict
               then
                  Result.Missing := True;
               end if;
               --  The producer summarizes one unresolved goal and may
               --  include CE time. It cannot classify other goals.
               if F.Has_Goal and then F.Seen (Severity) and then
                 (F.Info = F.Unresolved or else (F.Claims_Failure and then F.Info))
               then
                  Result.Conflict := True;
               end if;
            end if;
         when Unproved_Info =>
            Parent.Has_Verdict := F.Has_Verdict;
            Parent.Claims_Failure := F.Claims_Failure;
         when Goals =>
            if not F.Nonempty then Result.Missing := True; end if;
            Parent.Has_Goal := Parent.Has_Goal or else F.Has_Goal;
            Parent.Unresolved := Parent.Unresolved or else F.Unresolved;
         when Searches =>
            Result.Counterexample_Search := True;
         when Goal | Search =>
            if not F.Seen (Proof_Attempts) or else not F.Seen (Children) then
               Result.Missing := True;
            end if;
            if F.Kind = Goal then
               declare
                  Votes : Attempts := F.Votes;
               begin
                  if F.Invalid then Votes.Valid := False; end if;
                  Parent.Has_Goal := True;
                  Parent.Unresolved := Parent.Unresolved or else not Votes.Valid;
                  Result := Include_Goal (Result, Votes);
               end;
            end if;
         when Attempt | CE_Attempt =>
            if not F.Seen (Answer) or else not F.Seen (Steps) or else not F.Seen (Duration) then
               Result.Missing := True;
            elsif F.Synthetic and then not F.Votes.Valid then
               Result.Malformed := True;
            elsif F.Kind = Attempt and then not F.Invalid then
               Parent.Votes := Combine (Parent.Votes, F.Votes);
            end if;
         when Solvers =>
            Parent.Invalid := Parent.Invalid or else F.Invalid;
            Parent.Votes := Combine (Parent.Votes, F.Votes);
         when others => null;
      end case;
   end Finish;

   --  Validate the expected JSON value kind before interpreting its
   --  contents. The projection state independently checks JSON syntax.
   procedure Start
     (Stack : in out Path; Depth : Depth_Range; Item : Character;
      Result : in out Summary)
     with Post => Result.Readable = Result.Readable'Old
       and then Result.Complete = Result.Complete'Old
   is
      F : Frame_Data renames Stack (Depth);
      Child : constant Role := (if Depth = 0 then Report else Nested (F));
      Shape_OK : constant Boolean :=
        (if Child in Checks | Flows | Warnings | Goals | Searches | Exclusions | Locations | Dependencies then
            Item = '['
         elsif Child /= Ignored then Item = '{'
         elsif F.Key in Answer | Severity | Progress | Stop_Reason | Origin | Check_Origin | Rule | Method | Verdict
           or else F.Kind = Coverage then Item = '"'
         elsif F.Key = Steps and then F.Synthetic then Item = '2'
         elsif F.Key = Duration and then F.Synthetic then Item = '0'
         elsif F.Key in Steps | Duration then Item in '0' .. '9'
         else True);
   begin
      F.Nonempty := True;
      if F.Kind = Exclusions then Result.Unproved := True; end if;
      if not Shape_OK then
         Result.Malformed := True;
         F.Invalid := True;
      end if;
      if Item in '{' | '[' and then Depth < Max_Depth then
         Stack (Depth + 1) :=
           (Kind => (if Shape_OK then Child else Ignored),
            Synthetic => F.Key = Trivial, others => <>);
      end if;
   end Start;

   procedure Observe
     (Before, After : State; Item : Character; Stack : in out Path;
      Current : in out Token; Body_Name, Spec_Name : String; Result : in out Summary)
     with Post => Result.Readable = Result.Readable'Old
       and then Result.Complete = Result.Complete'Old
   is
      D : constant Depth_Range := Before.Depth;
   begin
      if After.Failed then
         Result.Malformed := True;
      elsif Before.Mode in In_String | After_Escape | Unicode_Escape then
         if Before.Mode = In_String and then Item = '"' then
            declare
               Text : constant String :=
                 (if Current.Long then "" else Current.Bytes (1 .. Current.Last));
            begin
               if Before.String_Is_Key then
                  Observe_Key (Stack (D), Text, Result);
               else
                  Observe_Text (Stack (D), Text, Body_Name, Spec_Name, Result);
               end if;
            end;
         elsif Current.Last < Word'Length then
            Current.Last := Current.Last + 1;
            Current.Bytes (Current.Last) := Item;
         else
            Current.Long := True;
         end if;
      elsif Before.Mode = In_Number and then After.Mode = In_Number and then
        (Stack (D).Synthetic or else (Stack (D).Key = Steps and then Item not in '0' .. '9'))
      then
         Stack (D).Invalid := True;
         Result.Malformed := True;
      elsif D > 0 and then After.Depth < D then
         --  A closing delimiter can also terminate a number.
         declare
            Closed : constant Frame_Data := Stack (D);
         begin
            Finish (Closed, Stack (D - 1), Body_Name'Length = 0, Result);
         end;
      elsif Before.Mode = Between_Tokens then
         if Item = '"' then Current := (others => <>); end if;
         if Item not in ' ' | Character'Val (9) | Character'Val (10) | Character'Val (13)
           and then (D = 0 or else Before.Stack (D).Position in Object_Value | First_Item | Next_Item)
         then
            Start (Stack, D, Item, Result);
         end if;
      end if;
   end Observe;

   procedure Inspect (Name, Body_Name, Spec_Name : String; Result : out Summary) is
      File : System.Address;
      Item, Status : Interfaces.C.int;
      Parser : State := JSON.Initial_State;
      Stack : Path := (others => <>);
      Current : Token;
   begin
      Result := (others => <>);
      File := C_Open (Interfaces.C.To_C (Name), Interfaces.C.To_C ("rb"));
      if File = System.Null_Address then return; end if;
      Result.Readable := True;
      loop
         pragma Loop_Invariant (Result.Readable and then not Result.Complete);
         Item := C_Get (File);
         if Item = -1 then
            Status := C_Error (File);
            Result.Complete := Status = 0 and then JSON.Complete (Parser);
            --  A truncated prefix alone does not establish bad syntax.
            exit;
         elsif Item not in 0 .. 255 then
            exit;
         end if;
         declare
            C : constant Character := Character'Val (Item);
            Next : constant State := JSON.Advance (Parser, C).Following;
         begin
            Observe (Parser, Next, C, Stack, Current, Body_Name, Spec_Name, Result);
            Parser := Next;
            exit when Parser.Failed;
         end;
      end loop;
      Status := C_Close (File);
      Result.Complete := Result.Complete and then Status = 0;
   end Inspect;
end Silver_Proof_Outcomes;
