module

public import Silver.StaticTaskBoundSyntax
public import Silver.PeriodicPolicy
public import Silver.TaskReportsSpecSource
public import Silver.TaskReportsBodySource
public import Silver.ApplicationPolicyBodySource
public meta import Silver.StaticTaskPolicyPieces
public meta import Silver.ProtectedToolLiterals
public meta import Silver.CertificateWitness
import all Init.Data.Repr

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Policy

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def Rule.render : Rule → List Char
  | .ceiling => driver_chars% "Ceiling"
  | .nontermination => driver_chars% "Nontermination"

def Witness.render (w : Witness) : List Char :=
  driver_chars% r###"   function Time_Slot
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
        "### ++ (toString w.stride).toList ++
  driver_chars% r###" * Context.Workers.Count + (if Periodic (Context) then 5 else 0)
      else 0)
     with Post => Worker_Witness_Count'Result <= 9;

   --  Main_Checks validates both coordinates, owner, rule and status.
   --  The list scan separately requires exactly one witness per slot.
   function Worker_Proof
     (Kind : Worker_Witness; Name : Entity_Kind; Ceiling, Nontermination : Boolean;
      Line, Column : Coordinate; Source : String; Context : Application_Context) return Boolean is
     (if Periodic (Context) and then Kind > Ceiling_Witness + "### ++ (toString w.stride).toList ++
  driver_chars% r###" * Context.Workers.Count then
        Time_Owner (Name, Context) and then not Ceiling and then not Nontermination
        and then Time_Slot (Source, Context, Line, Column) = Kind - Ceiling_Witness - "### ++ (toString w.stride).toList ++
  driver_chars% r###" * Context.Workers.Count
      else Kind <= Ceiling_Witness + 4 and then Name = Protected_Entity + (Kind - Ceiling_Witness + 1) / "### ++ (toString w.stride).toList ++
  driver_chars% r###"
        and then (if (Kind - Ceiling_Witness) mod "### ++ (toString w.stride).toList ++
  driver_chars% r###" = 1 then "### ++ w.odd.render ++ driver_chars% " else " ++ w.even.render ++
  driver_chars% r###"));"###

def siteCode : List Char :=
  driver_chars% r###"   function Application_Check_Site
     (Rule : Application_Check_Kind; Owner : Entity_Kind; At_Body, At_Spec, Exact_Ceiling,
      Exact_Nontermination, Exact_Range, Status_Unknown, Check_At_Body, Check_At_Spec : Boolean;
      Line, Column, Check_Line, Check_Column : Coordinate; Source : String; Functions : Function_Metadata;
      Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (if Rule = Unknown_Check then False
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
      elsif Rule = Task_Termination_Check then False"###

def recordCode : List Char :=
  driver_chars% r###"      if Kind in Worker_Witness then
         return Worker_Proof
           (Kind, Entity_Name (Text, Referenced_Entity
             (Text, Entities, Field (Text, Item, JSON_entity)), Source, Functions, Procedures, Context),
            String_Equal (Text, Field (Text, Item, JSON_rule), Atom_VC_Ceiling),
            String_Equal (Text, Field (Text, Item, JSON_rule), Atom_VC_Task_Termination),
           Coordinate_Value (Text, Field (Text, Item, JSON_line)),
           Coordinate_Value (Text, Field (Text, Item, JSON_col)), Source, Context);"###

def exactCode : List Char :=
  driver_chars% r###"            when Finished =>
               return Kind not in Postconditions | Put_Postconditions | Argument_Postconditions | Exact_Witness or else Found;
            when Present =>
               if Kind in Postconditions | Put_Postconditions | Argument_Postconditions | Exact_Witness then
                  if Record_OK (Text, M.Value, Entities, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope) then
                     if Kind in Exact_Witness and then Found then return False; end if;
                     Found := True;"###

namespace Dispatch

def Field.render : Field → List Char
  | .flow => driver_chars% "JSON_flow"
  | .proof => driver_chars% "JSON_proof"
  | .assumptions => driver_chars% "JSON_assumptions"

def CleanKind.render : CleanKind → List Char
  | .first => driver_chars% "First_Action_Clean"
  | .second => driver_chars% "Second_Action_Clean"

def ownerLabel : Owner → List Char
  | .unit => driver_chars% "Unit_Owner"
  | .singleton => driver_chars% "Singleton"
  | .action i => driver_chars% "Action_" ++ (toString i).toList
  | .worker i => driver_chars% "Worker_" ++ (toString i).toList
  | .other => driver_chars% "Other"

def ownerCode : List Char :=
  driver_chars% r###"   function Task_Owner (Name : Entity_Kind) return Task_Reports.Owner is
     (case Name is
        when Main_Entity => Task_Reports."### ++ ownerLabel Entity.main.owner ++
  driver_chars% r###",
        when Protected_Entity => Task_Reports."### ++ ownerLabel Entity.protectedObject.owner ++
  driver_chars% r###",
        when Procedure_Entity_Base + 1 => Task_Reports."### ++ ownerLabel Entity.procedureOne.owner ++
  driver_chars% r###",
        when Procedure_Entity_Base + 2 => Task_Reports."### ++ ownerLabel Entity.procedureTwo.owner ++
  driver_chars% r###",
        when Protected_Entity + 1 => Task_Reports."### ++ ownerLabel Entity.workerOne.owner ++
  driver_chars% r###",
        when Protected_Entity + 2 => Task_Reports."### ++ ownerLabel Entity.workerTwo.owner ++
  driver_chars% r###",
        when others => Task_Reports."### ++ ownerLabel Entity.unknown.owner ++
  driver_chars% r###");"###

def linkCode : List Char :=
  driver_chars% r###"   function Live_Main (Kind : Audit_Kind; Context : Application_Context) return Boolean is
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
        when Without_Rejection => Need_Rejection));"###

def kindCode : List Char :=
  driver_chars% r###"   subtype List_Kind is Natural range
     0 .. 22 + Function_Bindings.Max_Functions + Procedure_Bindings.Max_Formals;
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
   Ceiling_Witness : constant List_Kind := List_Kind'Last - 11;
   subtype Initialization_Witness is List_Kind range Initialization_Witness_Base + 1 .. Ceiling_Witness - 1;
   subtype Worker_Witness is List_Kind range Ceiling_Witness + 1 .. Ceiling_Witness + 9;
   subtype Exact_Witness is List_Kind range Termination_Witness'First .. Worker_Witness'Last;
   First_Action_Clean : constant List_Kind := List_Kind'Last - 1;
   Second_Action_Clean : constant List_Kind := List_Kind'Last;"###

def rowCode : List Char :=
  driver_chars% r###"   function Record_Policy (Text : String; Item, Entities : Span; Kind : List_Kind;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Scope : Reference_Scope := Library_Scope)
     return Boolean is
     (if Kind = References then Reference_Policy (Text, Entities, Item, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope)
      elsif Kind in First_Action_Clean | Second_Action_Clean then
        Entity_Name_Spec (Text, Referenced_Entity_Spec
             (Text, Entities, Field_Spec (Text, Item, JSON_entity)), Source, Functions, Procedures, Context) /=
          Procedure_Entity_Base + (if Kind = First_Action_Clean then "### ++ (toString scans.firstSlot).toList ++ driver_chars% " else " ++ (toString scans.secondSlot).toList ++
  driver_chars% r###")
      elsif Kind in Worker_Witness then
        Worker_Proof
          (Kind, Entity_Name_Spec (Text, Referenced_Entity_Spec
             (Text, Entities, Field_Spec (Text, Item, JSON_entity)), Source, Functions, Procedures, Context),
           String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Atom_VC_Ceiling),
           String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Atom_VC_Task_Termination),
           Coordinate_Value (Text, Field_Spec (Text, Item, JSON_line)),
           Coordinate_Value (Text, Field_Spec (Text, Item, JSON_col)), Source, Context)"###

def listCode : List Char :=
  driver_chars% r###"   function List_From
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
         else Summary.Every_OK));"###

def effectsCode : List Char :=
  driver_chars% r###"   function Required_Effects_Spec
     (Text : String; Flow, Entities : Span; Source : String;
      Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context)
      return Task_Reports.Action_Effects is
     (if Context.Workers.Count = 0 or else not Application_Metadata.Owns_Package (Context) then Task_Reports.No_Actions
      else (First => List_Spec (Text, Flow, Entities, "### ++ scans.firstCall.render ++
  driver_chars% r###", Source, Functions, Procedures, Context),
            Second => Context.Protected_Routine_Count = 2 and then
              List_Spec (Text, Flow, Entities, "### ++ scans.secondCall.render ++
  driver_chars% r###", Source, Functions, Procedures, Context)))
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;"###

def nextCode : List Char :=
  driver_chars% r###"   function Dependencies_From
     (Text : String; Items, Entities : Span; Position : Offset;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Kind : Audit_Kind; Check : Main_Dependency_Check; Required : Task_Reports.Action_Effects;
      Seen : Task_Reports.Claims) return Boolean is
     (declare M : constant Member := Item_Spec (Text, Items, Position);
      begin
        (case M.State is
           when Broken => False,
           when Finished => Task_Reports.Complete (Seen, Context, Required),
           when Present =>
             (declare Claim : constant Span := Field_Spec (Text, M.Value, JSON_claim);
                      Owner : constant Entity_Kind := Reference_Target_Spec
                        (Text, Entities, Claim, Source, Functions, Procedures, Context);
                      Effects : constant Boolean :=
                        String_Equal (Text, Field_Spec (Text, Claim, JSON_predicate), Atom_CLAIM_EFFECTS);
              begin Reference_Policy (Text, Entities, Claim, Source, Functions, Procedures, Context, Claim_Scope (Kind))
                and then Task_Reports.Fresh (Seen, Task_Owner (Owner), Effects, Context)
                and then List_Spec
                  (Text, Field_Spec (Text, M.Value, "### ++ claimField.render ++
  driver_chars% r###"), Entities, References,
                   Source, Functions, Procedures, Context,
                   Assumption_Scope (Owner, Kind, Check, Procedures, Context, Effects))
                and then Dependencies_From
                  (Text, Items, Entities, M.Next, Source, Functions, Procedures, Context, Kind, Check, Required,
                   Task_Reports.Add (Seen, Task_Owner (Owner), Effects, Context)))));"###

def entryCode : List Char :=
  driver_chars% r###"   function Dependencies_Spec (Text : String; Items, Entities : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Kind : Audit_Kind; Check : Main_Dependency_Check; Required : Task_Reports.Action_Effects) return Boolean is
     (Valid (Text, Items) and then Text (Items.First) = '['
      and then Text (Items.Last) = ']'
      and then Dependencies_From (Text, Items, Entities, Items.First + 1,
        Source, Functions, Procedures, Context, Kind, Check, Required, Task_Reports.No_Claims));"###

def fieldCode : List Char :=
  driver_chars% r###"        and then List_Spec (Text, Field_Spec (Text, Object, "### ++ diagnosticField.render ++
  driver_chars% r###"), Entities,
          Flow_List (Kind), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
        and then List_Spec (Text, Field_Spec (Text, Object, "### ++ workerField.render ++
  driver_chars% r###"), Entities,
                           (if Kind in Application_Audit then Main_Checks else Checks), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
        and then (if Kind in Application_Audit then
          (for all I in 1 .. Worker_Witness_Count (Context) => List_Spec
            (Text, Field_Spec (Text, Object, "### ++ workerField.render ++
  driver_chars% r###"), Entities, Ceiling_Witness + I,
             Source, Functions, Procedures, Context)) and then
          (if Context.Ceiling = Application_Metadata.Required then List_Spec
            (Text, Field_Spec (Text, Object, "### ++ workerField.render ++
  driver_chars% r###"), Entities, Ceiling_Witness, Source, Functions, Procedures, Context)) and then
          (for all I in 1 .. Functions.Count => List_Spec
            (Text, Field_Spec (Text, Object, "### ++ diagnosticField.render ++
  driver_chars% r###"), Entities, Argument_Postconditions + I, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)) and then
          (for all I in 1 .. Procedures.Parameter_Count =>
             (if Required_Output (I, Procedures) then List_Spec
               (Text, Field_Spec (Text, Object, "### ++ diagnosticField.render ++
  driver_chars% r###"), Entities, Initialization_Witness_Base + I,
                Source => Source, Functions => Functions, Procedures => Procedures, Context => Context))))
        and then (for all Check in Main_Dependency_Check =>
          (if Check_Required (Check, Kind, Context) then
            Dependencies_Spec (Text, Field_Spec (Text, Object, "### ++ claimField.render ++
  driver_chars% r###"), Entities,
              Source, Functions, Procedures, Context, Kind, Check,
              Required_Effects_Spec (Text, Field_Spec (Text, Object, "### ++ diagnosticField.render ++
  driver_chars% r###"), Entities,
                Source, Functions, Procedures, Context)) = (Check = All_Links)))"###

end Dispatch

def timeAtoms : List Char :=
  driver_chars% r###"   Atom_Time_Add : constant String := "Ada.Real_Time.\""+\""";
   Atom_Time_Subtract : constant String := "Ada.Real_Time.\""-\""";
   Atom_Time_Clock : constant String := "Ada.Real_Time.Clock";
   Atom_Time_Milliseconds : constant String := "Ada.Real_Time.Milliseconds";
   Atom_Time_Seconds : constant String := "Ada.Real_Time.Seconds";
   Atom_Time_Range : constant String := "range check proved";"###

def timeDomains : List Char :=
  driver_chars% r###"   Protected_Entity : constant Entity_Kind := Entity_Kind'Last - 7;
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
     (Periodic (Context) and then Name = Protected_Entity + Timed_Worker (Context));"###

def timeFiles : List Char :=
  driver_chars% r###"   function Entity_File (Name : Entity_Kind; Source : String; Context : Application_Context) return String is
     (case Name is
        when IO_Package | Put_Line | Put => Atom_silver_io_ads,
        when Libc_Package | Put_Byte | Flush | Set_Exit_Status => Atom_silver_output_libc_ads,
        when Arguments_Package | Input_Is_Valid | First_Or_Default | Reject => Atom_silver_arguments_ads,
        when Is_Message => Atom_silver_arguments_adb,
        when Runtime_Package | Argument_Count | Argument | Runtime_Exit_Status => Atom_silver_runtime_ads,
        when Main_Entity .. Imported_Entity_Base =>
          Application_Metadata.Declaration_File (Source, Context),
        when Time_Entity => "a-reatim.ads",
        when Imported_Entity_Base + 1 .. Worker_Entity'Last =>
          Application_Metadata.Package_File (Source, Context),
        when Unknown => Atom_Empty);"###

def timeSites : List Char :=
  driver_chars% r###"   function Declaration_Site
     (Name : Entity_Kind; Line, Column : Coordinate; Source : String; Functions : Function_Metadata;
      Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (declare Expected : constant Natural := Declaration_Position (Name, Functions, Procedures, Context);
              Unit : constant Application_Metadata.Units.Unit_Kind :=
                (if Application_Metadata.Owns_Package (Context) or else Is_Imported_Routine (Name, Context)
                 then Application_Metadata.Units.Package_Specification else Application_Metadata.Units.Main_Body);
      begin
         (if Name in Time_Entity then
            Periodic (Context) and then Column = 13 and then Line =
              (case Name is
                 when Time_Add => "### ++ (toString Timed.Operation.add.line).toList ++
  driver_chars% r###",
                 when Time_Subtract => "### ++ (toString Timed.Operation.subtract.line).toList ++
  driver_chars% r###",
                 when Time_Clock => "### ++ (toString Timed.Operation.clock.line).toList ++
  driver_chars% r###",
                 when Time_Milliseconds => "### ++ (toString Timed.Operation.milliseconds.line).toList ++
  driver_chars% r###",
                 when Time_Seconds => "### ++ (toString Timed.Operation.seconds.line).toList ++
  driver_chars% r###",
                 when others => 0)
          else Expected = 0 or else Application_Metadata.Position_At
            (Source, Context.Source_Units (Unit), Line, Column) = Expected));"###

def timeNames : List Char :=
  driver_chars% r###"          elsif String_Equal (Text, Name, Atom_Time_Add) then Time_Add
          elsif String_Equal (Text, Name, Atom_Time_Subtract) then Time_Subtract
          elsif String_Equal (Text, Name, Atom_Time_Clock) then Time_Clock
          elsif String_Equal (Text, Name, Atom_Time_Milliseconds) then Time_Milliseconds
          elsif String_Equal (Text, Name, Atom_Time_Seconds) then Time_Seconds"###

def timeCoverage : List Char :=
  driver_chars% r###"   function Entity_Presence
     (Name : Entity_Kind; Seen : Boolean; Kind : Audit_Kind; Coverage : Boolean;
      Functions : Function_Metadata; Procedures : Procedure_Metadata;
      Context : Application_Context) return Boolean is
     (if Kind in Application_Audit and then Context.Workers.Count > 0 then
        Seen = (Name = Main_Entity or else
          (Application_Metadata.Owns_Package (Context) and then
            (Name = Protected_Entity or else Is_Local_Procedure (Name, Procedures)
             or else Name in Protected_Entity + 1 .. Protected_Entity + Context.Workers.Count
             or else (not Coverage and then Periodic (Context) and then Name in Time_Entity))))"###

/-- Check the shared task policy, including the physical clock declaration
and range sites. Witnesses fill only the intervening portions of the source. -/
private theorem join (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 : List Char) :
    String.ofList (s0 ++
      (timeAtoms ++
      (s1 ++
      (timeDomains ++
      (s2 ++
      (Dispatch.ownerCode ++
      (s3 ++
      (Dispatch.linkCode ++
      (s4 ++
      (referenceScopeCode ++
      (s5 ++
      (timeFiles ++
      (s6 ++
      (timeSites ++
      (s7 ++
      (timeNames ++
      (s8 ++
      (referencePolicyCode ++
      (s9 ++
      (Dispatch.kindCode ++
      (s10 ++
      (witness.render ++
      (s11 ++
      (siteCode ++
      (s12 ++
      (Dispatch.rowCode ++
      (s13 ++
      (recordCode ++
      (s14 ++
      (assumptionSetsCode ++
      (s15 ++
      (assumptionSetsFromCode ++
      (s16 ++
      (Dispatch.listCode ++
      (s17 ++
      (referenceListCode ++
      (s18 ++
      (exactCode ++
      (s19 ++
      (Dispatch.effectsCode ++
      (s20 ++
      (Dispatch.nextCode ++
      (s21 ++
      (Dispatch.entryCode ++
      (s22 ++
      (timeCoverage ++
      (s23 ++
      (Dispatch.fieldCode ++
      (s24))))))))))))))))))))))))))))))))))))))))))))))))) =
    String.ofList s0 ++
    (String.ofList timeAtoms ++
    (String.ofList s1 ++
    (String.ofList timeDomains ++
    (String.ofList s2 ++
    (String.ofList Dispatch.ownerCode ++
    (String.ofList s3 ++
    (String.ofList Dispatch.linkCode ++
    (String.ofList s4 ++
    (String.ofList referenceScopeCode ++
    (String.ofList s5 ++
    (String.ofList timeFiles ++
    (String.ofList s6 ++
    (String.ofList timeSites ++
    (String.ofList s7 ++
    (String.ofList timeNames ++
    (String.ofList s8 ++
    (String.ofList referencePolicyCode ++
    (String.ofList s9 ++
    (String.ofList Dispatch.kindCode ++
    (String.ofList s10 ++
    (String.ofList witness.render ++
    (String.ofList s11 ++
    (String.ofList siteCode ++
    (String.ofList s12 ++
    (String.ofList Dispatch.rowCode ++
    (String.ofList s13 ++
    (String.ofList recordCode ++
    (String.ofList s14 ++
    (String.ofList assumptionSetsCode ++
    (String.ofList s15 ++
    (String.ofList assumptionSetsFromCode ++
    (String.ofList s16 ++
    (String.ofList Dispatch.listCode ++
    (String.ofList s17 ++
    (String.ofList referenceListCode ++
    (String.ofList s18 ++
    (String.ofList exactCode ++
    (String.ofList s19 ++
    (String.ofList Dispatch.effectsCode ++
    (String.ofList s20 ++
    (String.ofList Dispatch.nextCode ++
    (String.ofList s21 ++
    (String.ofList Dispatch.entryCode ++
    (String.ofList s22 ++
    (String.ofList timeCoverage ++
    (String.ofList s23 ++
    (String.ofList Dispatch.fieldCode ++
    (String.ofList s24)))))))))))))))))))))))))))))))))))))))))))))))) := by
  simp only [String.ofList_append]

theorem shared_exact : Silver.Source.applicationPolicyBody =
    policy_text% 0 5267 ++
    (String.ofList timeAtoms ++
    (policy_text% 5666 51336 ++
    (String.ofList timeDomains ++
    (policy_text% 52741 53178 ++
    (String.ofList Dispatch.ownerCode ++
    (policy_text% 53673 58437 ++
    (String.ofList Dispatch.linkCode ++
    (policy_text% 59666 59668 ++
    (String.ofList referenceScopeCode ++
    (policy_text% 61797 63249 ++
    (String.ofList timeFiles ++
    (policy_text% 64129 67292 ++
    (String.ofList timeSites ++
    (policy_text% 68448 84518 ++
    (String.ofList timeNames ++
    (policy_text% 84912 94189 ++
    (String.ofList referencePolicyCode ++
    (policy_text% 95036 114762 ++
    (String.ofList Dispatch.kindCode ++
    (policy_text% 116060 116202 ++
    (String.ofList witness.render ++
    (policy_text% 118006 132894 ++
    (String.ofList siteCode ++
    (policy_text% 134314 137687 ++
    (String.ofList Dispatch.rowCode ++
    (policy_text% 139020 151235 ++
    (String.ofList recordCode ++
    (policy_text% 151782 162370 ++
    (String.ofList assumptionSetsCode ++
    (policy_text% 164390 164970 ++
    (String.ofList assumptionSetsFromCode ++
    (policy_text% 166233 168997 ++
    (String.ofList Dispatch.listCode ++
    (policy_text% 170736 171120 ++
    (String.ofList referenceListCode ++
    (policy_text% 172046 173826 ++
    (String.ofList exactCode ++
    (policy_text% 174414 174967 ++
    (String.ofList Dispatch.effectsCode ++
    (policy_text% 175733 177341 ++
    (String.ofList Dispatch.nextCode ++
    (policy_text% 179084 179501 ++
    (String.ofList Dispatch.entryCode ++
    (policy_text% 180072 185939 ++
    (String.ofList timeCoverage ++
    (policy_text% 186627 203108 ++
    (String.ofList Dispatch.fieldCode ++
    (policy_text% 205086 439529)))))))))))))))))))))))))))))))))))))))))))))))) := by
  kernel_exact (join
    (policy_chars% 0 5267)
    (policy_chars% 5666 51336)
    (policy_chars% 52741 53178)
    (policy_chars% 53673 58437)
    (policy_chars% 59666 59668)
    (policy_chars% 61797 63249)
    (policy_chars% 64129 67292)
    (policy_chars% 68448 84518)
    (policy_chars% 84912 94189)
    (policy_chars% 95036 114762)
    (policy_chars% 116060 116202)
    (policy_chars% 118006 132894)
    (policy_chars% 134314 137687)
    (policy_chars% 139020 151235)
    (policy_chars% 151782 162370)
    (policy_chars% 164390 164970)
    (policy_chars% 166233 168997)
    (policy_chars% 170736 171120)
    (policy_chars% 172046 173826)
    (policy_chars% 174414 174967)
    (policy_chars% 175733 177341)
    (policy_chars% 179084 179501)
    (policy_chars% 180072 185939)
    (policy_chars% 186627 203108)
    (policy_chars% 205086 439529))

inductive Slot | worker | action

def Slot.render : Slot → List Char
  | .worker => driver_chars% "(if Caller = Worker_1 then 1 else 2)"
  | .action => driver_chars% "(if Callee = Action_1 then 1 else 2)"

def Slot.resolve (slot : Slot) (caller callee : Owner) : Nat :=
  match slot with
  | .worker => if caller = .worker 1 then 1 else 2
  | .action => if callee = .action 1 then 1 else 2

theorem target_slots (i j : Nat) (caller : i = 1 ∨ i = 2) (callee : j = 1 ∨ j = 2) :
    Slot.worker.resolve (.worker i) (.action j) = i ∧
      Slot.action.resolve (.worker i) (.action j) = j := by
  rcases caller with rfl | rfl <;> rcases callee with rfl | rfl <;> decide

/-- The selector operands in Complete are the same cells as in the
interpreted table, including the two separate advisory scans. -/
def Demand.render : Demand → List Char
  | .never => driver_chars% "False"
  | .main => driver_chars% "not Metadata.Owns_Package (Item)"
  | .packageUnit => driver_chars% "Metadata.Owns_Package (Item)"
  | .firstClean => driver_chars% "Required.First"
  | .secondClean => driver_chars% "Required.Second"
  | .secondAction => driver_chars% "Metadata.Owns_Package (Item)\n                                 and then Item.Protected_Routine_Count = 2"
  | .secondWorker => driver_chars% "Metadata.Owns_Package (Item) and then Item.Workers.Count = 2"

theorem native_direct (ws : List Reader.Worker) (i j : Nat) (owns : Bool)
    (caller : i = 1 ∨ i = 2) (callee : j = 1 ∨ j = 2) :
    direct owns ws (.worker i) (.action j) = true ↔
      owns = true ∧
      let k := Slot.worker.resolve (.worker i) (.action j)
      let t := Slot.action.resolve (.worker i) (.action j)
      k ≤ ws.length ∧ ∃ w, ws[k - 1]? = some w ∧ w.target = t := by
  obtain ⟨c, a⟩ := target_slots i j caller callee
  have positive : 0 < i := by omega
  rw [c, a]
  by_cases h : i - 1 < ws.length
  · have le : i ≤ ws.length := by omega
    simp [direct, positive, le, List.getElem?_eq_getElem h]
  · have gt : ¬ i ≤ ws.length := by omega
    simp [direct, gt, List.getElem?_eq_none (Nat.le_of_not_gt h)]

def specification : List Char :=
  driver_chars% r###"with Silver_Application_Report_Metadata;
with Silver_Static_Tasks;

--  Identities for the application reports of the static task route. The
--  worker numbers are declaration ordinals, independent of report order,
--  per-report entity keys and the number of distinct protected targets.
package Silver_Static_Task_Reports with SPARK_Mode => On is
   package Metadata renames Silver_Application_Report_Metadata;
   package Tasks renames Silver_Static_Tasks;
   subtype Context is Metadata.Context;

   --  Check both the physical source spans of the workers and the order of
   --  the owned procedure view used to translate calls into report edges.
   function Valid
     (Source : String; Item : Context; Functions : Metadata.Functions.Metadata;
      Procedures : Metadata.Procedures.Metadata) return Boolean
     with Global => null;

   function Worker_Name
     (Source : String; Item : Context; Index : Tasks.Worker_Index) return String
     with Global => null;

   --  The unit owner denotes Main or the package, as selected by Scope.
   --  Each operation in a task package is the target of at least one worker,
   --  so there are at most two operation identities as well.
   type Owner is (Other, Unit_Owner, Singleton, Action_1, Action_2, Worker_1, Worker_2);
   type Predicate is (Effects, AoRTE);
   type Claims is array (Owner, Predicate) of Boolean;
   No_Claims : constant Claims := (others => (others => False));

   function Fresh
     (Seen : Claims; Name : Owner; Is_Effects : Boolean; Item : Context) return Boolean is
     (Item.Workers.Count = 0 or else not Seen (Name, (if Is_Effects then Effects else AoRTE)))
     with Global => null;

   function Add
     (Seen : Claims; Name : Owner; Is_Effects : Boolean; Item : Context) return Claims
     with Global => null,
       Post => (if Item.Workers.Count = 0 then Add'Result = Seen
                else (for all N in Owner => (for all P in Predicate =>
                  Add'Result (N, P) = (Seen (N, P) or else
                    (N = Name and then (P = Effects) = Is_Effects)))));

   --  The producer registers Effects for a procedure when that procedure's
   --  flow analysis has no warnings or errors. An independently audited
   --  advisory on one action leaves every other owner's claims unchanged.
   type Action_Effects is record
      First, Second : Boolean := False;
   end record;
   No_Actions : constant Action_Effects := (others => False);

   function Complete (Seen : Claims; Item : Context; Required : Action_Effects) return Boolean is
     (Item.Workers.Count = 0 or else
        Seen = Claims'
               (Other      => (Effects => "### ++ (demand ⟨.other, .effects⟩).render ++
  driver_chars% r###", AoRTE => "### ++ (demand ⟨.other, .aorte⟩).render ++
  driver_chars% r###"),
                Unit_Owner => (Effects => "### ++ (demand ⟨.unit, .effects⟩).render ++
  driver_chars% r###",
                               AoRTE => "### ++ (demand ⟨.unit, .aorte⟩).render ++
  driver_chars% r###"),
                Singleton  => (Effects => "### ++ (demand ⟨.singleton, .effects⟩).render ++
  driver_chars% r###", AoRTE => "### ++ (demand ⟨.singleton, .aorte⟩).render ++
  driver_chars% r###"),
                Action_1   => (Effects => "### ++ (demand ⟨.action 1, .effects⟩).render ++
  driver_chars% r###",
                               AoRTE => "### ++ (demand ⟨.action 1, .aorte⟩).render ++
  driver_chars% r###"),
                Action_2   => (Effects => "### ++ (demand ⟨.action 2, .effects⟩).render ++
  driver_chars% r###",
                               AoRTE => "### ++ (demand ⟨.action 2, .aorte⟩).render ++
  driver_chars% r###"),
                Worker_1   => (Effects => "### ++ (demand ⟨.worker 1, .effects⟩).render ++
  driver_chars% r###", AoRTE => "### ++ (demand ⟨.worker 1, .aorte⟩).render ++
  driver_chars% r###"),
                Worker_2   => (Effects => "### ++ (demand ⟨.worker 2, .effects⟩).render ++
  driver_chars% r###",
                               AoRTE => "### ++ (demand ⟨.worker 2, .aorte⟩).render ++
  driver_chars% r###")))
     with Global => null;

   --  Only workers have outgoing application edges. The enclosing auditor
   --  checks the exact predicate set separately for each such claim.
   function Direct_Target (Caller, Callee : Owner; Item : Context) return Boolean is
     (Metadata.Owns_Package (Item)
      and then Caller in Worker_1 | Worker_2
      and then Callee in Action_1 | Action_2
      and then Item.Workers.Count >= "### ++ Slot.worker.render ++
  driver_chars% "\n      and then Item.Workers.Items (" ++ Slot.worker.render ++
  driver_chars% ").Target =\n        " ++ Slot.action.render ++
  driver_chars% r###")
     with Global => null;
end Silver_Static_Task_Reports;
"###

def implementation : List Char :=
  driver_chars% r###"with Silver_Names;

package body Silver_Static_Task_Reports with SPARK_Mode => On is
   package Packages renames Metadata.Packages;
   package Units renames Metadata.Units;
   use type Metadata.Ceiling_Assessment;
   use type Packages.Name_Span;
   use type Packages.Routine_Kind;
   use type Packages.Routine_Set;
   use type Silver_Names.Operation_Set;

"### ++
  Bounds.report.render ++
  driver_chars% r###"

   function Worker_Name
     (Source : String; Item : Context; Index : Tasks.Worker_Index) return String
   is
      Name : constant Packages.Name_Span := Item.Workers.Items (Index).Declaration;
   begin
      if not Metadata.Owns_Package (Item) or else Index > Item.Workers.Count
        or else not Packages.Valid_Name (Source, Item.Package_Name)
        or else not Packages.Valid_Name (Source, Name)
      then return ""; end if;
      return Source (Item.Package_Name.First .. Item.Package_Name.After - 1) & "." &
        Source (Name.First .. Name.After - 1);
   end Worker_Name;

   function Add
     (Seen : Claims; Name : Owner; Is_Effects : Boolean; Item : Context) return Claims
   is
      Result : Claims := Seen;
   begin
      if Item.Workers.Count /= 0 then
         Result (Name, (if Is_Effects then Effects else AoRTE)) := True;
      end if;
      return Result;
   end Add;
end Silver_Static_Task_Reports;
"###

theorem spec_exact : Silver.Source.taskReportsSpec = String.ofList specification := by
  kernel_exact (Eq.refl Silver.Source.taskReportsSpec)

theorem body_exact : Silver.Source.taskReportsBody = String.ofList implementation := by
  kernel_exact (Eq.refl Silver.Source.taskReportsBody)

end Silver.Packages.ProtectedObjects.StaticTasks.Policy
