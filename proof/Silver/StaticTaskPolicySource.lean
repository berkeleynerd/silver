module

public import Silver.StaticTaskBoundSyntax
public import Silver.LocalInputPolicySource
public import Silver.ScalarWorkerPolicyChecks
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
open ScalarWorkers.Report (recipe publisher helper Duty InputNotice)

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

def localCode : List Char :=
  driver_chars% r###"   function Local_Slot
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
      if Position = Context.Workers.Items (Name - Protected_Entity)."### ++ Duty.request.field ++
  driver_chars% r###".First then
         return "### ++ Duty.request.label ++
  driver_chars% r###";
      elsif Position = Context.Workers.Items (Name - Protected_Entity)."### ++ Duty.candidate.field ++
  driver_chars% r###".First then
         return "### ++ Duty.candidate.label ++
  driver_chars% r###";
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
        (if Slot = "### ++ Duty.request.label ++
  driver_chars% r###" then Context.Workers.Items (Index)."### ++ Duty.request.field ++
  driver_chars% r###"
         else Context.Workers.Items (Index)."### ++ Duty.candidate.field ++
  driver_chars% r###");
   begin
      if Slot not in Local_Witness or else not Packages.Valid_Name (Source, Local) then return ""; end if;
      return "initialization of " & Escaped_Quote & Source (Local.First .. Local.After - 1) & Escaped_Quote & " proved";
   end Local_Initialization_Message;"###

def initializationCode : List Char :=
  driver_chars% r###"   function Initialization_Site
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
        and then Field_Spec (Text, Item, JSON_justif_msg) = Missing);"###

def initializationPolicy : List Char :=
  driver_chars% r###"   function Initialization_Policy (Text : String; Item, Entities : Span;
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
        and then Field_Spec (Text, Item, JSON_justif_msg) = Missing);"###

def inputCode : List Char :=
  driver_chars% r###"   function Scalar_Input
     (Name : Entity_Kind; Procedures : Procedure_Metadata) return Procedure_Bindings.Formal is
     (if Name = Procedure_Entity_Base + "### ++ (toString recipe.publish).toList ++
  driver_chars% r###" then Procedures.Parameters (2)
      elsif Name = Main_Entity + 1 then Procedures.Parameters ("### ++ (toString recipe.argument).toList ++
  driver_chars% r###")
      else Procedure_Bindings.Empty_Formal);

   function Unused_Scalar_Input
     (Name : Entity_Kind; Source : String; Procedures : Procedure_Metadata) return String
   is
      Item : constant Procedure_Bindings.Formal := Scalar_Input (Name, Procedures);
   begin
      if not Source_Name_Valid (Source, Item) then return ""; end if;
      return ""### ++ InputNotice.unused.lead ++
  driver_chars% r###"" & Escaped_Quote & Source (Item.First .. Item.After - 1) & Escaped_Quote;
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
         ((String_Equal (Text, Rule, Atom_"### ++ InputNotice.unused.atom ++
  driver_chars% r###")
           and then Is_Local_Subprogram (Name, Functions, Procedures)
           and then (if Task_Reports.Scalar (Context) then
             String_Equal (Text, Message, Unused_Scalar_Input (Name, Source, Procedures))
           else Initializer_Message (Text, Message, True, Call_Name => Atom_Empty)))
          or else (String_Equal (Text, Rule, Atom_INOUT_ONLY_READ)
            and then Formal_Advisory_Message (Text, Message, Name, Source, Functions, Procedures, True))
          or else (String_Equal (Text, Rule, Atom_"### ++ InputNotice.initial.atom ++
  driver_chars% r###")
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
             and then String_Equal (Text, Message, Atom_statement_unreachable)))));"###

def diagnosticCode : List Char :=
  driver_chars% r###"      elsif Kind in Main_Diagnostics then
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
           String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Atom_"### ++ InputNotice.unused.atom ++
  driver_chars% r###")
             or else String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Atom_"### ++ InputNotice.initial.atom ++
  driver_chars% r###"),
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
        and then Field_Spec (Text, Item, JSON_justif_msg) = Missing))"###

def siteCode : List Char :=
  driver_chars% r###"   function Application_Check_Site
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
         begin Position /= 0 and then Position >= Context.Routines ("### ++ (toString recipe.helper).toList ++
  driver_chars% r###").Body_Range.First
           and then Position < Context.Routines ("### ++ (toString recipe.helper).toList ++
  driver_chars% r###").Body_Range.After)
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
         Routine := "### ++ (toString recipe.helper).toList ++
  driver_chars% r###";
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
   end Task_Diagnostic_Site;"###

def recordCode : List Char :=
  driver_chars% r###"      if Kind in Worker_Witness then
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
      end if;"###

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
  | .action 4 => driver_chars% "Scalar_Function"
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
        when Procedure_Entity_Base + 3 => Task_Reports."### ++ ownerLabel publisher ++
  driver_chars% r###",
        when Main_Entity + 1 => Task_Reports."### ++ ownerLabel helper ++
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

def formalAndKindCode : List Char :=
  driver_chars% r###"   function Procedure_Input_Formal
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
      else ""### ++ InputNotice.initial.lead ++
  driver_chars% r###"\""" & Source (First .. After - 1) & "\""");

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
   "### ++ Duty.request.label ++
  driver_chars% r###" : constant List_Kind := Worker_Witness'Last + 1;
   "### ++ Duty.candidate.label ++
  driver_chars% r###" : constant List_Kind := Worker_Witness'Last + 2;
   subtype Local_Witness is List_Kind range "### ++ Duty.request.label ++
  driver_chars% r###" .. "### ++ Duty.candidate.label ++
  driver_chars% r###";
   subtype Reader_Witness is List_Kind range Local_Witness'Last + 1 .. Local_Witness'Last + Reader_Duties;
   subtype Reader_Flow_Witness is Reader_Witness range
     Reader_Witness'First .. Local_Witness'Last + Reader.Duty'Pos (Reader.Flow_Duty'Last);
   subtype Reader_Proof_Witness is Reader_Witness range Reader_Flow_Witness'Last + 1 .. Reader_Witness'Last;
   subtype Exact_Witness is List_Kind range Termination_Witness'First .. Reader_Witness'Last;
   Reader_Flow : constant List_Kind := Reader_Witness'Last + 1;
   Reader_Proof : constant List_Kind := Reader_Witness'Last + 2;
   First_Action_Clean : constant List_Kind := List_Kind'Last - 2;
   Second_Action_Clean : constant List_Kind := List_Kind'Last - 1;
   Third_Action_Clean : constant List_Kind := List_Kind'Last;"###

def rowCode : List Char :=
  driver_chars% r###"   function Record_Policy (Text : String; Item, Entities : Span; Kind : List_Kind;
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
          Procedure_Entity_Base + (if Kind = First_Action_Clean then "### ++ (toString scans.firstSlot).toList ++ driver_chars% " elsif Kind = Second_Action_Clean then " ++
  (toString scans.secondSlot).toList ++ driver_chars% " else " ++ (toString recipe.publish).toList ++
  driver_chars% r###")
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
          Kind - Initialization_Witness_Base"###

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
  driver_chars% r###", Source, Functions, Procedures, Context),
            Third => Task_Reports.Scalar (Context) and then
              List_Spec (Text, Flow, Entities, Third_Action_Clean"### ++
  driver_chars% r###", Source, Functions, Procedures, Context)))
     with Ghost => Static, Global => null,
       Pre => Text'First = 1 and then Text'Length <= Max_Report_Length;"###

def nextCode : List Char :=
  driver_chars% r###"   function Dependencies_From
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
                  (Text, Field_Spec (Text, M.Value, "### ++ claimField.render ++
  driver_chars% r###"), Entities, References,
                   Source, Functions, Procedures, Context,
                   Assumption_Scope (Owner, Kind, Check, Procedures, Context, Effects))
                and then Dependencies_From
                  (Text, Items, Entities, M.Next, Source, Functions, Procedures, Context, Kind, Check, Required,
                   Add_Claim (Seen, Kind, Owner, Effects, Post, Context)))));"###

def entryCode : List Char :=
  driver_chars% r###"   function Dependencies_Spec (Text : String; Items, Entities : Span;
      Source : String; Functions : Function_Metadata; Procedures : Procedure_Metadata; Context : Application_Context;
      Kind : Audit_Kind; Check : Main_Dependency_Check; Required : Claim_Needs) return Boolean is
     (Valid (Text, Items) and then Text (Items.First) = '['
      and then Text (Items.Last) = ']'
      and then Dependencies_From (Text, Items, Entities, Items.First + 1,
        Source, Functions, Procedures, Context, Kind, Check, Required, No_Registered_Claims));"###

def fieldCode : List Char :=
  driver_chars% r###"        and then List_Spec (Text, Field_Spec (Text, Object, "### ++ diagnosticField.render ++
  driver_chars% r###"), Entities,
          Flow_List (Kind), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
        and then List_Spec (Text, Field_Spec (Text, Object, "### ++ workerField.render ++
  driver_chars% r###"), Entities,
                           (if Kind in Application_Audit then Main_Checks elsif Kind = Reader_Body then Reader_Proof else Checks), Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)
        and then (if Kind in Application_Audit then
          (if Application_Metadata.Owns_Package (Context) and then Task_Reports.Scalar (Context) then
             List_Spec (Text, Field_Spec (Text, Object, "### ++ diagnosticField.render ++
  driver_chars% r###"), Entities, "### ++ Duty.request.label ++
  driver_chars% r###",
               Source, Functions, Procedures, Context) and then
             List_Spec (Text, Field_Spec (Text, Object, "### ++ diagnosticField.render ++
  driver_chars% r###"), Entities, "### ++ Duty.candidate.label ++
  driver_chars% r###",
               Source, Functions, Procedures, Context)) and then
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
              (Actions => Required_Effects_Spec (Text, Field_Spec (Text, Object, "### ++ diagnosticField.render ++
  driver_chars% r###"), Entities,
                Source, Functions, Procedures, Context),
               Main_Safety => not Empty_Array_Spec (Text, Field_Spec (Text, Object, "### ++ workerField.render ++
  driver_chars% r###")),
               Main_Effects => Empty_Array_Spec (Text, Field_Spec (Text, Object, "### ++ diagnosticField.render ++
  driver_chars% r###")))) = (Check = All_Links)))"###

end Dispatch

def diagnosticAtoms : List Char :=
  driver_chars% r###"   Atom_"### ++ InputNotice.unused.atom ++
  driver_chars% r###" : constant String := ""### ++ InputNotice.unused.atom ++
  driver_chars% r###"";
   Atom_INOUT_ONLY_READ : constant String := "INOUT_ONLY_READ";
   Atom_"### ++ InputNotice.initial.atom ++
  driver_chars% r###" : constant String := ""### ++ InputNotice.initial.atom ++
  driver_chars% r###"";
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
        when Input_Package | Read_Line => Atom_silver_io_input_ads,
        when Input_Libc_Package | Read_Byte => Atom_silver_input_libc_ads,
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
         (if Name = Input_Package then Line = 3 and then Column = 19
          elsif Name = Read_Line then Line = 23 and then Column = 14
          elsif Name = Input_Libc_Package then Line = 6 and then Column = 9
          elsif Name = Read_Byte then Line = 8 and then Column = 13
          elsif Name in Time_Entity then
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
            (Name = Protected_Entity or else Is_Local_Subprogram (Name, Functions, Procedures)
             or else Name in Protected_Entity + 1 .. Protected_Entity + Context.Workers.Count
             or else (not Coverage and then Periodic (Context) and then Name in Time_Entity))))"###

/-- Reconstruct the shared policy including task, clock and local input
checks. Explicit character witnesses fill only the intervening regions. -/
private theorem join (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28 s29 s30 s31 s32 s33 s34 s35 s36 s37 s38 s39 s40 s41 : List Char) :
    String.ofList (s0 ++
      (Silver.LocalInput.Policy.Code.audit ++
      (s1 ++
      (diagnosticAtoms ++
      (s2 ++
      (Silver.LocalInput.Policy.Code.domains ++
      (s3 ++
      (timeDomains ++
      (s4 ++
      (Dispatch.ownerCode ++
      (s5 ++
      (Silver.LocalInput.Policy.Code.reference ++
      (s6 ++
      (Dispatch.linkCode ++
      (s7 ++
      (referenceScopeCode ++
      (s8 ++
      (timeFiles ++
      (s9 ++
      (timeSites ++
      (s10 ++
      (timeNames ++
      (s11 ++
      (Silver.LocalInput.Policy.Code.names ++
      (s12 ++
      (referencePolicyCode ++
      (s13 ++
      (Dispatch.formalAndKindCode ++
      (s14 ++
      (witness.render ++
      (s15 ++
      (Silver.LocalInput.Policy.Code.flowList ++
      (s16 ++
      (localCode ++
      (s17 ++
      (initializationCode ++
      (s18 ++
      (initializationPolicy ++
      (s19 ++
      (inputCode ++
      (s20 ++
      (siteCode ++
      (s21 ++
      (Silver.LocalInput.Policy.Code.readerPolicy ++
      (s22 ++
      (Dispatch.rowCode ++
      (s23 ++
      (diagnosticCode ++
      (s24 ++
      (recordCode ++
      (s25 ++
      (assumptionSetsCode ++
      (s26 ++
      (assumptionSetsFromCode ++
      (s27 ++
      (Dispatch.listCode ++
      (s28 ++
      (referenceListCode ++
      (s29 ++
      (exactCode ++
      (s30 ++
      (Dispatch.effectsCode ++
      (s31 ++
      (Silver.LocalInput.Policy.Code.registry ++
      (s32 ++
      (Dispatch.nextCode ++
      (s33 ++
      (Dispatch.entryCode ++
      (s34 ++
      (Silver.LocalInput.Policy.Code.maps ++
      (s35 ++
      (timeCoverage ++
      (s36 ++
      (Silver.LocalInput.Policy.Code.presence ++
      (s37 ++
      (Silver.LocalInput.Policy.Code.objectHeader ++
      (s38 ++
      (Dispatch.fieldCode ++
      (s39 ++
      (Silver.LocalInput.Policy.Code.obligations ++
      (s40 ++
      (Silver.LocalInput.Policy.Code.application ++
      (s41))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) =
    String.ofList s0 ++
    (String.ofList Silver.LocalInput.Policy.Code.audit ++
    (String.ofList s1 ++
    (String.ofList diagnosticAtoms ++
    (String.ofList s2 ++
    (String.ofList Silver.LocalInput.Policy.Code.domains ++
    (String.ofList s3 ++
    (String.ofList timeDomains ++
    (String.ofList s4 ++
    (String.ofList Dispatch.ownerCode ++
    (String.ofList s5 ++
    (String.ofList Silver.LocalInput.Policy.Code.reference ++
    (String.ofList s6 ++
    (String.ofList Dispatch.linkCode ++
    (String.ofList s7 ++
    (String.ofList referenceScopeCode ++
    (String.ofList s8 ++
    (String.ofList timeFiles ++
    (String.ofList s9 ++
    (String.ofList timeSites ++
    (String.ofList s10 ++
    (String.ofList timeNames ++
    (String.ofList s11 ++
    (String.ofList Silver.LocalInput.Policy.Code.names ++
    (String.ofList s12 ++
    (String.ofList referencePolicyCode ++
    (String.ofList s13 ++
    (String.ofList Dispatch.formalAndKindCode ++
    (String.ofList s14 ++
    (String.ofList witness.render ++
    (String.ofList s15 ++
    (String.ofList Silver.LocalInput.Policy.Code.flowList ++
    (String.ofList s16 ++
    (String.ofList localCode ++
    (String.ofList s17 ++
    (String.ofList initializationCode ++
    (String.ofList s18 ++
    (String.ofList initializationPolicy ++
    (String.ofList s19 ++
    (String.ofList inputCode ++
    (String.ofList s20 ++
    (String.ofList siteCode ++
    (String.ofList s21 ++
    (String.ofList Silver.LocalInput.Policy.Code.readerPolicy ++
    (String.ofList s22 ++
    (String.ofList Dispatch.rowCode ++
    (String.ofList s23 ++
    (String.ofList diagnosticCode ++
    (String.ofList s24 ++
    (String.ofList recordCode ++
    (String.ofList s25 ++
    (String.ofList assumptionSetsCode ++
    (String.ofList s26 ++
    (String.ofList assumptionSetsFromCode ++
    (String.ofList s27 ++
    (String.ofList Dispatch.listCode ++
    (String.ofList s28 ++
    (String.ofList referenceListCode ++
    (String.ofList s29 ++
    (String.ofList exactCode ++
    (String.ofList s30 ++
    (String.ofList Dispatch.effectsCode ++
    (String.ofList s31 ++
    (String.ofList Silver.LocalInput.Policy.Code.registry ++
    (String.ofList s32 ++
    (String.ofList Dispatch.nextCode ++
    (String.ofList s33 ++
    (String.ofList Dispatch.entryCode ++
    (String.ofList s34 ++
    (String.ofList Silver.LocalInput.Policy.Code.maps ++
    (String.ofList s35 ++
    (String.ofList timeCoverage ++
    (String.ofList s36 ++
    (String.ofList Silver.LocalInput.Policy.Code.presence ++
    (String.ofList s37 ++
    (String.ofList Silver.LocalInput.Policy.Code.objectHeader ++
    (String.ofList s38 ++
    (String.ofList Dispatch.fieldCode ++
    (String.ofList s39 ++
    (String.ofList Silver.LocalInput.Policy.Code.obligations ++
    (String.ofList s40 ++
    (String.ofList Silver.LocalInput.Policy.Code.application ++
    (String.ofList s41)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
  simp only [String.ofList_append]

def sharedPolicy : String :=
    policy_text% 0 1006 ++
    (String.ofList Silver.LocalInput.Policy.Code.audit ++
    (policy_text% 3929 5784 ++
    (String.ofList diagnosticAtoms ++
    (policy_text% 7589 52311 ++
    (String.ofList Silver.LocalInput.Policy.Code.domains ++
    (policy_text% 53443 53444 ++
    (String.ofList timeDomains ++
    (policy_text% 54849 55286 ++
    (String.ofList Dispatch.ownerCode ++
    (policy_text% 55908 60183 ++
    (String.ofList Silver.LocalInput.Policy.Code.reference ++
    (policy_text% 60604 60707 ++
    (String.ofList Dispatch.linkCode ++
    (policy_text% 61936 61938 ++
    (String.ofList referenceScopeCode ++
    (policy_text% 64856 66308 ++
    (String.ofList timeFiles ++
    (policy_text% 67331 70494 ++
    (String.ofList timeSites ++
    (policy_text% 71935 88005 ++
    (String.ofList timeNames ++
    (policy_text% 88399 89829 ++
    (String.ofList Silver.LocalInput.Policy.Code.names ++
    (policy_text% 90239 98526 ++
    (String.ofList referencePolicyCode ++
    (policy_text% 99373 115383 ++
    (String.ofList Dispatch.formalAndKindCode ++
    (policy_text% 121273 121415 ++
    (String.ofList witness.render ++
    (policy_text% 123219 123314 ++
    (String.ofList Silver.LocalInput.Policy.Code.flowList ++
    (policy_text% 123774 124023 ++
    (String.ofList localCode ++
    (policy_text% 125756 125904 ++
    (String.ofList initializationCode ++
    (policy_text% 128779 130795 ++
    (String.ofList initializationPolicy ++
    (policy_text% 133425 136055 ++
    (String.ofList inputCode ++
    (policy_text% 139948 142456 ++
    (String.ofList siteCode ++
    (policy_text% 148265 148474 ++
    (String.ofList Silver.LocalInput.Policy.Code.readerPolicy ++
    (policy_text% 151339 154011 ++
    (String.ofList Dispatch.rowCode ++
    (policy_text% 157545 159882 ++
    (String.ofList diagnosticCode ++
    (policy_text% 162689 169309 ++
    (String.ofList recordCode ++
    (policy_text% 170346 181321 ++
    (String.ofList assumptionSetsCode ++
    (policy_text% 184369 184949 ++
    (String.ofList assumptionSetsFromCode ++
    (policy_text% 186212 188976 ++
    (String.ofList Dispatch.listCode ++
    (policy_text% 190715 191099 ++
    (String.ofList referenceListCode ++
    (policy_text% 192025 193805 ++
    (String.ofList exactCode ++
    (policy_text% 194393 194930 ++
    (String.ofList Dispatch.effectsCode ++
    (policy_text% 195864 197219 ++
    (String.ofList Silver.LocalInput.Policy.Code.registry ++
    (policy_text% 199430 200061 ++
    (String.ofList Dispatch.nextCode ++
    (policy_text% 201920 202321 ++
    (String.ofList Dispatch.entryCode ++
    (policy_text% 202874 205654 ++
    (String.ofList Silver.LocalInput.Policy.Code.maps ++
    (policy_text% 207846 209276 ++
    (String.ofList timeCoverage ++
    (policy_text% 209976 209977 ++
    (String.ofList Silver.LocalInput.Policy.Code.presence ++
    (policy_text% 211016 224757 ++
    (String.ofList Silver.LocalInput.Policy.Code.objectHeader ++
    (policy_text% 226776 226777 ++
    (String.ofList Dispatch.fieldCode ++
    (policy_text% 229426 229427 ++
    (String.ofList Silver.LocalInput.Policy.Code.obligations ++
    (policy_text% 230033 465903 ++
    (String.ofList Silver.LocalInput.Policy.Code.application ++
    (policy_text% 466920 481907))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem shared_exact : Silver.Source.applicationPolicyBody = sharedPolicy := by
  kernel_exact (join
    (policy_chars% 0 1006)
    (policy_chars% 3929 5784)
    (policy_chars% 7589 52311)
    (policy_chars% 53443 53444)
    (policy_chars% 54849 55286)
    (policy_chars% 55908 60183)
    (policy_chars% 60604 60707)
    (policy_chars% 61936 61938)
    (policy_chars% 64856 66308)
    (policy_chars% 67331 70494)
    (policy_chars% 71935 88005)
    (policy_chars% 88399 89829)
    (policy_chars% 90239 98526)
    (policy_chars% 99373 115383)
    (policy_chars% 121273 121415)
    (policy_chars% 123219 123314)
    (policy_chars% 123774 124023)
    (policy_chars% 125756 125904)
    (policy_chars% 128779 130795)
    (policy_chars% 133425 136055)
    (policy_chars% 139948 142456)
    (policy_chars% 148265 148474)
    (policy_chars% 151339 154011)
    (policy_chars% 157545 159882)
    (policy_chars% 162689 169309)
    (policy_chars% 170346 181321)
    (policy_chars% 184369 184949)
    (policy_chars% 186212 188976)
    (policy_chars% 190715 191099)
    (policy_chars% 192025 193805)
    (policy_chars% 194393 194930)
    (policy_chars% 195864 197219)
    (policy_chars% 199430 200061)
    (policy_chars% 201920 202321)
    (policy_chars% 202874 205654)
    (policy_chars% 207846 209276)
    (policy_chars% 209976 209977)
    (policy_chars% 211016 224757)
    (policy_chars% 226776 226777)
    (policy_chars% 229426 229427)
    (policy_chars% 230033 465903)
    (policy_chars% 466920 481907))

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
  | .secondAction => driver_chars% "Metadata.Owns_Package (Item)\n                                 and then Item.Protected_Routine_Count >= 2"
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

def cellCode : ScalarWorkers.Report.Cell → List Char
  | .base d => d.render
  | .scalarUnit => driver_chars% "Metadata.Owns_Package (Item) and then Scalar (Item)"
  | .thirdClean => driver_chars% "Required.Third"
  | .worker first d => d.render ++
    (if first then [' '] else driver_chars% "\n                                 ") ++
    driver_chars% "and then not Computing (Item, " ++ (if first then ['1'] else ['2']) ++ [')']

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

   --  The scalar package has three protected operations followed by a
   --  single ordinary function. Only the caller of the entry computes.
   function Scalar (Item : Context) return Boolean is
     (Item.Workers.Count /= 0 and then Item.Protected_Routine_Count = "### ++ (toString recipe.actions).toList ++
  driver_chars% r###")
     with Global => null;
   function Computing (Item : Context; Index : Tasks.Worker_Index) return Boolean is
     (Scalar (Item) and then Index <= Item.Workers.Count and then Item.Workers.Items (Index).Target = "### ++ (toString recipe.take).toList ++
  driver_chars% r###")
     with Global => null;

   --  The unit owner denotes Main or the package, as selected by Scope.
   type Owner is (Other, Unit_Owner, Singleton, Action_1, Action_2, Action_3,
                  Scalar_Function, Worker_1, Worker_2);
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

   --  With --report=all an initialization or termination success also
   --  prevents Effects registration. The scalar entry, function and
   --  computing worker always have such witnesses. Check the other
   --  actions independently for accepted advisories.
   type Action_Effects is record
      First, Second, Third : Boolean := False;
   end record;
   No_Actions : constant Action_Effects := (others => False);

   function Complete (Seen : Claims; Item : Context; Required : Action_Effects) return Boolean is
     (Item.Workers.Count = 0 or else
        Seen = Claims'
               (Other      => (Effects => "### ++ cellCode (ScalarWorkers.Report.cell ⟨.other, .effects⟩) ++
  driver_chars% r###", AoRTE => "### ++ cellCode (ScalarWorkers.Report.cell ⟨.other, .aorte⟩) ++
  driver_chars% r###"),
                Unit_Owner => (Effects => "### ++ cellCode (ScalarWorkers.Report.cell ⟨.unit, .effects⟩) ++
  driver_chars% r###",
                               AoRTE => "### ++ cellCode (ScalarWorkers.Report.cell ⟨.unit, .aorte⟩) ++
  driver_chars% r###"),
                Singleton  => (Effects => "### ++ cellCode (ScalarWorkers.Report.cell ⟨.singleton, .effects⟩) ++
  driver_chars% r###", AoRTE => "### ++ cellCode (ScalarWorkers.Report.cell ⟨.singleton, .aorte⟩) ++
  driver_chars% r###"),
                Action_1   => (Effects => "### ++ cellCode (ScalarWorkers.Report.cell ⟨.action 1, .effects⟩) ++
  driver_chars% r###",
                               AoRTE => "### ++ cellCode (ScalarWorkers.Report.cell ⟨.action 1, .aorte⟩) ++
  driver_chars% r###"),
                Action_2   => (Effects => "### ++ cellCode (ScalarWorkers.Report.cell ⟨.action 2, .effects⟩) ++
  driver_chars% r###",
                               AoRTE => "### ++ cellCode (ScalarWorkers.Report.cell ⟨.action 2, .aorte⟩) ++
  driver_chars% r###"),
                Action_3   => (Effects => "### ++ cellCode (ScalarWorkers.Report.cell ⟨publisher, .effects⟩) ++
  driver_chars% r###",
                               AoRTE => "### ++ cellCode (ScalarWorkers.Report.cell ⟨publisher, .aorte⟩) ++
  driver_chars% r###"),
                Scalar_Function => (Effects => "### ++ cellCode (ScalarWorkers.Report.cell ⟨helper, .effects⟩) ++
  driver_chars% r###",
                                    AoRTE => "### ++ cellCode (ScalarWorkers.Report.cell ⟨helper, .aorte⟩) ++
  driver_chars% r###"),
                Worker_1   => (Effects => "### ++ cellCode (ScalarWorkers.Report.cell ⟨.worker 1, .effects⟩) ++
  driver_chars% r###",
                               AoRTE => "### ++ cellCode (ScalarWorkers.Report.cell ⟨.worker 1, .aorte⟩) ++
  driver_chars% r###"),
                Worker_2   => (Effects => "### ++ cellCode (ScalarWorkers.Report.cell ⟨.worker 2, .effects⟩) ++
  driver_chars% r###",
                               AoRTE => "### ++ cellCode (ScalarWorkers.Report.cell ⟨.worker 2, .aorte⟩) ++
  driver_chars% r###")))
     with Global => null;

   --  Only workers have outgoing application edges. The enclosing auditor
   --  checks the exact predicate set separately for each such claim.
   function Direct_Target (Caller, Callee : Owner; Item : Context) return Boolean is
     (Metadata.Owns_Package (Item)
      and then Caller in Worker_1 | Worker_2
      and then Item.Workers.Count >= "### ++ Slot.worker.render ++
  driver_chars% r###"
      and then (if Callee in Action_3 | Scalar_Function then
                  Computing (Item, "### ++ Slot.worker.render ++
  driver_chars% r###")
                else Callee in Action_1 | Action_2
                  and then Item.Workers.Items ("### ++ Slot.worker.render ++
  driver_chars% r###").Target =
                    "### ++ Slot.action.render ++
  driver_chars% r###"))
     with Global => null;
end Silver_Static_Task_Reports;
"###

def implementation : List Char :=
  driver_chars% r###"with Silver_Names;
with Silver_Scalars;

package body Silver_Static_Task_Reports with SPARK_Mode => On is
   package Packages renames Metadata.Packages;
   package Units renames Metadata.Units;
   use type Metadata.Ceiling_Assessment;
   use type Metadata.Functions.Scalar_Kind;
   use type Metadata.Procedures.Parameter_Mode;
   use type Silver_Scalars.Interval;
   use type Tasks.Scalar_Sites;
   use type Tasks.Periodic_Sites;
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
