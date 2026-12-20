module

public import Silver.LocalInputPolicyAudit
public import Silver.LocalInputPolicyTable
public meta import Silver.ProtectedToolLiterals

@[expose] public section
namespace Silver.LocalInput.Policy.Code

set_option maxRecDepth 100000

/-- The shared report policy is reconstructed together with the
existing task fragments in StaticTaskPolicySource.shared_exact. -/
def audit : List Char :=
  driver_chars% r###"   type Audit_Kind is
     (IO_Body, Libc_Interface, Argument_Body, Argv_Interface, Reader_Body, Input_Libc_Interface,
      Static_Main, Static_Eliminated, Argument_Main, Argument_Eliminated,
      Assigned_Main, Assigned_Eliminated, Selected_Main, Selected_Eliminated,
      "### ++ List.intercalate (driver_chars% ", ") (views.map view) ++
  driver_chars% r###");
   subtype Application_Audit is Audit_Kind range Static_Main .. Read_Reply_Main;
   subtype Input_Audit is Audit_Kind range Input_Eliminated .. Read_Reply_Main;

   --  GNATprove can omit either callee after static elimination. Check a
   --  single retained set consistently across the entity map and claims.
   function Read_Retained (Kind : Audit_Kind) return Boolean is
     (Kind in "### ++ retained View.read ++
  driver_chars% r###");
   function Reply_Retained (Kind : Audit_Kind) return Boolean is
     (Kind in "### ++ retained View.reply ++
  driver_chars% r###");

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
   Atom_silver_io_input_ads : constant String := "### ++ Table.literal File.spec.name ++
  driver_chars% r###";
   Read_Line_Name : constant String := "Read_Line";
   Atom_silver_input_libc_ads : constant String := "silver_input_libc.ads";"###

def domains : List Char :=
  driver_chars% r###"   subtype Entity_Kind is Natural range 0 .. 29 + Function_Bindings.Max_Functions +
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
   Main_Entity : constant Entity_Kind := 21;"###

def reference : List Char :=
  driver_chars% r###"   type Reference_Origin is
     (Library_Reference, Application_Claim, Application_Assumption, Application_Effects_Assumption);
   type Reference_Scope is record
      Origin : Reference_Origin := Library_Reference;
      Job : Audit_Kind := IO_Body;
      Owner : Entity_Kind := Unknown;
      Uses : Names.Operation_Set := (others => True);
   end record;
   Library_Scope : constant Reference_Scope := (others => <>);"###

def names : List Char :=
  driver_chars% r###"          elsif String_Equal (Text, Name, Atom_Silver_IO_Input) then "### ++ entity .inputPackage ++
  driver_chars% r###"
          elsif String_Equal (Text, Name, Atom_Silver_IO_Input_Read_Line) then "### ++ entity .readLine ++
  driver_chars% r###"
          elsif not Context.Enabled and then String_Equal (Text, Name, Atom_Silver_Input_Libc) then "### ++ entity .inputLibc ++
  driver_chars% r###"
          elsif not Context.Enabled and then String_Equal (Text, Name, Atom_Silver_Input_Libc_Read_Byte) then "### ++ entity .readByte

def flowList : List Char :=
  driver_chars% r###"   function Flow_List (Kind : Audit_Kind) return List_Kind is
     (case Kind is
        when Static_Main | Static_Eliminated => Binding_Diagnostics,
        when Argument_Main | Argument_Eliminated => Argument_Diagnostics,
        when Assigned_Main | Assigned_Eliminated | Input_Audit => Assignment_Diagnostics,
        when Reader_Body => Reader_Flow,
        when Selected_Main | Selected_Eliminated => Selected_Diagnostics,
        when others => Checks);"###

def readerPolicy : List Char :=
  driver_chars% r###"   function Reader_Policy (Text : String; Item, Entities : Span; Kind : List_Kind;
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
                  Source, Functions, Procedures, Context) = "### ++ entity .readLine ++
  driver_chars% r###"
               and then String_Equal (Text, Field_Spec (Text, Item, JSON_file), Reader.File (Site))
               and then String_Equal (Text, Field_Spec (Text, Item, JSON_rule), Reader.Rule (Site))
               and then String_Equal (Text, Field_Spec (Text, Field_Spec (Text, Item, JSON_message), JSON_text), Reader.Message (Site))
               and then String_Equal (Text, Field_Spec (Text, Item, JSON_severity), Atom_info)
               and then String_Equal (Text, Field_Spec (Text, Field_Spec (Text, Item, JSON_unproved_status), JSON_status), Atom_unknown)
               and then Field_Spec (Text, Item, JSON_justification) = Missing
               and then Field_Spec (Text, Item, JSON_justified) = Missing
               and then Field_Spec (Text, Item, JSON_suppressed) = Missing
               and then Field_Spec (Text, Item, JSON_annot_kind) = Missing
               and then Field_Spec (Text, Item, JSON_justif_msg) = Missing));"###

def registry : List Char :=
  driver_chars% r###"   type Input_Claim is (Elaboration, Reader_Safety, Reader_Post, Main_Safety, Main_Effects);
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
     (if Owner = Input_Package then "### ++ slot .elaboration ++
  driver_chars% r###"
      elsif Owner = Read_Line then (if Post then "### ++ slot .readerPost ++
  driver_chars% r###" else "### ++ slot .readerSafety ++
  driver_chars% r###")
      elsif Effects then "### ++ slot .mainEffects ++
  driver_chars% r###" else "### ++ slot .mainSafety ++
  driver_chars% r###");

   function Fresh_Claim
     (Seen : Claim_Registry; Kind : Audit_Kind; Owner : Entity_Kind; Effects, Post : Boolean;
      Context : Application_Context) return Boolean is
     (if Kind in "### ++ selected ++
  driver_chars% r###" then not Seen.Input (Claim_Index (Owner, Effects, Post))
      else Task_Reports.Fresh (Seen.Tasks, Task_Owner (Owner), Effects, Context));

   function Add_Claim
     (Seen : Claim_Registry; Kind : Audit_Kind; Owner : Entity_Kind; Effects, Post : Boolean;
      Context : Application_Context) return Claim_Registry is
     (if Kind in "### ++ selected ++
  driver_chars% r###" then
        (Seen with delta Input => (Seen.Input with delta Claim_Index (Owner, Effects, Post) => True))
      else (Seen with delta Tasks => Task_Reports.Add (Seen.Tasks, Task_Owner (Owner), Effects, Context)));

   function Claims_Complete
     (Seen : Claim_Registry; Kind : Audit_Kind; Context : Application_Context;
      Required : Claim_Needs) return Boolean is
     (if Kind = Reader_Body then Seen.Input ("### ++ slot .elaboration ++
  driver_chars% r###") and then Seen.Input ("### ++ slot .readerSafety ++
  driver_chars% r###")
        and then Seen.Input ("### ++ slot .readerPost ++
  driver_chars% r###")
      elsif Kind in Input_Audit then
        Seen.Input ("### ++ slot .mainSafety ++
  driver_chars% r###") = Required.Main_Safety
        and then Seen.Input ("### ++ slot .mainEffects ++
  driver_chars% r###") = Required.Main_Effects
        and then (Kind = "### ++ view .eliminated ++
  driver_chars% r###" or else Required.Main_Safety or else Required.Main_Effects)
      else Task_Reports.Complete (Seen.Tasks, Context, Required.Actions));"###

def maps : List Char :=
  driver_chars% r###"   function Expected_Entity (Name : Entity_Kind; Kind : Audit_Kind;
      Functions : Function_Metadata; Procedures : Procedure_Metadata)
     return Boolean is
     (case Kind is
        when IO_Body => Name in IO_Package | Put_Line | Put | Put_Byte | Flush | Set_Exit_Status,
        when Libc_Interface => Name in Libc_Package | Put_Byte | Flush | Set_Exit_Status,
        when Argument_Body => Name in Arguments_Package | Input_Is_Valid | First_Or_Default
          | Reject | Is_Message | Set_Exit_Status | Argument_Count | Argument,
        when Argv_Interface => Name in Runtime_Package | Argument_Count | Argument | Runtime_Exit_Status,
        when Reader_Body => Name in "### ++ members Job.reader.expected ++
  driver_chars% r###",
        when Input_Libc_Interface => Name in "### ++ members Job.libc.expected ++
  driver_chars% r###",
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
        when Reader_Body => (if Name in "### ++ coverage .reader .all ++
  driver_chars% r###" then Atom_all else Atom_Empty),
        when Input_Libc_Interface =>
          (if Name = "### ++ coverage .libc .all ++
  driver_chars% r###" then Atom_all
           elsif Name = "### ++ coverage .libc .spec ++
  driver_chars% r###" then Atom_spec else Atom_Empty),
        when Application_Audit =>
          (if Name in Protected_Entity | Worker_Entity or else Is_Application_Entity (Name, Functions, Procedures)
           then Atom_all else Atom_Empty));"###

def presence : List Char :=
  driver_chars% r###"      elsif Kind in Application_Audit and then Name in Worker_Entity then not Seen
      elsif Kind in Application_Audit and then Name = Protected_Entity then
        Seen = (Application_Metadata.Owns_Package (Context) and then Context.Protected_Object /= Packages.No_Name)
      elsif Coverage then Seen =
        (Expected_Coverage (Name, Kind, Functions, Procedures)'Length > 0)
      elsif Kind in Input_Audit then
        (if Name = "### ++ entity .readLine ++
  driver_chars% r###" then Seen = Read_Retained (Kind)
         elsif Name = "### ++ entity .putLine ++
  driver_chars% r###" then Seen = Reply_Retained (Kind)
           and then (if Seen then Context.Owner_Direct_Uses (Names.Output_Call))
         else Seen = (Name = "### ++ entity .main ++
  driver_chars% r###"))
      elsif Kind in Application_Audit and then Is_Imported_Routine (Name, Context) then True
      elsif Kind in Application_Audit and then Name in Put_Line | Put | First_Or_Default | Input_Is_Valid | Reject then
        Runtime_Presence (Runtime_Operation (Name), Seen, Kind, Procedures, Context)
      else Seen = Expected_Entity (Name, Kind, Functions, Procedures));"###

def objectHeader : List Char :=
  driver_chars% r###"   function Object_Policy (Text : String; Object : Span; Kind : Audit_Kind;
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
        and then Map_Spec (Text, Field_Spec (Text, Object, JSON_spark), Entities, Kind, True, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context)"###

def obligations : List Char :=
  driver_chars% r###"        and then (if Kind = Input_Libc_Interface then
            Empty_Array_Spec (Text, Field_Spec (Text, Object, JSON_flow))
            and then Empty_Array_Spec (Text, Field_Spec (Text, Object, JSON_proof))
          elsif Kind = Reader_Body then
            (for all I in Reader_Flow_Witness => List_Spec
              (Text, Field_Spec (Text, Object, JSON_flow), Entities, I, Source, Functions, Procedures, Context))
            and then (for all I in Reader_Proof_Witness => List_Spec
              (Text, Field_Spec (Text, Object, JSON_proof), Entities, I, Source, Functions, Procedures, Context))"###

def application : List Char :=
  driver_chars% r###"   function Runtime_Report_Policy (Report : String; Kind : Report_Kind)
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
      or else Report_Policy (Report, Audit_Of (Kind, True), Source, Functions, Procedures, Context)));"###

end Silver.LocalInput.Policy.Code
