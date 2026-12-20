module

public import Silver.DriverSource
public import Silver.ProofFailure
public import Silver.LocalInputRoute
public import Silver.AssessmentSource
public import Silver.ApplicationReportMetadataSource
public import Silver.ProtectedToolRoute
public import Silver.ProtectedToolReceipt
public import Silver.ProtectedWhyNativeWord
public meta import Silver.ProtectedToolLiterals
public meta import Silver.CertificateWitness

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Gate

def Arguments.render (indent : List Char) (args : Arguments) : List Char :=
  indent ++ driver_chars% "Silver_Diagnostics.Line (\"Accepted: silver.\");\n" ++
  indent ++ driver_chars% "if Command /= \"check\" then\n" ++
  indent ++ driver_chars% "   Compile (" ++ Operand.source.expression ++ driver_chars% ", True, Command = \"run\",\n" ++
  indent ++ driver_chars% "     Skip_Arguments, Sources," ++
    (match args with
     | .finite => driver_chars% " Analysis"
     | .persistent =>
       ['\n'] ++ indent ++ driver_chars% "     (Accepted => True, Package_Info => Tasks.Package_Info, others => <>),\n" ++
       indent ++ driver_chars% "     " ++ args.workers.render) ++
  driver_chars% ");\n" ++ indent ++ driver_chars% "end if;\n"

def Selection.render (s : Selection) : List Char :=
  driver_chars% "                  if Analysis.Accepted then\n" ++
  s.accepted.render (driver_chars% "                     ") ++ driver_chars% r###"                  else
                     declare
                        Tasks : constant Silver_Output_Profile.Task_Inventory :=
                          Silver_Output_Profile.Inspect_Tasks (Sources);
                     begin
                        if "### ++ s.empty.render .inspected ++ driver_chars% r###" then
                           Failure ("Rejected: application sources are outside the Silver catalogue.", 2);
                           return;
                        end if;
"### ++ s.fallback.render (driver_chars% "                        ") ++
  driver_chars% "                     end;\n                  end if;\n"

def TaskCall.render (call : TaskCall) : List Char :=
  driver_chars% "Silver_Static_Task_Evidence.Assess\n              (Report_Directory => Directory & " ++
  quoted ('/' :: call.folder.toList) ++ driver_chars% ", Package_Stem => " ++ stemArgument.spelling ++
  driver_chars% ",\n               Source => " ++ call.source.name ++ driver_chars% ", Info => " ++ call.info.name ++
  driver_chars% ", Workers => " ++ call.workers.render ++ driver_chars% ",\n               Complete => " ++
  evidenceFlag ++ driver_chars% ");\n"

def TaskArm.render (p : Program) (arm : TaskArm) : List Char :=
  driver_chars% "         if " ++ arm.enabled.render .formal ++ driver_chars% r###" then
            --  Assess every direct worker call site. The package report
            --  owns the task and timing checks. Null Main has no call.
            "### ++ arm.call.render ++ driver_chars% "            if not " ++ evidenceFlag ++
  driver_chars% r###" then
               Failure ("Verification failure for admitted Silver: incomplete task-call evidence.");
               return;
            end if;
            "### ++ arm.destination.field ++ driver_chars% " := Package_Reports." ++ status arm.value ++
  driver_chars% ";\n         elsif " ++ Test.protectedMode.spelling ++ driver_chars% " then\n" ++
  p.protectedBody.flatMap (Statement.render (driver_chars% "            ")) ++
  driver_chars% "         end if;\n"

end Gate

/-- Exact original control blocks interpreted by Stage.requestsWith. Each
block returns before the next stage on a failed executable guard. -/
noncomputable def Stage.render (gate : Gate.Program) : Stage → List Char
  | .packageFiles => driver_chars% r###"         if Package_Mode then
            if not Valid_Path (Specification_Snapshot) or else not Valid_Path (Body_Snapshot)
              or else not Valid_Path (Package_Report_Name)
              or else (Protected_Mode and then not Valid_Path (Configuration_Path))
            then
               Failure ("Infrastructure error: package snapshot path is too long.");
               return;
            end if;
            Write_Package_Sources;
            if Success then Same_Package_Sources; end if;
            Initial_Package_Matched := Success and then Package_Sources_Matched;
            if not Success then
               Failure ("Infrastructure error: cannot create identical package snapshots.");
               return;
            end if;
         end if;
"###
  | .mainFile => driver_chars% r###"         Write_File (Snapshot, Main_Source, Success);
         Source_Written := Success and then Write_Closed
           and then Written_Count = Main_Source'Length
           and then Written_Bytes (1 .. Written_Count) = Main_Source;
         if Success then
            Same_Source (Snapshot, Main_Source, Observed, Observed_Last, Success);
         end if;
         Initial_Source_Matched := Success
           and then Observed (1 .. Observed_Last) = Main_Source;
         if not Success then
            Failure ("Infrastructure error: cannot create an identical source snapshot.");
            return;
         end if;
"###
  | .capture => driver_chars% r###"         if Output_Mode then
            Silver_Libraries.Capture_And_Snapshot (Directory, Library_Sources, Success, Input_Mode);
            --  The verified helper reports success only after capturing, writing
            --  and rereading the selected library byte sequences.
            Initial_Libraries_Matched := Success
              and then Silver_Libraries.Same_Bytes
                (Silver_Libraries.Checked, Library_Sources)
              and then Silver_Libraries.Bound_To_Compiler (Library_Sources, Input_Mode);
            if not Success then
               Failure ("Infrastructure error: cannot create identical runtime library snapshots.");
               return;
            end if;
         end if;
"###
  | .project => driver_chars% r###"         Write_File (Project, Project_Text, Success);
         Project_Written := Success and then Write_Closed
           and then Written_Count = Project_Text'Length
           and then Written_Bytes (1 .. Written_Count) = Project_Text;
         if not Success then
            Failure ("Infrastructure error: cannot write project file.");
            return;
         end if;

"###
  | .prove => ProofFailure.branch.render
  | .packageReport => driver_chars% r###"         if Package_Mode then
            Read_Package_Proof;
            if not Package_Evidence_Complete then
               Failure ("Verification failure for admitted Silver: missing or incomplete package evidence.");
               return;
            end if;
         end if;
"###
  | .assess => Gate.taskArm.render gate
  | .mainReport => gate.renderMain
  | .libraryReports => driver_chars% r###"         if Output_Mode then
            Silver_Libraries.Check_Proof_Evidence (Directory, Runtime_Evidence_Complete, Input_Mode);
            if not Runtime_Evidence_Complete then
               Failure ("Verification failure for admitted Silver: missing or incomplete runtime library evidence.");
               return;
            end if;
            Silver_Libraries.Same_Sources (Directory, Library_Sources, Success, Input_Mode);
            --  Same_Sources' successful-return contract establishes exact equality.
            Proof_Libraries_Matched := Success
              and then Silver_Libraries.Same_Bytes
                (Silver_Libraries.Checked, Library_Sources)
              and then Silver_Libraries.Bound_To_Compiler (Library_Sources, Input_Mode);
            if not Success then
               Failure ("Infrastructure error: runtime library changed during verification.");
               return;
            end if;
         end if;
"###
  | .proofPackage => driver_chars% r###"         if Package_Mode then
            Same_Package_Sources;
            Proof_Package_Matched := Success and then Package_Sources_Matched;
            if not Success then
               Failure ("Infrastructure error: package source changed during verification.");
               return;
            end if;
         end if;
"###
  | .proofMain => driver_chars% r###"         Same_Source (Snapshot, Main_Source, Observed, Observed_Last, Success);
         Proof_Source_Matched := Success
           and then Observed (1 .. Observed_Last) = Main_Source;
         if not Success then
            Failure ("Infrastructure error: source changed during verification.");
            return;
         end if;
"###
  | .build => driver_chars% r###"         Build;
         if not Success then
            Failure ("Compilation failure for admitted Silver: toolchain or implementation defect.");
            return;
         end if;
"###
  | .buildPackage => driver_chars% r###"         if Package_Mode then
            Same_Package_Sources;
            Build_Package_Matched := Success and then Package_Sources_Matched;
            if not Success then
               Failure ("Infrastructure error: package source changed during compilation.");
               return;
            end if;
         end if;
"###
  | .buildMain => driver_chars% r###"         Same_Source (Snapshot, Main_Source, Observed, Observed_Last, Success);
         if not Success then
            Failure ("Infrastructure error: source changed during compilation.");
            return;
         end if;
"###
  | .buildLibraries => driver_chars% r###"         if Output_Mode then
            Silver_Libraries.Same_Sources (Directory, Library_Sources, Success, Input_Mode);
            Build_Libraries_Matched := Success
              and then Silver_Libraries.Same_Bytes
                (Silver_Libraries.Checked, Library_Sources)
              and then Silver_Libraries.Bound_To_Compiler (Library_Sources, Input_Mode);
            if not Success then
               Failure ("Infrastructure error: runtime library changed during compilation.");
               return;
            end if;
         end if;
"###
  | .publish => driver_chars% r###"         Publish;
"###

/-- Reconstruct all declarations, including the surrounding driver,
guards, command wrappers and Compile invocation. The four concatenation
trees are shared with the external tool inputs. -/
noncomputable def driverWith (gate : Gate.Program) : List Char :=
  driver_chars% r###"with Ada.Command_Line;
with Ada.Text_IO;
with Interfaces.C;
with Silver_Runtime;
with Silver_Platform;
with Silver_Profile;
with Silver_Reports;
with Silver_Library_Reports;
with Silver_Build;
with Silver_Output_Profile;
with Silver_Input_Profile;
with Silver_Libraries;
with Silver_Catalogue;
with Silver_Numbers;
with Silver_Report_Storage;
with Silver_Protected_Report_Evidence;
with Silver_Static_Tasks;
with Silver_Static_Task_Evidence;
with Silver_Report_Reader;
with Silver_Report_Projection_Audit;
with Silver_Application_Units;
with Silver_Package_Bindings;
with Silver_Application_Report_Metadata;
with Silver_Names;
with Silver_Diagnostics;

procedure Silver with SPARK_Mode => On is
   use Ada.Text_IO;
   use Silver_Platform;
   package Units renames Silver_Application_Units;
   package Package_Reports renames Silver_Application_Report_Metadata;
   use type Package_Reports.Ceiling_Assessment;
   use type Silver_Output_Profile.Analysis_Result;
   use type Silver_Input_Profile.Analysis_Result;
   use type Silver_Static_Tasks.Topology;
   use type Units.Span_Array;

   procedure Failure (Message : String; Status : Ada.Command_Line.Exit_Status := 3)
   is
   begin
      Silver_Runtime.Set_Exit_Status (Status);
      Silver_Diagnostics.Line (Message);
   end Failure;

   function Valid_Command (Command : String) return Boolean is
     (Command'Length in 1 .. 16_384
      and then (for all Item of Command => Item /= Character'Val (0)));

   procedure Execute (Command : String; Success : out Boolean)
     with Post => (Runtime => (if not Valid_Command (Command) then not Success),
       Static => (if Valid_Command (Command) then
       Command_Length = Command'Length
       and then Command_Text (1 .. Command_Length) = Command
       and then Success = Interfaces.C."=" (Command_Status, 0)))
   is
   begin
      if not Valid_Command (Command) then
         Success := False;
         return;
      end if;
      Run (Command, Success);
   end Execute;

   procedure Same_Source
     (Name, Expected : String; Observed : out String;
      Last : out Natural; Success : out Boolean)
     with Pre => Valid_Path (Name) and then Observed'First = 1
       and then Observed'Length = Silver_Profile.Max_Source_Length,
       Post => (Runtime => Last <= Observed'Length
         and then (if Success then
           Observed (Observed'First .. Last) = Expected),
         Static => (if Success then Read_Ended and then Read_Closed
           and then Last = Read_Count
           and then Read_Bytes (1 .. Read_Count) = Expected))
   is
      Too_Long : Boolean;
   begin
      Read_File (Name, Observed, Last, Too_Long, Success);
      Success := Success and then not Too_Long
        and then Observed (Observed'First .. Last) = Expected;
   end Same_Source;

   function Lower_Name (Name : String) return String
     with Global => null,
       Pre => Name'Length <= Silver_Profile.Max_Source_Length,
       Post => Lower_Name'Result'First = 1
         and then Lower_Name'Result'Length = Name'Length
         and then (for all I in Lower_Name'Result'Range =>
           Lower_Name'Result (I) = Silver_Profile.Lowercase
             (Name (Name'First + (I - 1))))
   is
      Result : constant String (1 .. Name'Length) :=
        (for I in 1 .. Name'Length =>
           Silver_Profile.Lowercase (Name (Name'First + (I - 1))));
   begin
      return Result;
   end Lower_Name;

   function Sibling_Prefix (Name : String) return String
     with Global => null,
       Pre => Name'First = 1 and then Valid_Path (Name),
       Post => Sibling_Prefix'Result'First = 1
         and then Sibling_Prefix'Result'Length <= Name'Length
         and then Sibling_Prefix'Result = Name (Name'First .. Sibling_Prefix'Result'Length)
         and then (for all I in Sibling_Prefix'Result'Length + 1 .. Name'Last => Name (I) /= '/')
         and then (if Sibling_Prefix'Result'Length > 0 then
           Sibling_Prefix'Result (Sibling_Prefix'Result'Last) = '/')
   is
   begin
      for I in reverse Name'Range loop
         pragma Loop_Invariant (for all J in I + 1 .. Name'Last => Name (J) /= '/');
         if Name (I) = '/' then
            return Name (Name'First .. I);
         end if;
      end loop;
      return "";
   end Sibling_Prefix;

   --  The persistent reading retains the worker inventory separately
   --  from the finite analysis. Its only Main statement is null.
   function Original_Application
     (Sources : Units.Bundle; Analysis : Silver_Output_Profile.Analysis_Result;
      Workers : Silver_Static_Tasks.Topology) return Boolean is
     (if "### ++ Gate.CountTest.zero.render .formal ++ driver_chars% r###" then Analysis = Silver_Output_Profile.Analyze_Model (Sources)
      else Workers = Silver_Output_Profile.Inspect_Tasks (Sources).Workers
        and then Analysis = (Accepted => True,
          Package_Info => Silver_Output_Profile.Inspect_Tasks (Sources).Package_Info,
          others => <>))
     with Ghost => Static, Global => null;

   procedure Compile
     (Source : String; Output_Mode, Run_After : Boolean; Skip_Arguments : Natural;
      Sources : Units.Bundle := (others => <>);
      Analysis : Silver_Output_Profile.Analysis_Result := Silver_Output_Profile.Invalid_Analysis;
      Workers : Silver_Static_Tasks.Topology := "### ++ Gate.Arguments.finite.workers.render ++ driver_chars% r###";
      Interactive : Silver_Input_Profile.Analysis_Result := Silver_Input_Profile.Invalid_Analysis)
     with Pre => (Runtime => Source'Length <= Silver_Profile.Max_Source_Length
                    and then Skip_Arguments <= Silver_Runtime.Argument_Count
                    and then (if Interactive.Accepted then Output_Mode and then not Analysis.Accepted)
                    and then (if "### ++ Gate.taskArm.enabled.render .formal ++ driver_chars% r###" then Analysis.Accepted)
                    and then (if Analysis.Accepted then
                      Output_Mode and then Units.Valid (Sources)
                      and then Source = Sources.Pool (1 .. Sources.Used)
                      and then Analysis.Package_Info.Units = Sources.Units
                      and then Silver_Package_Bindings.Complete_Metadata
                        (Source, Analysis.Package_Info))
                    and then (if not Output_Mode then Silver_Profile.Is_Member (Source)),
                  Static => (if Analysis.Accepted then
                      Original_Application (Sources, Analysis, Workers)
                    elsif Interactive.Accepted then Interactive = Silver_Input_Profile.Analyze_Model (Source)
                    elsif Output_Mode then Silver_Output_Profile.Is_Member (Source)
                    else Silver_Profile.Is_Member (Source)))
   is
      Directory : Workspace_Path;
      Success : Boolean;
   begin
      Create_Workspace (Directory, Success);
      if not Success then
         Failure ("Infrastructure error: cannot create a fresh build directory.");
         return;
      end if;

      declare
         Package_Mode : constant Boolean := Analysis.Accepted;
         Input_Mode : constant Boolean := Interactive.Accepted;
         Protected_Mode : constant Boolean := Package_Mode and then Analysis.Package_Info.Protected_Object.First /= 0;
         Main_Source : constant String :=
           (if Package_Mode then Units.Unit_Source (Sources, Units.Main_Body) else Source);
         Package_Name : constant String :=
           (if Package_Mode then Lower_Name ("### ++ Gate.Operand.source.name ++
  driver_chars% "\n             (" ++ Gate.Operand.info.name ++ driver_chars% ".Name_First .. " ++
  Gate.Operand.info.name ++ driver_chars% r###".Name_After - 1)) else "");
         "### ++ Field.packageStem.spelling ++ driver_chars% r###" : constant String := Package_Reports.Package_Stem (Package_Name);
         Package_Context : constant Package_Reports.Context :=
           (if Package_Mode then
              (Package_Reports.For_Package ("### ++ Gate.Operand.info.name ++
  driver_chars% ") with delta Workers => " ++ Gate.packageWorkers.render ++ driver_chars% r###")
            else Package_Reports.Empty_Context);
         "### ++ Gate.evidenceFlag ++ driver_chars% " : Boolean := " ++
  Gate.evidenceInitial.render .formal ++ driver_chars% r###";
         Package_Functions : constant Silver_Library_Reports.Function_Metadata :=
           Package_Reports.Owned_Functions (Analysis.Package_Info);
         Package_Procedures : constant Silver_Library_Reports.Procedure_Metadata :=
           Package_Reports.Owned_Procedures (Analysis.Package_Info);
         "### ++ Gate.Operand.functions.declaration
    (driver_chars% "Silver_Library_Reports.Function_Metadata")
    (driver_chars% "Silver_Library_Reports.Empty_Functions")
    (driver_chars% "Silver_Output_Profile.Local_Functions (Source)") ++
  driver_chars% "\n         " ++ Gate.Operand.procedures.declaration
    (driver_chars% "Silver_Library_Reports.Procedure_Metadata")
    (driver_chars% "Silver_Library_Reports.Empty_Procedures")
    (driver_chars% "Silver_Output_Profile.Local_Procedures (Source)") ++
  driver_chars% "\n         " ++ Gate.Operand.ownUses.declaration
    (driver_chars% "Silver_Names.Operation_Set")
    ((driver_chars% "(Silver_Names.Output_Call => ") ++ Interactive.route.replies.render ++
      (driver_chars% ", others => False)"))
    (driver_chars% "Silver_Output_Profile.Direct_Uses (Source, Include_Local_Procedures => False)") ++
  driver_chars% r###"
         Base_Main_Context : constant Package_Reports.Context :=
           (if Package_Mode then Package_Reports.For_Main ("### ++ Gate.Operand.info.name ++
  driver_chars% r###") else Package_Reports.Empty_Context);
         "### ++ Gate.ContextSlot.main.name ++ driver_chars% r###" : Package_Reports.Context :=
           (Base_Main_Context with delta Workers => "### ++ Gate.mainWorkers.render ++
  driver_chars% ", With_Input => Input_Mode,\n              Owner_Direct_Uses => " ++ Gate.Operand.ownUses.name ++
  driver_chars% ",\n              Direct_Uses => (if Package_Mode then " ++ Gate.Operand.directUses.expression ++
  driver_chars% r###"
                else Package_Reports.Procedures.Unit_Uses (Main_Own_Uses, Procedures)),
              IO_Loaded => (if Package_Mode then Analysis.Main_IO_Loaded else Output_Mode));
         Argument_Mode : constant Boolean :=
           (if Package_Mode then Analysis.Uses_Arguments
            else not Input_Mode and then Silver_Output_Profile.Uses_Arguments (Source));
         Assignment_Mode : constant Boolean :=
           (if Package_Mode then Analysis.Uses_Assignment
            else Input_Mode or else Silver_Output_Profile.Uses_Assignment (Source));
         Application_Kind : constant Silver_Library_Reports.Application_Kind :=
           (if Argument_Mode then
              (if Assignment_Mode then Silver_Library_Reports.Selected_Output
               else Silver_Library_Reports.Argument_Output)
            elsif Assignment_Mode then Silver_Library_Reports.Assigned_Output
            else Silver_Library_Reports.Static_Output);
         Package_Kind : constant Silver_Library_Reports.Application_Kind :=
           (if Analysis.Package_Info.Assigned then Silver_Library_Reports.Assigned_Output
            else Silver_Library_Reports.Static_Output);
         Snapshot : constant String := Directory & "/main.adb";
         Specification_Snapshot : constant String := Directory & "/" & Package_Stem & ".ads";
         Body_Snapshot : constant String := Directory & "/" & Package_Stem & ".adb";
         Package_Report_Name : constant String := Directory & "/obj/gnatprove/" & Package_Stem & "~1.spark";
         Project : constant String := Directory & "/program.gpr";
"### ++
  driver_chars% r###"         Configuration_Name : constant String := "### ++ quoted configurationChars ++
  driver_chars% r###";
         Configuration_Path : constant String := Directory & "/" & Configuration_Name;
         Report_Name : constant String := Directory & "/"### ++ Gate.mainFile.toList ++ driver_chars% r###"";
         Executable : constant String := Directory & "/bin/main";
         --  Bootstrap quotes the fixed installation path. mkdtemp supplies
         --  only the checked six-character alphanumeric suffix below.
         Shell_Directory : constant String :=
           Silver_Build.Quoted_Root_Directory & "/program-"
           & Directory (Directory'Last - 5 .. Directory'Last);
         LF : constant Character := Character'Val (10);
         Configuration_Text : constant String :=
           "### ++ adc.render ++
  driver_chars% r###";
         Project_Text : constant String :=
           "### ++ gpr.render ++
  driver_chars% r###";
         --  One worker fits even a one-CPU managed test share. The native
         --  tools' automatic job count can exceed inherited CPU affinity.
         Proof_Command : constant String :=
           "### ++ proofCommand.render ++
  driver_chars% r###";
         --  The pinned native frontend must not replace a variable by an
         --  inner guard's value while losing its enclosing path facts.
         --  -gnatdM disables that optimization; runtime checks stay enabled.
         --  Apply it only to native compilation, not GNATprove's frontend.
         Build_Command : constant String :=
           "### ++ buildCommand.render ++
  driver_chars% r###";
         Observed : String (1 .. Silver_Profile.Max_Source_Length) :=
           (others => Character'Val (0));
         Observed_Last : Natural := 0;
         Report : String renames Silver_Report_Storage.Bytes;
         Report_Last : Natural;
         Report_Read : Boolean;
         Report_Too_Long : Boolean;
         Report_Complete : Boolean;
         Library_Sources : Silver_Libraries.Source_Set :=
           (Bytes => (others => (others => Character'Val (0))), Lengths => (others => 0));
         Runtime_Evidence_Complete : Boolean := False;
         Package_Evidence_Complete : Boolean := not Package_Mode;
         Package_Sources_Written : Boolean := not Package_Mode with Ghost => Static;
         Package_Sources_Matched : Boolean := not Package_Mode with Ghost => Static;
         Initial_Package_Matched, Proof_Package_Matched, Build_Package_Matched : Boolean :=
           not Package_Mode with Ghost => Static;
         Raw_Package_Report : Silver_Report_Reader.Model.Byte_Sequences.Sequence :=
           Silver_Report_Reader.Model.Byte_Sequences.Empty_Sequence with Ghost => Static;
         Package_Report_Read_Complete : Boolean := False with Ghost => Static;
         Package_Projected_Accepted : Boolean := False with Ghost => Static;
         Initial_Libraries_Matched, Proof_Libraries_Matched, Build_Libraries_Matched : Boolean := False
           with Ghost => Static;

         --  Past observations are recorded from actual return values and
         --  returned bytes. They never decide executable control flow.
         Source_Written : Boolean with Ghost => Static;
         Initial_Source_Matched : Boolean with Ghost => Static;
         Project_Written : Boolean with Ghost => Static;
         Proof_Returned_Success : Boolean with Ghost => Static;
         Proof_Command_Matched : Boolean with Ghost => Static;
         Proof_Source_Matched : Boolean with Ghost => Static;
         Build_Returned_Success : Boolean with Ghost => Static;
         Build_Command_Matched : Boolean with Ghost => Static;

         Raw_Application_Report : Silver_Report_Reader.Model.Byte_Sequences.Sequence with Ghost => Static;
         Application_Report_Read_Complete : Boolean with Ghost => Static;

         procedure Same_Package_Sources
           with Pre => Package_Mode and then Units.Valid (Sources)
             and then Valid_Path (Specification_Snapshot) and then Valid_Path (Body_Snapshot)
             and then (if Protected_Mode then Valid_Path (Configuration_Path)),
             Post => (Static => Package_Sources_Matched = Success)
         is
            Package_Observed : Units.Source_Buffer;
            Package_Last : Natural;
            Spec_Matched : Boolean with Ghost => Static;
         begin
            Package_Sources_Matched := False;
            Same_Source (Specification_Snapshot,
              Units.Unit_Source (Sources, Units.Package_Specification),
              Package_Observed, Package_Last, Success);
            Spec_Matched := Success and then Read_Ended and then Read_Closed
              and then Package_Observed (1 .. Package_Last) = Read_Bytes (1 .. Read_Count)
              and then Read_Bytes (1 .. Read_Count) =
                Units.Unit_Source (Sources, Units.Package_Specification);
            if not Success then return; end if;
            Same_Source (Body_Snapshot, Units.Unit_Source (Sources, Units.Package_Body),
              Package_Observed, Package_Last, Success);
            Package_Sources_Matched := Spec_Matched and then Success
              and then Read_Ended and then Read_Closed
              and then Package_Observed (1 .. Package_Last) = Read_Bytes (1 .. Read_Count)
              and then Read_Bytes (1 .. Read_Count) = Units.Unit_Source (Sources, Units.Package_Body);
            if Protected_Mode and then Success then
               Same_Source (Configuration_Path, Configuration_Text, Package_Observed, Package_Last, Success);
               Package_Sources_Matched := Package_Sources_Matched and then Success
                 and then Read_Ended and then Read_Closed
                 and then Package_Observed (1 .. Package_Last) = Read_Bytes (1 .. Read_Count)
                 and then Read_Bytes (1 .. Read_Count) = Configuration_Text;
            end if;
         end Same_Package_Sources;

         procedure Write_Package_Sources
           with Pre => Package_Mode and then Units.Valid (Sources)
             and then Valid_Path (Specification_Snapshot) and then Valid_Path (Body_Snapshot)
             and then (if Protected_Mode then Valid_Path (Configuration_Path)),
             Post => (Static => Package_Sources_Written = Success)
         is
            Spec_Written : Boolean with Ghost => Static;
         begin
            Package_Sources_Written := False;
            Write_File (Specification_Snapshot,
              Units.Unit_Source (Sources, Units.Package_Specification), Success);
            Spec_Written := Success and then Write_Closed
              and then Written_Bytes (1 .. Written_Count) =
                Units.Unit_Source (Sources, Units.Package_Specification);
            if not Success then return; end if;
            Write_File (Body_Snapshot, Units.Unit_Source (Sources, Units.Package_Body), Success);
            Package_Sources_Written := Spec_Written and then Success and then Write_Closed
              and then Written_Bytes (1 .. Written_Count) = Units.Unit_Source (Sources, Units.Package_Body);
            if Protected_Mode and then Success then
               Write_File (Configuration_Path, Configuration_Text, Success);
               Package_Sources_Written := Package_Sources_Written and then Success and then Write_Closed
                 and then Written_Bytes (1 .. Written_Count) = Configuration_Text;
            end if;
         end Write_Package_Sources;

         --  Audit the package first. The Main audit can then reuse storage while
         --  its unchanged buffer-based postconditions remain available to Build.
         procedure Read_Package_Proof
           with Pre => Package_Mode and then Valid_Path (Package_Report_Name),
             Post => (Static => (if Package_Evidence_Complete then
               Package_Report_Read_Complete and then Package_Projected_Accepted
               and then Silver_Library_Reports.Unbounded_Application_Report_Policy
                 (Raw_Package_Report, Package_Kind, Source, Package_Functions,
                  Package_Procedures, Package_Context)))
         is
            Package_Last : Natural;
            Package_Too_Long, Package_Read : Boolean;
         begin
            Package_Evidence_Complete := False;
            Package_Report_Read_Complete := False;
            Package_Projected_Accepted := False;
            Silver_Report_Reader.Read_Report
              (Package_Report_Name, Report, Package_Last, Package_Too_Long, Package_Read);
            if Package_Read and then not Package_Too_Long then
               Silver_Report_Projection_Audit.Application
                 (Silver_Report_Reader.Raw_Bytes, Silver_Report_Reader.Projected_Bytes,
                  Silver_Report_Reader.Report_State, Report, Package_Last, Package_Kind,
                  Source, Package_Functions, Package_Procedures, Package_Context);
               Raw_Package_Report := Silver_Report_Reader.Raw_Bytes;
               Package_Report_Read_Complete :=
                 Silver_Report_Reader.Report_Ended and then Silver_Report_Reader.Report_Closed;
               Package_Evidence_Complete := Silver_Library_Reports.Complete_Application_Proof
                 (Report (1 .. Package_Last), Package_Kind, Source,
                  Package_Functions, Package_Procedures, Package_Context);
               Package_Projected_Accepted := Silver_Library_Reports.Application_Report_Policy
                 (Report (1 .. Package_Last), Package_Kind, Source,
                  Package_Functions, Package_Procedures, Package_Context);
            end if;
         end Read_Package_Proof;

         --  Keep the streaming observation proof local to report loading;
         --  callers use the established audit result and exact returned slice.
         procedure Read_Proof
           with Pre => Valid_Path (Report_Name),
             Post => (Runtime => Report_Last <= Report'Length
               and then (if Report_Complete then Report_Read and then not Report_Too_Long),
               Static => (if Report_Complete then
                 (if Output_Mode then
                    Application_Report_Read_Complete
                    and then Silver_Library_Reports.Unbounded_Application_Report_Policy
                      (Raw_Application_Report, Application_Kind, Source, Functions, Procedures, Main_Context)
                    and then Silver_Library_Reports.Application_Report_Policy
                      (Report (1 .. Report_Last), Application_Kind, Source, Functions, Procedures, Main_Context)
                  else Silver_Reports.Recognizes_Null_Report (Report (1 .. Report_Last)))))
         is
         begin
            Application_Report_Read_Complete := False;
            Raw_Application_Report := Silver_Report_Reader.Model.Byte_Sequences.Empty_Sequence;
            "### ++ gate.readProof.render ++ driver_chars% r###"
         end Read_Proof;

         procedure Prove
           with Pre => (Runtime => Valid_Command (Proof_Command),
             Static => Source_Written and then Initial_Source_Matched and then Project_Written
               and then Package_Sources_Written and then Initial_Package_Matched
               and then (if Output_Mode then Initial_Libraries_Matched)),
             Post => (Static => Proof_Returned_Success = Success
               and then Command_Text (1 .. Command_Length) = Proof_Command
               and then Success = "### ++ ProofFailure.comparison ++ driver_chars% r###"
               and then (if Success then Proof_Command_Matched))
         is
         begin
            Execute (Proof_Command, Success);
            Proof_Returned_Success := Success;
            Proof_Command_Matched := Success
              and then Command_Text (1 .. Command_Length) = Proof_Command
              and then Interfaces.C."=" (Command_Status, 0);
         end Prove;

         procedure Build
           with Pre => (Runtime =>
             Valid_Command (Build_Command)
             and then Report_Read and then not Report_Too_Long
             and then Report_Last <= Report'Length
             and then Report_Complete and then Package_Evidence_Complete
             and then "### ++ Gate.evidenceFlag ++ driver_chars% r###"
             and then (if Output_Mode then Runtime_Evidence_Complete),
             Static => Source_Written and then Initial_Source_Matched and then Project_Written
               and then Package_Sources_Written and then Initial_Package_Matched
               and then Proof_Returned_Success and then Proof_Command_Matched
               and then Proof_Source_Matched and then Proof_Package_Matched
               and then (if Package_Mode then
                 Package_Report_Read_Complete and then Package_Projected_Accepted
                 and then Silver_Library_Reports.Unbounded_Application_Report_Policy
                   (Raw_Package_Report, Package_Kind, Source, Package_Functions,
                    Package_Procedures, Package_Context))
               and then (if Output_Mode then Initial_Libraries_Matched and then Proof_Libraries_Matched)
               and then Report_Last <= Report'Length
               and then (if Output_Mode then
                 Application_Report_Read_Complete
                 and then Silver_Library_Reports.Unbounded_Application_Report_Policy
                   (Raw_Application_Report, Application_Kind, Source, Functions, Procedures, Main_Context)
                 and then Silver_Libraries.Audited_Raw_Reports (Input_Mode)
                 and then Silver_Library_Reports.Application_Report_Policy
                   (Report (1 .. Report_Last), Application_Kind, Source, Functions, Procedures, Main_Context)
                else Silver_Reports.Recognizes_Null_Report (Report (1 .. Report_Last)))),
             Post => (Static => Build_Returned_Success = Success
               and then (if Success then Build_Command_Matched))
         is
         begin
            Execute (Build_Command, Success);
            Build_Returned_Success := Success;
            Build_Command_Matched := Success
              and then Command_Text (1 .. Command_Length) = Build_Command
              and then Interfaces.C."=" (Command_Status, 0);
         end Build;

         procedure Publish
           with Pre => (Runtime =>
             Valid_Path (Snapshot) and then Valid_Path (Report_Name)
             and then Valid_Path (Executable)
             and then Skip_Arguments <= Silver_Runtime.Argument_Count
             and then Report_Read and then not Report_Too_Long
             and then Report_Last <= Report'Length
             and then Report_Complete and then Package_Evidence_Complete
             and then "### ++ Gate.evidenceFlag ++ driver_chars% r###"
             and then (if Output_Mode then Runtime_Evidence_Complete)
             and then (if not Output_Mode then Silver_Profile.Is_Member (Source))
             and then Success and then Observed_Last <= Observed'Length
             and then Observed (1 .. Observed_Last) = Main_Source,
             Static => Source_Written and then Initial_Source_Matched and then Project_Written
               and then Package_Sources_Written and then Initial_Package_Matched
               and then Proof_Returned_Success and then Proof_Command_Matched
               and then Proof_Source_Matched and then Proof_Package_Matched
               and then (if Package_Mode then
                 Valid_Path (Specification_Snapshot) and then Valid_Path (Body_Snapshot)
                 and then Valid_Path (Package_Report_Name)
                 and then Package_Report_Read_Complete and then Package_Projected_Accepted
                 and then Silver_Library_Reports.Unbounded_Application_Report_Policy
                   (Raw_Package_Report, Package_Kind, Source, Package_Functions,
                    Package_Procedures, Package_Context))
               and then Build_Returned_Success and then Build_Command_Matched
               and then Build_Package_Matched
               and then (if Output_Mode then
                 (if Package_Mode then Original_Application (Sources, Analysis, Workers)
                  elsif Input_Mode then Interactive = Silver_Input_Profile.Analyze_Model (Source)
                  else Silver_Output_Profile.Is_Member (Source))
                 and then Initial_Libraries_Matched and then Proof_Libraries_Matched
                 and then Build_Libraries_Matched else Silver_Profile.Is_Member (Source))
               and then Report_Last <= Report'Length
               and then (if Output_Mode then
                 Application_Report_Read_Complete
                 and then Silver_Library_Reports.Unbounded_Application_Report_Policy
                   (Raw_Application_Report, Application_Kind, Source, Functions, Procedures, Main_Context)
                 and then Silver_Libraries.Audited_Raw_Reports (Input_Mode)
                 and then Silver_Library_Reports.Application_Report_Policy
                   (Report (1 .. Report_Last), Application_Kind, Source, Functions, Procedures, Main_Context)
                else Silver_Reports.Recognizes_Null_Report (Report (1 .. Report_Last))))
         is
            Status : Integer;
         begin
            Put_Line ("Source: " & Snapshot);
            Put_Line ("Proof: " & Report_Name);
            if Package_Mode then
               Put_Line ("Package specification: " & Specification_Snapshot);
               Put_Line ("Package body: " & Body_Snapshot);
               Put_Line ("Package proof: " & Package_Report_Name);
            end if;
            Put_Line ("Executable: " & Executable);
            if Run_After then
               Run_Application (Executable, Skip_Arguments, Status);
               if Status not in 0 .. 255 then
                  Failure ("Execution failed: application did not exit normally.");
                  return;
               end if;
               Silver_Runtime.Set_Exit_Status (Ada.Command_Line.Exit_Status (Status));
               if Status /= 0 then
                  Put_Line ("Execution returned status " & Silver_Numbers.Decimal (Status) & ".");
                  return;
               end if;
               Put_Line ("Execution completed successfully.");
            end if;
         end Publish;
      begin
         --  No user-supplied path is interpolated into a shell command. All
         --  command paths below use the checked private workspace name.
         pragma Assert (Static =>
           Valid_Command (Proof_Command) and then Valid_Command (Build_Command)
             and then Valid_Path (Executable));
         pragma Assert
           (Valid_Path (Snapshot) and then Valid_Path (Project)
            and then Valid_Path (Report_Name)
            and then Source'Length <= Max_File_Length);
         if not Valid_Path (Snapshot) or else not Valid_Path (Project)
           or else not Valid_Path (Report_Name)
           or else Source'Length > Max_File_Length
         then
            Failure ("Implementation error: invalid build path or source length.");
            return;
         end if;
"### ++
  stages.flatMap (Stage.render gate) ++
  driver_chars% r###"      end;
   end Compile;

begin
   Silver_Runtime.Set_Exit_Status (0);
   if Silver_Runtime.Argument_Count = 1
     and then Silver_Runtime.Argument (1) = "catalogue"
   then
      Silver_Catalogue.Export;
      return;
   end if;
   if Silver_Runtime.Argument_Count < 2 then
      Failure ("Usage: silver catalogue | silver {check|compile} SOURCE | silver run SOURCE [-- ARGUMENTS...]", 2);
      return;
   end if;
   declare
      Command : constant String := Silver_Runtime.Argument (1);
      Name : constant String := Silver_Runtime.Argument (2);
      Source : String (1 .. Silver_Profile.Max_Source_Length);
      Last : Natural;
      Too_Long, Success : Boolean;
      Null_Accepted, Output_Accepted : Boolean;
      Skip_Arguments : Natural := 2;
   begin
      if Command /= "check" and then Command /= "compile" and then Command /= "run" then
         Failure ("Usage: silver catalogue | silver {check|compile} SOURCE | silver run SOURCE [-- ARGUMENTS...]", 2);
         return;
      end if;
      if Silver_Runtime.Argument_Count > 2 then
         if Command /= "run" or else Silver_Runtime.Argument (3) /= "--" then
            Failure ("Usage: silver catalogue | silver {check|compile} SOURCE | silver run SOURCE [-- ARGUMENTS...]", 2);
            return;
         end if;
         Skip_Arguments := 3;
      end if;
      if not Valid_Path (Name) then
         Failure ("Infrastructure error: source path is empty, too long, or contains NUL.");
         return;
      end if;
      Read_File (Name, Source, Last, Too_Long, Success);
      if not Success then
         Failure ("Infrastructure error: cannot read source file.");
         return;
      end if;
      if Too_Long then
         Failure ("Rejected: source is outside the Silver catalogue.", 2);
         return;
      end if;
      declare
         Imported : constant String := Silver_Output_Profile.Imported_Package (Source (1 .. Last));
      begin
         if Imported'Length > 0 then
            declare
               Path : constant String (1 .. Name'Length) := Name;
               Prefix : constant String := Sibling_Prefix (Path);
               Stem : constant String := Lower_Name (Imported);
               Spec_Name : constant String := Prefix & Stem & ".ads";
               Body_Name : constant String := Prefix & Stem & ".adb";
               Spec_Source, Body_Source : Units.Source_Buffer;
               Spec_Last, Body_Last : Natural;
            begin
               if not Valid_Path (Spec_Name) or else not Valid_Path (Body_Name) then
                  Failure ("Infrastructure error: package source path is too long.");
                  return;
               end if;
               Read_File (Spec_Name, Spec_Source, Spec_Last, Too_Long, Success);
               if not Success then
                  Failure ("Infrastructure error: cannot read package specification.");
                  return;
               end if;
               if Too_Long then
                  Failure ("Rejected: application sources are outside the Silver catalogue.", 2);
                  return;
               end if;
               Read_File (Body_Name, Body_Source, Body_Last, Too_Long, Success);
               if not Success then
                  Failure ("Infrastructure error: cannot read package body.");
                  return;
               end if;
               if Too_Long or else not Units.Fits
                 (Spec_Source (1 .. Spec_Last), Body_Source (1 .. Body_Last), Source (1 .. Last))
               then
                  Failure ("Rejected: application sources are outside the Silver catalogue.", 2);
                  return;
               end if;
               declare
                  Sources : constant Units.Bundle := Units.Pack
                    (Spec_Source (1 .. Spec_Last), Body_Source (1 .. Body_Last), Source (1 .. Last));
                  Analysis : constant Silver_Output_Profile.Analysis_Result :=
                    Silver_Output_Profile.Analyze (Sources);
               begin
"### ++ Gate.selection.render ++ driver_chars% r###"                  return;
               end;
            end;
         end if;
      end;
      Null_Accepted := Silver_Profile.Accepts (Source (1 .. Last));
      Output_Accepted := "### ++ Interactive.route.tryOrdinary.render ++
  driver_chars% r###" and then Silver_Output_Profile.Accepts (Source (1 .. Last));
      if "### ++ Interactive.route.tryInput.render ++ driver_chars% r###" then
         declare
            Interactive : constant Silver_Input_Profile.Analysis_Result :=
              Silver_Input_Profile.Analyze (Source (1 .. Last));
         begin
            if "### ++ Interactive.route.enter.render ++ driver_chars% r###" then
               Silver_Diagnostics.Line ("Accepted: silver.");
               if Command /= "check" then
                  Compile (Source (1 .. Last), True, Command = "run", Skip_Arguments,
                    Interactive => Interactive);
               end if;
            else
               Failure ("Rejected: source is outside the Silver catalogue.", 2);
            end if;
            return;
         end;
      end if;
      Silver_Diagnostics.Line ("Accepted: silver.");
      if Command /= "check" then
         Compile (Source (1 .. Last), Output_Accepted, Command = "run", Skip_Arguments);
      end if;
   end;
end Silver;
"###

def driverSource := driverWith Gate.program

theorem driver_exact : Source.driver = String.ofList driverSource := by
  kernel_exact (Eq.refl Source.driver)

noncomputable def metadataSource : List Char :=
  driver_chars% r###"with Silver_Application_Units;
with Silver_Function_Bindings;
with Silver_Procedure_Bindings;
with Silver_Package_Bindings;
with Silver_Names;
with Silver_Static_Tasks;

--  Source-derived report identities. These are views of admitted original
--  declarations, never identities inferred from the producer's report.
package Silver_Application_Report_Metadata with SPARK_Mode => On is
   package Packages renames Silver_Package_Bindings;
   package Functions renames Silver_Function_Bindings;
   package Procedures renames Silver_Procedure_Bindings;
   package Units renames Silver_Application_Units;
   use type Packages.Routine_Kind;
   use type Packages.Name_Span;
   use type Functions.Scalar_Kind;
   use type Functions.Metadata;
   use type Procedures.Metadata;
   use type Procedures.Parameter_Mode;

   type Report_Scope is ("### ++ Gate.Scope.main.name ++ driver_chars% ", " ++ Gate.Scope.packageUnit.name ++
  driver_chars% ");\n   type Ceiling_Assessment is (" ++
  List.intercalate (driver_chars% ", ") ([none, some false, some true].map Gate.status) ++
  driver_chars% r###");
   type Routine_Identity is record
      Name, Body_Range : Packages.Name_Span := Packages.No_Name;
      Kind : Packages.Routine_Kind := Packages.Procedure_Routine;
      May_Write : Packages.State_Set := Packages.Empty_State_Set;
      Has_Explicit_Output : Boolean := False;
      May_Output : Boolean := False;
      Acquires_Protected : Boolean := False;
      Direct_Callees : Packages.Routine_Set := Packages.Empty_Routine_Set;
   end record;
   type Routine_Array is array (Packages.Routine_Index) of Routine_Identity;
   type State_Names is array (Packages.State_Index) of Packages.Name_Span;
   type Context is record
      --  The driver supplies these selectors from the admitted physical unit.
      Direct_Uses, Owner_Direct_Uses : Silver_Names.Operation_Set := (others => True);
      IO_Loaded : Boolean := True;
      With_Input : Boolean := False;
      Enabled : Boolean := False;
      Scope : Report_Scope := Main_Report;
      Package_Name, Main_Name : Packages.Name_Span := Packages.No_Name;
      Protected_Object, Protected_Spec_End : Packages.Name_Span := Packages.No_Name;
      Protected_Routine_Count : Packages.Routine_Count_Type := 0;
      Protected_State_Count : Packages.State_Count_Type := 0;
      Main_Acquires_Protected : Boolean := False;
      Workers : Silver_Static_Tasks.Topology := "### ++ Gate.viewWorkers.render ++ driver_chars% r###";
      Main_Direct_Callees : Packages.Routine_Set := Packages.Empty_Routine_Set;
      --  The caller supplies the independent retained locking closure for this
      --  proof invocation. It can be empty after ordinary-call elimination.
      Ceiling : Ceiling_Assessment := Not_Required;
      Integer_Initializers : State_Names := (others => Packages.No_Name);
      Source_Units : Units.Span_Array := (others => (1, 1));
      Routine_Count : Packages.Routine_Count_Type := 0;
      Routines : Routine_Array := (others => (others => <>));
      State_Count : Packages.State_Count_Type := 0;
      States : State_Names := (others => Packages.No_Name);
   end record;
   Empty_Context : constant Context := (others => <>);

   function Has_Explicit_Output
     (Info : Packages.Metadata; Item : Packages.Routine) return Boolean is
     (Item.Kind = Packages.Procedure_Routine
      and then Item.Count > 0 and then Item.Formal_First > 0
      and then Item.Formal_First <= Info.Parameter_Count
      and then Item.Count <= (Info.Parameter_Count - Item.Formal_First) + 1
      and then (for some I in Item.Formal_First .. (Item.Formal_First + Item.Count) - 1 =>
        Info.Parameters (I).Mode in Procedures.Output | Procedures.Input_Output))
     with Global => null;

   function View (Info : Packages.Metadata; Scope : Report_Scope) return Context is
     (Enabled => True, Scope => Scope,
      Direct_Uses => (if Scope = Package_Report then Info.Direct_Uses else (others => True)),
      Owner_Direct_Uses => (if Scope = Package_Report then Silver_Names.No_Operations else (others => True)),
      IO_Loaded => Scope = Main_Report or else Info.IO_Loaded,
      With_Input => False,
      Package_Name => (Info.Name_First, Info.Name_After), Main_Name => Info.Main_Name,
      Protected_Object => Info.Protected_Object, Protected_Spec_End => Info.Protected_Spec_End,
      Protected_Routine_Count => Info.Protected_Routine_Count,
      Protected_State_Count => Info.Protected_State_Count,
      Main_Acquires_Protected => Info.Main_Acquires_Protected,
      Workers => "### ++ Gate.viewWorkers.render ++ driver_chars% r###",
      Main_Direct_Callees => Info.Main_Direct_Callees,
      Ceiling => "### ++ Gate.initial.render ++ driver_chars% r###",
      Integer_Initializers => (for I in Packages.State_Index =>
        (if I <= Info.Protected_State_Count and then Info.States (I).Kind = Functions.Integer_Kind then
           (Info.States (I).Initializer_First, Info.States (I).Initializer_After)
         else Packages.No_Name)),
      Source_Units => Info.Units,
      Routine_Count => Info.Routine_Count,
      Routines => (for I in Packages.Routine_Index =>
        (Name => Info.Routines (I).Spec_Name,
         Body_Range => (Info.Routines (I).Body_First, Info.Routines (I).Body_After),
         Kind => Info.Routines (I).Kind,
         Acquires_Protected => Info.Routines (I).Acquires_Protected,
         Direct_Callees => Info.Routines (I).Direct_Callees,
         May_Write => Info.Routines (I).May_Write,
         May_Output => Silver_Names.May_Output (Info.Routines (I).Effects.Transitive_Uses),
         Has_Explicit_Output => Has_Explicit_Output (Info, Info.Routines (I)))),
      State_Count => Info.State_Count,
      States => (for I in Packages.State_Index => Info.States (I).Name))
     with Global => null;

   function For_Main (Info : Packages.Metadata) return Context is
     (View (Info, "### ++ Gate.forMain.name ++ driver_chars% r###")) with Global => null;
   function For_Package (Info : Packages.Metadata) return Context is
     (View (Info, "### ++ Gate.forPackage.name ++ driver_chars% r###")) with Global => null;

   --  These predicates are total over all typed contexts, including empty and
   --  malformed metadata. Package admission supplies their stronger source facts.
   function Valid (Source : String; Item : Context) return Boolean is
     (not Item.Enabled or else
       (Source'First = 1 and then Source'Length in 1 .. Units.Max_Source_Length
        and then Item.Source_Units (Units.Package_Specification).First = 1
        and then Item.Source_Units (Units.Package_Specification).First <
          Item.Source_Units (Units.Package_Specification).After
        and then Item.Source_Units (Units.Package_Body).First =
          Item.Source_Units (Units.Package_Specification).After
        and then Item.Source_Units (Units.Package_Body).First <
          Item.Source_Units (Units.Package_Body).After
        and then Item.Source_Units (Units.Main_Body).First =
          Item.Source_Units (Units.Package_Body).After
        and then Item.Source_Units (Units.Main_Body).First <
          Item.Source_Units (Units.Main_Body).After
        and then Item.Source_Units (Units.Main_Body).After = Source'Length + 1
        and then Packages.Valid_Name (Source, Item.Package_Name)
        and then Packages.In_Unit
          (Item.Package_Name, Item.Source_Units (Units.Package_Specification))
        and then Item.Protected_Routine_Count <= Item.Routine_Count
        and then Item.Protected_State_Count <= Item.State_Count
        and then (if Item.Protected_Object = Packages.No_Name then
          Item.Protected_Spec_End = Packages.No_Name and then Item.Protected_Routine_Count = 0
          and then Item.Protected_State_Count = 0 and then not Item.Main_Acquires_Protected
          and then Item.Ceiling = Not_Required
         else
          Packages.Valid_Name (Source, Item.Protected_Object)
          and then Packages.In_Unit (Item.Protected_Object, Item.Source_Units (Units.Package_Specification))
          and then Packages.Valid_Name (Source, Item.Protected_Spec_End)
          and then Packages.In_Unit (Item.Protected_Spec_End, Item.Source_Units (Units.Package_Specification))
          and then Item.Protected_Object.After <= Item.Protected_Spec_End.First
          and then Item.Protected_Routine_Count > 0
          and then (if Item.Scope = Main_Report then
            Packages.Valid_Name (Source, Item.Main_Name)
            and then Packages.In_Unit (Item.Main_Name, Item.Source_Units (Units.Main_Body)))
          and then Item.Ceiling /= Unresolved
          and then (if Item.Ceiling = Required then
            Item.Scope = Main_Report and then Item.Main_Acquires_Protected))
        and then (for all I in 1 .. Item.Routine_Count =>
          Packages.Valid_Name (Source, Item.Routines (I).Name)
          and then Packages.In_Unit
            (Item.Routines (I).Name, Item.Source_Units (Units.Package_Specification))
          and then (if I <= Item.Protected_Routine_Count then
            Item.Routines (I).Name.First >= Item.Protected_Object.After
            and then Item.Routines (I).Name.After <= Item.Protected_Spec_End.First
           elsif Item.Protected_Object /= Packages.No_Name then
             Item.Routines (I).Name.First >= Item.Protected_Spec_End.After)
          and then (if I <= Item.Protected_Routine_Count then
            Packages.In_Unit (Item.Routines (I).Body_Range, Item.Source_Units (Units.Package_Body)))
          and then Packages.Within (Item.Routines (I).May_Write, Item.State_Count)
          and then (if Item.Routines (I).Kind = Packages.Function_Routine then
            (for all S in Packages.State_Index => not Item.Routines (I).May_Write (S))))
        and then (for all I in 1 .. Item.State_Count =>
          Packages.Valid_Name (Source, Item.States (I))
          and then Packages.In_Unit
            (Item.States (I), Item.Source_Units
              ((if I <= Item.Protected_State_Count then Units.Package_Specification else Units.Package_Body)))
          and then (if Item.Integer_Initializers (I) /= Packages.No_Name then
            I <= Item.Protected_State_Count
            and then Item.States (I).After <= Item.Integer_Initializers (I).First
            and then Item.Integer_Initializers (I).First < Item.Integer_Initializers (I).After
            and then Item.Integer_Initializers (I).After <= Item.Protected_Spec_End.First))))
     with Global => null;

   function Owns_Package (Item : Context) return Boolean is
     (Item.Enabled and then Item.Scope = Package_Report) with Global => null;

   function Owned_Views_Match
     (Item : Context; Owned_Functions : Functions.Metadata;
      Owned_Procedures : Procedures.Metadata) return Boolean is
     (not Owns_Package (Item) or else
       (Owned_Functions.Count + Owned_Procedures.Count = Item.Routine_Count
        and then (for all R in 1 .. Item.Routine_Count =>
          (if Item.Routines (R).Kind = Packages.Function_Routine then
            (for some F in 1 .. Owned_Functions.Count =>
              Owned_Functions.Items (F).First = Item.Routines (R).Name.First
              and then Owned_Functions.Items (F).After = Item.Routines (R).Name.After)
           else (for some P in 1 .. Owned_Procedures.Count =>
              Owned_Procedures.Items (P).First = Item.Routines (R).Name.First
              and then Owned_Procedures.Items (P).After = Item.Routines (R).Name.After)))))
     with Global => null;

   function Owner_Name (Source : String; Item : Context) return String is
     (if not Owns_Package (Item) then "Main"
      elsif Packages.Valid_Name (Source, Item.Package_Name) then
        Source (Item.Package_Name.First .. Item.Package_Name.After - 1)
      else "") with Global => null;

   function In_Protected_Spec (Item : Context; Position : Natural) return Boolean is
     (Item.Enabled and then Item.Protected_Object /= Packages.No_Name
      and then Position >= Item.Protected_Object.After and then Position < Item.Protected_Spec_End.First)
     with Global => null;

   function Protected_Name (Source : String; Item : Context) return String is
     (if Item.Enabled and then Packages.Valid_Name (Source, Item.Package_Name)
        and then Packages.Valid_Name (Source, Item.Protected_Object) then
         Source (Item.Package_Name.First .. Item.Package_Name.After - 1) & "." &
         Source (Item.Protected_Object.First .. Item.Protected_Object.After - 1)
      else "") with Global => null;

   function Routine_Prefix
     (Source : String; Item : Context; Position : Natural; Imported : Boolean := False) return String is
     (if (Imported or else Owns_Package (Item)) and then In_Protected_Spec (Item, Position) then
        Protected_Name (Source, Item)
      elsif Imported and then Packages.Valid_Name (Source, Item.Package_Name) then
        Source (Item.Package_Name.First .. Item.Package_Name.After - 1)
      else Owner_Name (Source, Item)) with Global => null;

   --  GNAT counts ASCII tabs at eight-column stops, CRLF as one physical
   --  newline, and standalone CR or LF as a newline. The result is an offset
   --  in the complete source pool; zero denotes a nonexistent point.
   function Position_At
     (Source : String; Unit : Units.Span; Line, Column : Natural) return Natural
     with Global => null,
       Post => Position_At'Result = 0 or else
         (Position_At'Result in Unit.First .. Unit.After - 1
          and then Position_At'Result in Source'Range);

"### ++ Why.Native.foldedSource ++ driver_chars% r###"   --  GNAT derives object, log and indexed report names from the physical
   --  stem. A fresh workspace holds exactly one package besides Main and
   --  the fixed runtime units. Its alias cannot collide with those units.
   Max_Package_Stem_Length : constant := 64;
   function Package_Stem (Lowercase_Name : String) return String is
     (if Lowercase_Name'Length <= Max_Package_Stem_Length then Lowercase_Name else "pkg_unit")
     with Global => null;

   function Package_File
     (Source : String; Item : Context; Body_File : Boolean := False) return String is
     (if Item.Enabled and then Packages.Valid_Name (Source, Item.Package_Name) then
        Package_Stem (Folded (Source (Item.Package_Name.First .. Item.Package_Name.After - 1))) &
          (if Body_File then ".adb" else ".ads")
      else "") with Global => null;
   function Declaration_File (Source : String; Item : Context) return String is
     (if Owns_Package (Item) then Package_File (Source, Item) else "main.adb")
     with Global => null;
   function Implementation_File (Source : String; Item : Context) return String is
     (if Owns_Package (Item) then Package_File (Source, Item, True) else "main.adb")
     with Global => null;

   --  Preserve the explicit formal pool and its slice indices. The reports
   --  need no implicit global captures or array/type-name interpretation.
   function Function_Parameters (Info : Packages.Metadata) return Functions.Formal_Array is
     (for I in Functions.Formal_Index =>
       (First => Info.Parameters (I).Spec_Name.First,
        After => Info.Parameters (I).Spec_Name.After,
        Kind => Info.Parameters (I).Kind,
        Bounds => Info.Parameters (I).Bounds, Type_Id => 0))
     with Global => null;
   function Procedure_Parameters (Info : Packages.Metadata) return Procedures.Formal_Array is
     (for I in Procedures.Formal_Index =>
       (First => Info.Parameters (I).Spec_Name.First,
        After => Info.Parameters (I).Spec_Name.After,
        Kind => Info.Parameters (I).Kind,
        Bounds => Info.Parameters (I).Bounds, Type_Id => 0,
        Mode => Info.Parameters (I).Mode))
     with Global => null;
   function Function_View (Item : Packages.Routine) return Functions.Signature is
     (First => Item.Spec_Name.First, After => Item.Spec_Name.After,
      Formal_First => Item.Formal_First, Count => Item.Count,
      Result_Kind => Item.Result_Kind, Result_Bounds => Item.Result_Bounds)
     with Global => null;
   function Procedure_View (Item : Packages.Routine) return Procedures.Signature is
     (First => Item.Spec_Name.First, After => Item.Spec_Name.After,
      Formal_First => Item.Formal_First, Count => Item.Count, Effects => Item.Effects)
     with Global => null;

   function Function_Model
     (Info : Packages.Metadata; Count : Packages.Routine_Count_Type) return Functions.Metadata
     with Ghost => Static, Global => null, Pre => Count <= Info.Routine_Count,
       Post => Function_Model'Result.Count <= Count,
       Subprogram_Variant => (Decreases => Count);
   function Procedure_Model
     (Info : Packages.Metadata; Count : Packages.Routine_Count_Type) return Procedures.Metadata
     with Ghost => Static, Global => null, Pre => Count <= Info.Routine_Count,
       Post => Procedure_Model'Result.Count <= Count,
       Subprogram_Variant => (Decreases => Count);

   function Owned_Functions (Info : Packages.Metadata) return Functions.Metadata
     with Global => null,
       Post => (Runtime => Owned_Functions'Result.Count <= Info.Routine_Count,
         Static => Owned_Functions'Result = Function_Model (Info, Info.Routine_Count));
   function Owned_Procedures (Info : Packages.Metadata) return Procedures.Metadata
     with Global => null,
       Post => (Runtime => Owned_Procedures'Result.Count <= Info.Routine_Count,
         Static => Owned_Procedures'Result = Procedure_Model (Info, Info.Routine_Count));
end Silver_Application_Report_Metadata;
"###

theorem metadata_exact : Source.applicationReportMetadata = String.ofList metadataSource := by
  kernel_exact (Eq.refl Source.applicationReportMetadata)

def reject : Receipt.Guard → List Char
  | .units => driver_chars% "not Evidence.Complete_Units"
  | .source => driver_chars% "not Source_Bound (Info, Main_Procedures, Main_Own_Direct_Uses, Evidence)"
  | .model => driver_chars% "not Evidence.Model_Checked"
  | .agrees => driver_chars% "Reaches_Singleton (Info, Evidence) /= Evidence.Model_Ceiling"
  | .acquired => driver_chars% "(Evidence.Model_Ceiling and then not Info.Main_Acquires_Protected)"

def rejected : List Char :=
  List.intercalate (driver_chars% r###"
        or else "###) (Receipt.guards.map reject)

noncomputable def receiptSource : List Char :=
  driver_chars% r###"with Ada.Text_IO;
with Silver_Application_Report_Metadata;
with Silver_Function_Bindings;
with Silver_Names;
with Silver_Package_Bindings;
with Silver_Procedure_Bindings;

package Silver_Protected_Report_Evidence with SPARK_Mode => On is
   package Metadata renames Silver_Application_Report_Metadata;
   package Packages renames Silver_Package_Bindings;
   package Functions renames Silver_Function_Bindings;
   package Procedures renames Silver_Procedure_Bindings;
   package Names renames Silver_Names;
   use type Metadata.Ceiling_Assessment;
   use type Names.Operation_Kind;
   use type Packages.Routine_Kind;

   --  Row zero is Main. Positive rows are declaration-order package routine
   --  identities from the original sources, including protected operations.
   subtype Owner_Id is Packages.Routine_Count_Type;
   type Routine_Set is array (Packages.Routine_Index) of Boolean with Pack;
   type Call_Graph is array (Owner_Id) of Routine_Set;
   type Lock_Set is array (Owner_Id) of Boolean with Pack;
   --  Closed Main-local procedures cannot reach a package lock. They still
   --  own their runtime calls independently of Main and the other procedures.
   type Runtime_Graph is array (Owner_Id) of Names.Operation_Set;
   type Local_Runtime_Graph is array (Procedures.Procedure_Index) of Names.Operation_Set;
   type Receipt is record
      Complete_Units : Boolean := False;
      Calls : Call_Graph := (others => (others => False));
      Locks : Lock_Set := (others => False);
      Runtime_Calls : Runtime_Graph := (others => Names.No_Operations);
      Local_Runtime_Calls : Local_Runtime_Graph := (others => Names.No_Operations);
      Model_Checked, Model_Ceiling : Boolean := False;
   end record;

   --  Elimination can remove a written call. Each retained runtime target
   --  must have a direct source use by the owner of that particular row.
   function Source_Bound
     (Info : Packages.Metadata; Main_Procedures : Procedures.Metadata;
      Main_Own_Direct_Uses : Names.Operation_Set; Evidence : Receipt) return Boolean is
     ((for all O in Owner_Id =>
         (for all T in Packages.Routine_Index =>
           (if Evidence.Calls (O) (T) then
              T <= Info.Routine_Count
              and then (if O = 0 then Info.Main_Direct_Callees (T)
                        else O in Info.Protected_Routine_Count + 1 .. Info.Routine_Count
                          and then T < O and then Info.Routines (O).Direct_Callees (T)))))
      and then (for all O in Owner_Id =>
        (for all Op in Names.Operation_Kind =>
          (if Evidence.Runtime_Calls (O) (Op) then
             (if O = 0 then Main_Own_Direct_Uses (Op)
              else O in Info.Protected_Routine_Count + 1 .. Info.Routine_Count
                and then Info.Routines (O).Kind = Packages.Procedure_Routine
                and then Op /= Names.Argument_Call
                and then Info.Routines (O).Effects.Direct_Uses (Op)))))
      and then (for all I in Procedures.Procedure_Index =>
        (for all Op in Names.Operation_Kind =>
          (if Evidence.Local_Runtime_Calls (I) (Op) then
             I <= Main_Procedures.Count and then Op /= Names.Argument_Call
             and then Main_Procedures.Items (I).Effects.Direct_Uses (Op))))
      and then (for all O in Owner_Id =>
        (if Evidence.Locks (O) then
           (for some T in 1 .. Info.Protected_Routine_Count =>
             (if O = 0 then Info.Main_Direct_Callees (T)
              else O in Info.Protected_Routine_Count + 1 .. Info.Routine_Count
                and then Info.Routines (O).Direct_Callees (T))))))
     with Global => null;

   function From_Routine (Evidence : Receipt; R : Packages.Routine_Index) return Boolean
     with Ghost => Static, Global => null, Subprogram_Variant => (Decreases => R);
   function From_Routine (Evidence : Receipt; R : Packages.Routine_Index) return Boolean is
     (Evidence.Locks (R) or else (for some I in 1 .. R - 1 =>
        Evidence.Calls (R) (I) and then From_Routine (Evidence, I)));

   function Reaches_Singleton (Info : Packages.Metadata; Evidence : Receipt) return Boolean
     with Global => null,
       Post => (Static => Reaches_Singleton'Result =
         (Evidence.Locks (0) or else (for some R in 1 .. Info.Routine_Count =>
            Evidence.Calls (0) (R) and then From_Routine (Evidence, R))));
   function Assessment
     (Info : Packages.Metadata; Main_Procedures : Procedures.Metadata;
      Main_Own_Direct_Uses : Names.Operation_Set; Evidence : Receipt) return Metadata.Ceiling_Assessment is
     (if "### ++ rejected ++ driver_chars% r###"
      then Metadata."### ++ Gate.status Receipt.outcomes.rejected ++
  driver_chars% "\n      elsif Evidence.Model_Ceiling then Metadata." ++ Gate.status (Receipt.outcomes.accepted true) ++
  driver_chars% " else Metadata." ++ Gate.status (Receipt.outcomes.accepted false) ++ driver_chars% r###")
     with Global => null;

   Last_Receipt : Receipt := (others => <>) with Ghost => Static;

   procedure Assess
     (Report_Directory, Package_Stem, Source : String; Info : Packages.Metadata;
      Main_Functions : Functions.Metadata; Main_Procedures : Procedures.Metadata;
      Main_Own_Direct_Uses : Names.Operation_Set;
      Result : out Metadata.Ceiling_Assessment)
     with Global => (In_Out => Ada.Text_IO.File_System, Output => Last_Receipt),
       Post => (Static => Result = Assessment (Info, Main_Procedures, Main_Own_Direct_Uses, Last_Receipt));
end Silver_Protected_Report_Evidence;
"###

theorem receipt_exact : Source.assessment = String.ofList receiptSource := by
  kernel_exact (Eq.refl Source.assessment)

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver
