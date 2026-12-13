module

public import Silver.ProtectedAssessment
public import Silver.ProtectedWhySource

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Assess

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def literal (text : String) : List Char := ['"'] ++ text.toList ++ ['"']

def Input.render (file : Input) : List Char :=
  driver_chars% "Directory & " ++ literal file.head ++
    if file.indexed then driver_chars% " & Stem & " ++ literal extension else []

def Check.render : Check → List Char
  | .good => driver_chars% "Good"
  | .checksum => driver_chars% "Main_Checksum = Unit_Checksum"
  | .release => driver_chars% "and then Main_Release.Data (1 .. Main_Release.Last) = Unit_Release.Data (1 .. Unit_Release.Last)"
  | .locks => driver_chars% r###"and then (for all R in 0 .. Info.Routine_Count =>
                      (if (for some T in 1 .. Info.Protected_Routine_Count => Evidence.Calls (R) (T))
                       then Evidence.Locks (R)))"###

def conjunction : List Char :=
  checks.flatMap fun test => match test with
    | .good => test.render
    | .checksum => driver_chars% " and then " ++ test.render
    | .release | .locks => driver_chars% "\n                    " ++ test.render

/-- The physical paths and ordered checks are rendered from the same
constructors interpreted by units, model, and complete. Ali.source and
Why.source include every intervening helper, including the label scanner
and a separate absence test for a missing work order. -/
def source : List Char :=
  driver_chars% r###"with Interfaces.C;
with System;
with Silver_Image_Model;
with Silver_Libc;
with Silver_Platform;

package body Silver_Protected_Report_Evidence with SPARK_Mode => On is
   use type Interfaces.C.int;
   use type System.Address;
   use type Packages.Name_Span;
   use type Metadata.Ceiling_Assessment;
   use type Silver_Image_Model.Plan_Kind;

   function Reaches_Singleton (Info : Packages.Metadata; Evidence : Receipt) return Boolean is
      May_Lock : Routine_Set := (others => False);
   begin
      --  The source resolver numbers ordinary callees before their callers.
      for R in 1 .. Info.Routine_Count loop
         May_Lock (R) := Evidence.Locks (R) or else
           (for some I in 1 .. R - 1 => Evidence.Calls (R) (I) and then May_Lock (I));
         pragma Loop_Invariant (Static => (for all I in 1 .. R => May_Lock (I) = From_Routine (Evidence, I)));
      end loop;
      return Evidence.Locks (0) or else
        (for some I in 1 .. Info.Routine_Count => Evidence.Calls (0) (I) and then May_Lock (I));
   end Reaches_Singleton;

"### ++ Ali.source ++ Why.source ++
  driver_chars% r###"   procedure Assess
     (Report_Directory, Package_Stem, Source : String; Info : Packages.Metadata;
      Main_Functions : Functions.Metadata; Main_Procedures : Procedures.Metadata;
      Main_Own_Direct_Uses : Names.Operation_Set;
      Result : out Metadata.Ceiling_Assessment)
   is
      Evidence : Receipt;
   begin
      if Info.Protected_Object /= Packages.No_Name and then Packages.Complete_Metadata (Source, Info)
        and then Packages.Has_Main_Declaration (Source, Info)
        and then Silver_Platform.Valid_Path (Report_Directory)
        and then Package_Stem'Length in 1 .. Packages.Max_Source_Length
      then
         declare
            Directory : constant String (1 .. Report_Directory'Length) := Report_Directory;
            Stem : constant String (1 .. Package_Stem'Length) := Package_Stem;
            P : constant String := Spelling (Source, (Info.Name_First, Info.Name_After));
            Obj : constant String := P & "__" & Spelling (Source, Info.Protected_Object);
            Main : constant String := "### ++ Input.render .main ++
  driver_chars% r###";
            Main_Phase_One : constant String := "### ++ Input.render .mainPhase ++
  driver_chars% r###";
            Unit_File : constant String := "### ++ Input.render .packageFinal ++
  driver_chars% r###";
            Unit_Phase_One : constant String := "### ++ Input.render .packagePhase ++
  driver_chars% r###";
            Model : constant String := "### ++ Input.render .model ++
  driver_chars% r###";
            Main_Checksum, Unit_Checksum : Hash;
            Main_Release, Unit_Release : Word;
            Good : Boolean;
         begin
            if Metadata.Package_File (Source, Metadata.For_Main (Info)) = Stem & ".ads"
              and then Silver_Platform.Valid_Path (Main) and then Silver_Platform.Valid_Path (Main_Phase_One)
              and then Silver_Platform.Valid_Path (Unit_File) and then Silver_Platform.Valid_Path (Unit_Phase_One)
              and then Silver_Platform.Valid_Path (Model)
            then
               Read_Unit (Main, Main_Phase_One, True, Source, Stem, P, Obj, Info,
                          Main_Functions, Main_Procedures, Evidence, Main_Checksum, Main_Release, Good);
               if Good then
                  Read_Unit (Unit_File, Unit_Phase_One, False, Source, Stem, P, Obj, Info,
                             Main_Functions, Main_Procedures, Evidence, Unit_Checksum, Unit_Release, Good);
                  Evidence.Complete_Units := "### ++ conjunction ++
  driver_chars% r###";
                  if Evidence.Complete_Units then Read_Model (Model, Source, Info, Evidence); end if;
               end if;
            end if;
         end;
      end if;
      Last_Receipt := Evidence;
      Result := Assessment (Info, Main_Procedures, Main_Own_Direct_Uses, Evidence);
   end Assess;
end Silver_Protected_Report_Evidence;
"###

theorem body_exact : Source.assessmentBody = String.ofList source := by
  kernel_exact (Eq.refl Source.assessmentBody)

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Assess
