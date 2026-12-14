module

public import Silver.ProtectedWhyNative
public import Silver.AssessmentBodySource
public import Silver.ApplicationReportMetadataBodySource
public meta import Silver.ProtectedToolLiterals
public meta import Silver.CertificateWitness

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- Complete native model reader. Every executable body is rendered
from the typed steps evaluated by Native.readAt, including the model
scan defaults and the shell fallback. The shared Word, Number and Fold
operations occur in the surrounding ALI and metadata source sections. -/
def source : List Char :=
  driver_chars% r###"   --  GNAT's typed Why input encodes this path to a verification-condition label
   --  as arrays. Tokens inside a quoted Silver literal cannot act as brackets,
   --  commas or AST tags. Node numbers and the check number vary between runs.
   type Mark is (Left_Array, Right_Array, Left_Object, Right_Object, Comma, Node_Number, Assert_Tag, Location_Tag,
                 Main_File, Line_Number, Label_Tag, Annotation, Other);
   type Marks is array (Positive range <>) of Mark;
   Pattern : constant Marks :=
     ("### ++
  patternSource ++
  driver_chars% r###");
   subtype Field_Number is Natural range 0 .. 10;
"### ++
  Native.initialScan.text ++ Native.decimalSource ++ Native.ceilingSource ++
  Native.scopeSource ++ Native.eventSource ++ Native.byteSource ++
  Native.shellSource ++ Native.readSource

def metadataBodySource : List Char :=
  driver_chars% r###"package body Silver_Application_Report_Metadata with SPARK_Mode => On is
   use type Functions.Metadata;
   use type Procedures.Metadata;

"### ++ Native.positionSource ++
  driver_chars% r###"   function Function_Model
     (Info : Packages.Metadata; Count : Packages.Routine_Count_Type) return Functions.Metadata is
     (if Count = 0 then
        (Functions.Empty_Metadata with delta Parameter_Count => Info.Parameter_Count,
         Parameters => Function_Parameters (Info))
      elsif Info.Routines (Count).Kind = Packages.Function_Routine then
        Functions.Append
          (Function_Model (Info, Count - 1), Function_View (Info.Routines (Count)))
      else Function_Model (Info, Count - 1));

   function Procedure_Model
     (Info : Packages.Metadata; Count : Packages.Routine_Count_Type) return Procedures.Metadata is
     (if Count = 0 then
        (Procedures.Empty_Metadata with delta Parameter_Count => Info.Parameter_Count,
         Parameters => Procedure_Parameters (Info))
      elsif Info.Routines (Count).Kind = Packages.Procedure_Routine then
        Procedures.Append
          (Procedure_Model (Info, Count - 1), Procedure_View (Info.Routines (Count)))
      else Procedure_Model (Info, Count - 1));

   function Owned_Functions (Info : Packages.Metadata) return Functions.Metadata is
      Result : Functions.Metadata :=
        (Functions.Empty_Metadata with delta Parameter_Count => Info.Parameter_Count,
         Parameters => Function_Parameters (Info));
   begin
      for I in 1 .. Info.Routine_Count loop
         pragma Loop_Invariant (Result.Count < I);
         pragma Loop_Invariant (Static => Result = Function_Model (Info, I - 1));
         if Info.Routines (I).Kind = Packages.Function_Routine then
            Result := Functions.Append (Result, Function_View (Info.Routines (I)));
         end if;
      end loop;
      return Result;
   end Owned_Functions;

   function Owned_Procedures (Info : Packages.Metadata) return Procedures.Metadata is
      Result : Procedures.Metadata :=
        (Procedures.Empty_Metadata with delta Parameter_Count => Info.Parameter_Count,
         Parameters => Procedure_Parameters (Info));
   begin
      for I in 1 .. Info.Routine_Count loop
         pragma Loop_Invariant (Result.Count < I);
         pragma Loop_Invariant (Static => Result = Procedure_Model (Info, I - 1));
         if Info.Routines (I).Kind = Packages.Procedure_Routine then
            Result := Procedures.Append (Result, Procedure_View (Info.Routines (I)));
         end if;
      end loop;
      return Result;
   end Owned_Procedures;
end Silver_Application_Report_Metadata;
"###

theorem metadata_body_exact :
    Source.applicationReportMetadataBody = String.ofList metadataBodySource := by
  kernel_exact (Eq.refl Source.applicationReportMetadataBody)

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why
