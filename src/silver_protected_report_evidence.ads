with Ada.Text_IO;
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
     (if not Evidence.Complete_Units
        or else not Source_Bound (Info, Main_Procedures, Main_Own_Direct_Uses, Evidence)
        or else not Evidence.Model_Checked
        or else Reaches_Singleton (Info, Evidence) /= Evidence.Model_Ceiling
        or else (Evidence.Model_Ceiling and then not Info.Main_Acquires_Protected)
      then Metadata.Unresolved
      elsif Evidence.Model_Ceiling then Metadata.Required else Metadata.Not_Required)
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
