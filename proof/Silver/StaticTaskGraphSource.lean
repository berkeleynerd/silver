module

public import Silver.StaticTaskBoundSyntax
public import Silver.ScalarWorkerPolicyAliSource
public import Silver.StaticTaskAliProgram
public import Silver.TaskEvidenceSpecSource
public import Silver.TaskEvidenceBodySource
public meta import Silver.ProtectedToolLiterals
public meta import Silver.CertificateWitness

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Graph
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- Complete declarations and bodies, including the selection of the initial
instance, direct call and locking columns. The two input selectors drive
both the normal-return interpretation and the native argument lists. -/
def specification : List Char :=
  driver_chars% r###"with Ada.Text_IO;
with Silver_Package_Bindings;
with Silver_Static_Tasks;

package Silver_Static_Task_Evidence with SPARK_Mode => On is
   --  Info and Workers are the inventory of the original application.
   --  Compare the two ALI phases of each unit and check the complete
   --  worker, protected operation and singleton graph against that inventory.
   procedure Assess
     (Report_Directory, Package_Stem, Source : String;
      Info : Silver_Package_Bindings.Metadata; Workers : Silver_Static_Tasks.Topology;
      Complete : out Boolean)
     with Global => (In_Out => Ada.Text_IO.File_System);
end Silver_Static_Task_Evidence;
"###

/-- Flatten by section so the kernel need not copy the preceding source
for every field in a long left-associated append. -/
def Program.render (p : Program) : List Char :=
  List.flatten [
  driver_chars% r###"with Interfaces.C;
with System;
with Silver_Application_Report_Metadata;
with Silver_Application_Units;
with Silver_Libc;
with Silver_Output_Lexical;
with Silver_Platform;
with Silver_Static_Task_Reports;

package body Silver_Static_Task_Evidence with SPARK_Mode => On is
   package Metadata renames Silver_Application_Report_Metadata;
   package Packages renames Silver_Package_Bindings;
   package Tasks renames Silver_Static_Tasks;
   package Units renames Silver_Application_Units;
   use type Interfaces.C.int;
   use type System.Address;
   use type Packages.Routine_Kind;
   use type Packages.Routine_Set;
   use type Packages.State_Set;

"### ++
  Bounds.evidence.render ++
  driver_chars% r###"

   function Spelling (Source : String; Name : Packages.Name_Span) return String
     with Global => null,
       Post => Spelling'Result'First = 1 and then Spelling'Result'Length <= Packages.Max_Source_Length
         and then (if Packages.Valid_Name (Source, Name) then
           Spelling'Result = Metadata.Folded (Source (Name.First .. Name.After - 1))
           else Spelling'Result'Length = 0);
   function Spelling (Source : String; Name : Packages.Name_Span) return String is
   begin
      "### ++
  Ali.Native.spellingCode.source ++
  driver_chars% r###"
   end Spelling;

   function Bounded (Name : String) return Boolean is
     (Name'First = 1 and then Name'Length <= Packages.Max_Source_Length)
     with Global => null;

   --  The operation table uses the nullary procedure representation for
   --  both actions. Read the introducer at the original declaration.
"### ++
  Entries.usesEntry.source,
  driver_chars% r###"

   --  Every expanded name uses disjoint identifiers in the shared source
   --  budget, plus GNAT's separators and suffixes. The release also fits
   --  one word. An overlong field cannot match its retained prefix.
   Max_Word : constant Positive := Packages.Max_Source_Length + 16;
   type Word is record
      Data : String (1 .. Max_Word) := (others => ' ');
      Last : Natural range 0 .. Max_Word := 0;
      Long : Boolean := False;
   end record;

   function Matches (Item : Word; Value : String) return Boolean is
     ("### ++
  Why.Native.matchesProgram.text ++
  driver_chars% r###")
     with Global => null;

   --  The longest selected row is the 56-field package EK_GLOBALS
   --  for the scalar worker. Saturate one past it. Continue feeding
   --  the entry scanner even after saturation.
   type Tail_Step is (Need_Kind, Find_Calls, Need_Count, Need_Target,
                      "### ++
  List.intercalate (driver_chars% ", ") (Entries.trailer.map Entries.Guard.label) ++
  driver_chars% r###", Done, Invalid);
   type Globals_Tail is record
      Step : Tail_Step := Need_Kind;
      Entity, Target : Word;
      One : Boolean := False;
   end record;
   type Word_Array is array (1 .. 57) of Word;
   type Line is record
      Fields : Word_Array;
      Count : Natural range 0 .. Word_Array'Last := 0;
      Tail : Globals_Tail;
      In_Word, Absolute_Dependency : Boolean := False;
   end record;

   procedure Tail_Word (Tail : in out Globals_Tail; Item : Word) with Global => null is
   begin
      "### ++
  Entries.tailWord.source ++
  driver_chars% r###"
   end Tail_Word;

   procedure Append (Row : in out Line; C : Character) with Global => null is
   begin
      "### ++
  (Native.append (α := Native.Combined)).source,
  driver_chars% r###"
   end Append;

   Version_Prefix : constant String := "### ++
  literal (Ali.Tag.word .family) ++
  driver_chars% r###";
   Patch_First : constant Positive := Version_Prefix'Last + 1;
   function Supported (Item : Word) return Boolean is
     (not Item.Long and then Item.Last >= Patch_First
      and then Item.Data (Version_Prefix'Range) = Version_Prefix
      and then (Item.Last = Patch_First or else Item.Data (Patch_First) /= '0')
      and then (for all I in Patch_First .. Item.Last => Item.Data (I) in '0' .. '9'))
     with Global => null;

   subtype Hash is String (1 .. 8);
   type Section is (Need_Body, Need_Spec, Need_Dependency, Need_Version, Graph, Finished);
   type Worker_Set is array (Tasks.Worker_Index) of Boolean;
   type Entry_Item is ("### ++
  List.intercalate (driver_chars% ", ") (Entries.slots.map Entries.Item.label) ++
  driver_chars% r###");
   type Entry_Set is array (Entry_Item) of Boolean;
"###,
  Periodic.declaration,
  ['\n'],
  ScalarWorkers.Report.Graph.declaration,
  driver_chars% r###"
   type Parser is record
      Good : Boolean := True;
      Part : Section := "### ++
  Native.initialSection.label,
  driver_chars% r###";
      Spec_Hash : Hash := (others => ' ');
      Release : Word;
      Root, Singleton : Boolean := False;
      Actions : Packages.Routine_Set := Packages.Empty_Routine_Set;
      Instances, Calls, Locks : Worker_Set := (others => False);
      Seen : Entry_Set := (others => False);
      Timing : Periodic_Set := (others => False);
      Scalar : Scalar_Graph;
   end record;

   --  U identifies each physical unit. The selected D record supplies
   --  the common specification checksum, including in Main's ALI.
   procedure Header_Row
     (State : in out Parser; Row : Line; Main : Boolean; Stem, Unit_Name : String)
     with Global => null, Pre => Row.Count > 0 and then Bounded (Stem) and then Bounded (Unit_Name)
   is
      F : Word_Array renames Row.Fields;
   begin
      if Matches (F (1), "### ++
  literal (Ali.Tag.word .unitRow) ++
  driver_chars% r###") then
         if State.Part = Need_Body then
            State.Good := Row.Count >= 4
              and then Matches (F (2), (if Main then "### ++
  literal Ali.mainName ++
  driver_chars% r###" else Unit_Name) & "### ++
  literal (Ali.Tag.word .bodyMark) ++
  driver_chars% r###")
              and then Matches (F (3), (if Main then "### ++
  literal (Ali.Tag.word .mainFile) ++
  driver_chars% r###" else Stem & "### ++
  literal (Ali.Tag.word .adb) ++
  driver_chars% r###"));
            "### ++
  Native.Section.assignByMain Native.afterBody,
  driver_chars% r###"
         else
            State.Good := State.Part = Need_Spec and then Row.Count >= 4
              and then Matches (F (2), Unit_Name & "### ++
  literal (Ali.Tag.word .specMark) ++
  driver_chars% r###") and then Matches (F (3), Stem & "### ++
  literal (Ali.Tag.word .ads) ++
  driver_chars% r###");
            "### ++
  Native.afterSpec.assign,
  driver_chars% r###"
         end if;
      elsif Matches (F (1), "### ++
  literal (Ali.Tag.word .dependency) ++
  driver_chars% r###") then
         if Row.Count < 2 then
            State.Good := False;
         elsif Matches (F (2), Stem & "### ++
  literal (Ali.Tag.word .ads) ++
  driver_chars% r###") then
            State.Good := State.Part = Need_Dependency and then Row.Count = 5
              and then not F (4).Long and then F (4).Last = Hash'Length
              and then (for all I in Hash'Range => F (4).Data (I) in '0' .. '9' | 'a' .. 'f' | 'A' .. 'F')
              and then Matches (F (5), Unit_Name & "### ++
  literal (Ali.Tag.word .specMark) ++
  driver_chars% r###");
            State.Spec_Hash := F (4).Data (Hash'Range);
            "### ++
  Native.afterDependency.assign,
  driver_chars% r###"
         end if;
      elsif Matches (F (1), "### ++
  literal (Ali.Tag.word .version) ++
  driver_chars% r###") then
         State.Good := State.Part = Need_Version and then Row.Count = 4
           and then Matches (F (2), "### ++
  literal (Ali.Tag.word .spark) ++
  driver_chars% r###") and then Matches (F (3), "### ++
  literal (Ali.Tag.word .fsf) ++
  driver_chars% r###")
           and then Supported (F (4));
         State.Release := F (4);
         "### ++
  Native.afterVersion.assign ++
  driver_chars% r###"
      elsif Matches (F (1), "### ++
  literal (Ali.Tag.word .graph),
  driver_chars% r###") then
         State.Good := False;
      end if;
   end Header_Row;

   function Required (Item : Entry_Item; Main, Has_Entry : Boolean) return Boolean is
     ("### ++
  Entries.required.source ++
  driver_chars% r###")
     with Global => null;

   --  The producer uses the anonymous type for direct calls and locking,
   --  but the object itself for the queue and the worker's entry call.
   --  Zero is the producer's queue operand, not a bound on live callers.
"### ++
  Entries.entryMatch.source,
  ['\n', '\n'],
  Periodic.source,
  ['\n', '\n'],
  ScalarWorkers.Report.Graph.source,
  driver_chars% r###"

   type Worker_Row is (Instance, Direct, Locking);

   procedure Graph_Row
     (State : in out Parser; Row : Line; Main, Has_Entry : Boolean; Source, Unit_Name : String;
      Info : Packages.Metadata; Workers : Tasks.Topology)
     with Global => null, Pre => Bounded (Unit_Name)
   is
      F : Word_Array renames Row.Fields;
      Object_Name : constant String := Unit_Name & "### ++
  literal separator.toList ++
  driver_chars% r###" & Spelling (Source, Info.Protected_Object);
      Kind : Worker_Row;
   begin
      if Row.Count < 2 or else not Matches (F (1), "### ++
  literal graphTag.toList ++
  driver_chars% r###") then
         State.Good := False;
         return;
      elsif Matches (F (2), "### ++
  literal (Ali.Tag.word .finish) ++
  driver_chars% r###") then
         State.Good := Row.Count = 2;
         "### ++
  Native.afterMarker.assign ++
  driver_chars% r###"
         return;
      elsif "### ++
  ScalarWorkers.Report.Graph.selected ++
  driver_chars% r###" then
         Check_Scalar (State, Row, Main, Source, Unit_Name, Info, Workers);
         return;
      "### ++
  Entries.inspect.source,
  driver_chars% r###"
      elsif Matches (F (2), "### ++
  literal singletonTag.toList ++
  driver_chars% r###") then
         State.Good := not Main and then not State.Singleton and then Row.Count = 4
           and then Matches (F (3), Object_Name) and then Matches (F (4), "### ++
  literal defaultPriority.toList ++
  driver_chars% r###");
         State.Singleton := True;
         return;
      elsif Matches (F (2), "### ++
  ['"'] ++ Kind.direct.tag.toList ++ ['"'] ++
  driver_chars% r###") then
         --  Only the unit root and the actions have empty direct sets.
         if Row.Count = 4 then
            if Matches (F (3), (if Main then "### ++
  literal Ali.mainName ++
  driver_chars% r###" else Unit_Name)) then
               State.Good := not State.Root and then Matches (F (4), "0");
               State.Root := True;
               return;
            elsif not Main then
               for R in 1 .. Info.Protected_Routine_Count loop
                  if Matches (F (3), Object_Name & "### ++
  literal actionSuffix.toList,
  driver_chars% r###" & Spelling (Source, Info.Routines (R).Spec_Name)) then
                     State.Good := not State.Actions (R) and then Matches (F (4), "0");
                     State.Actions (R) := True;
                     return;
                  end if;
               end loop;
            end if;
            State.Good := False;
            return;
         end if;
"###,
  Native.periodicCall.source,
  driver_chars% r###"
         Kind := Direct;
      elsif Matches (F (2), "### ++
  ['"'] ++ Kind.instanceRow.tag.toList ++ ['"'] ++
  driver_chars% r###") then
         Kind := Instance;
      elsif Matches (F (2), "### ++
  ['"'] ++ Kind.locking.tag.toList ++ ['"'] ++
  driver_chars% r###") then
         Kind := Locking;
      else
         --  Other analyses include scope references to the package's
         --  tasks even in Main. They contribute no owners or edges.
         return;
      end if;

      if Main or else Row.Count /= 5 then State.Good := False; return; end if;
      for I in 1 .. Workers.Count loop
         declare
            Item : constant Tasks.Worker := Workers.Items (I);
            Worker_Name : constant String := Unit_Name & "### ++
  literal separator.toList ++
  driver_chars% r###" & Spelling (Source, "### ++
  WorkerName.declaration.render ++
  driver_chars% r###");
            --  Bound_Worker checks the spelling at this call site against
            --  the resolved operation declaration before either ALI is read.
            Target : constant String := Object_Name & "### ++
  literal actionSuffix.toList ++
  driver_chars% r###" & Spelling (Source, "### ++
  WorkerName.operation.render ++
  driver_chars% r###");
         begin
            if Matches (F (3), Worker_Name & "### ++
  literal taskSuffix.toList,
  driver_chars% r###") then
               case Kind is
                  "### ++
  Kind.instanceRow.branch (pattern .instanceRow) ++
  driver_chars% r###"
                  "### ++
  Kind.direct.branch (pattern .direct) ++
  driver_chars% r###"
                  "### ++
  Kind.locking.branch (pattern .locking),
  driver_chars% r###"
               end case;
               return;
            end if;
         end;
      end loop;
      State.Good := False;
   end Graph_Row;

   function Covered
     (State : Parser; Main, Has_Entry : Boolean; Info : Packages.Metadata; Workers : Tasks.Topology) return Boolean is
     ("### ++
  driver_chars% "if " ++ ScalarWorkers.Report.Graph.selected ++
  driver_chars% " then State.Part = Finished and then Scalar_Covered (State.Scalar, Main)\n      else " ++
  Native.coverage.source ++
  driver_chars% r###")
     with Global => null;

   procedure Read_Unit
     (Final, Phase_One : String; Main : Boolean; Source, Stem, Unit_Name : String;
      Info : Packages.Metadata; Workers : Tasks.Topology;
      Spec_Checksum : out Hash; Release : out Word; Good : out Boolean)
     with Global => (In_Out => Ada.Text_IO.File_System),
       Pre => Silver_Platform.Valid_Path (Final) and then Silver_Platform.Valid_Path (Phase_One)
         and then Bounded (Stem) and then Bounded (Unit_Name)
   is
      use Silver_Libc;
      Has_Entry : constant Boolean := Uses_Entry (Source, Info);
      Left, Right : System.Address;
      State : Parser;
      Row : Line;
      A, B : Interfaces.C.int;
      C : Character := ASCII.NUL;
      EOF : Boolean := False;
   begin
      "### ++
  Native.reader.source,
  driver_chars% r###"
   end Read_Unit;

   procedure Assess
     (Report_Directory, Package_Stem, Source : String;
      Info : Silver_Package_Bindings.Metadata; Workers : Silver_Static_Tasks.Topology;
      Complete : out Boolean)
   is
   begin
      Complete := False;
      if not Bound_Inventory (Source, Info, Workers)"### ++
  p.outerSource ++
  driver_chars% r###"
      then return; end if;
      declare
         Directory : constant String (1 .. Report_Directory'Length) := Report_Directory;
         Stem : constant String (1 .. Package_Stem'Length) := Package_Stem;
         Unit_Name : constant String := Spelling (Source, (Info.Name_First, Info.Name_After));
         Main : constant String := "### ++
  File.main.render ++
  driver_chars% r###";
         Main_Phase_One : constant String := "### ++
  File.mainPhase.render ++
  driver_chars% r###";
         Unit_File : constant String := "### ++
  File.library.render ++
  driver_chars% r###";
         Unit_Phase_One : constant String := "### ++
  File.libraryPhase.render ++
  driver_chars% r###";
         Main_Checksum, Unit_Checksum : Hash;
         Main_Release, Unit_Release : Word;
         Good : Boolean;
      begin
         if "### ++
  p.innerSource ++
  driver_chars% r###"
         then
            "### ++
  p.one.render ++
  driver_chars% r###"
            if Good then
               "### ++
  p.two.render ++
  driver_chars% r###"
               Complete := Good and then Main_Checksum = Unit_Checksum
                 and then Main_Release.Data (1 .. Main_Release.Last) = Unit_Release.Data (1 .. Unit_Release.Last);
            end if;
         end if;
      end;
   end Assess;
end Silver_Static_Task_Evidence;
"###]

theorem spec_exact : Source.taskEvidenceSpec = String.ofList specification := by
  kernel_exact (Eq.refl Source.taskEvidenceSpec)

theorem body_exact : Source.taskEvidenceBody = String.ofList program.render := by
  kernel_exact (Eq.refl Source.taskEvidenceBody)

end Silver.Packages.ProtectedObjects.StaticTasks.Graph
