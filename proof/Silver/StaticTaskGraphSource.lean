module

public import Silver.StaticTaskAli
public import Silver.ProtectedAliNativeResolve
public import Silver.ProtectedToolRoute
public import Silver.TaskEvidenceSpecSource
public import Silver.TaskEvidenceBodySource
public meta import Silver.ProtectedToolLiterals
public meta import Silver.CertificateWitness

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Graph
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Driver (Job)
open Ali (Files Bytes)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def literal := Ali.Native.quote

/-- Both routes use the same name validator and fold the original
one-based slice. The task route supplies its own declaration and call
spans to the shared, rendered Spelling function. -/
theorem native_names (unit : Job) (workers : List Reader.Worker) :
    names (String.ofList ∘ Ali.Native.spellingCode.run unit) unit.analysis.packageInfo workers =
      forJob unit workers := by
  rw [Ali.Native.spelling_eq, forJob]

/-- The active data slice and Long flag are the same as in the finite
reader. A field longer than Max_Word cannot equal even its own prefix. -/
def matchesFields : List String → List String → Bool
  | [], [] => true
  | item :: rest, value :: tail =>
    Ali.Native.matchBytes (Ali.Native.capture item.toList) value.toList && matchesFields rest tail
  | _, _ => false

theorem fields_exact (row expected : List String) :
    matchesFields row expected = true ↔ fits row = true ∧ row = expected := by
  induction row generalizing expected with
  | nil => cases expected <;> simp [matchesFields, fits]
  | cons field rest ih =>
    cases expected with
    | nil => simp [matchesFields]
    | cons value tail =>
      have same : field.toList = value.toList ↔ field = value := by
        exact ⟨fun h => by simpa only [String.ofList_toList] using congrArg String.ofList h,
          fun h => h ▸ rfl⟩
      have width : fits (field :: rest) = true ↔ field.length ≤ Ali.maxWord ∧ fits rest = true := by
        simp [fits]
      rw [matchesFields, Bool.and_eq_true, Ali.Native.match_capture, Ali.matchesWord,
        decide_eq_true_eq, String.length_toList, same, ih, width, List.cons.injEq]
      exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
        fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

/-- The native counter saturates at six. Every selected record checks
an exact count strictly below saturation before reading the operands. -/
theorem saturated_count (ns : Names) (main : Bool) (key : Key) (row : List String) :
    min row.length 6 = (physical ns main key).length ↔
      row.length = (physical ns main key).length := by
  have short : (physical ns main key).length < 6 := by
    cases key with
    | worker k i => cases k <;> exact (by decide : 5 < 6)
    | _ => exact (by decide : 4 < 6)
  omega

def WorkerName.render : WorkerName → Bytes
  | .declaration => driver_chars% "Item.Declaration"
  | .operation => driver_chars% "Item.Operation_Name"

def Operand.render : Operand → List Char
  | .worker => driver_chars% "Worker_Name"
  | .one => ['"', '1', '"']
  | .target => driver_chars% "Target"
  | .objectName => driver_chars% "Object_Name"

def Kind.label : Kind → List Char
  | .instanceRow => driver_chars% "Instance"
  | .direct => driver_chars% "Direct"
  | .locking => driver_chars% "Locking"

def Kind.register : Kind → List Char
  | .instanceRow => driver_chars% "State.Instances (I)"
  | .direct => driver_chars% "State.Calls (I)"
  | .locking => driver_chars% "State.Locks (I)"

def Kind.branch (k : Kind) (p : Pattern) : List Char :=
  driver_chars% "when " ++ k.label ++ driver_chars% " =>\n                     State.Good := " ++
  (if p.needsCall then Kind.direct.register ++ driver_chars% " and then " else []) ++
  driver_chars% "not " ++ k.register ++ driver_chars% "\n                       and then Matches (F (4), " ++
  p.first.render ++ driver_chars% ") and then Matches (F (5), " ++ p.second.render ++
  driver_chars% ");\n                     " ++ k.register ++ driver_chars% " := True;"

inductive File | main | mainPhase | library | libraryPhase

def File.read (files : Files) : File → Bytes
  | .main => files.main
  | .mainPhase => files.mainPhaseOne
  | .library => files.packageFinal
  | .libraryPhase => files.packagePhaseOne

def File.head : File → String
  | .main => "/main~1.ali"
  | .mainPhase => "/phase1/main~1.ali"
  | .library => "/"
  | .libraryPhase => "/phase1/"

def File.indexed : File → Bool
  | .main | .mainPhase => false
  | .library | .libraryPhase => true

def extension := "~1.ali"

def File.path (input : Driver.Gate.TaskInput) (f : File) : String :=
  input.directory ++ f.head ++ (if f.indexed then input.stem ++ extension else "")

/-- A stream is available only when opening, reading through EOF and
closing that path succeed. This is the stable I/O interpretation of the
same four path expressions used by the source reconstruction. -/
def openFiles (input : Driver.Gate.TaskInput) (lookup : String → Option Bytes) : Option Files := do
  let main ← lookup (File.main.path input)
  let mainPhase ← lookup (File.mainPhase.path input)
  let library ← lookup (File.library.path input)
  let libraryPhase ← lookup (File.libraryPhase.path input)
  return ⟨main, mainPhase, library, libraryPhase⟩

def File.render (f : File) : List Char :=
  driver_chars% "Directory & " ++ ['"'] ++ f.head.toList ++ ['"'] ++
    (if f.indexed then driver_chars% " & Stem & " ++ ['"'] ++ extension.toList ++ ['"'] else [])

def File.label : File → List Char
  | .main => driver_chars% "Main"
  | .mainPhase => driver_chars% "Main_Phase_One"
  | .library => driver_chars% "Unit_File"
  | .libraryPhase => driver_chars% "Unit_Phase_One"

structure Call where
  main : Bool
  final : File
  phase : File

def first : Call := ⟨true, .main, .mainPhase⟩
def second : Call := ⟨false, .library, .libraryPhase⟩

def Call.invoke (call : Call) (unit : Job) (workers : List Reader.Worker) (files : Files) :=
  read unit workers call.main (call.final.read files) (call.phase.read files)

def Call.render (call : Call) : List Char :=
  driver_chars% "Read_Unit (" ++ call.final.label ++ driver_chars% ", " ++ call.phase.label ++
    (if call.main then driver_chars% ", True," else driver_chars% ", False,") ++
    driver_chars% " Source, Stem, Unit_Name, Info, Workers,\n" ++
    (if call.main then driver_chars% "                       Main_Checksum, Main_Release, Good);"
     else driver_chars% "                          Unit_Checksum, Unit_Release, Good);")

structure Program where
  one : Call
  two : Call

def program : Program := ⟨first, second⟩

/-- An invalid inventory, missing file, open/read/close failure or invalid
path fails before either checksum can authorize the driver. Files are stable
observations at the four paths of this particular driver invocation. -/
def Program.execute (p : Program) (input : Driver.Gate.TaskInput)
    (valid : Bool) (files : Option Files) : Bool :=
  if !valid then false else
  match files with
  | none => false
  | some streams =>
    if input.stem = Driver.stem (Driver.packageName input.unit.sources input.unit.analysis.packageInfo) then
      match p.one.invoke input.unit input.workers streams with
      | none => false
      | some one =>
        match p.two.invoke input.unit input.workers streams with
        | none => false
        | some two => compare one two
    else false

theorem calls (unit : Job) (workers : List Reader.Worker) (files : Files) :
    program.execute (Driver.Gate.taskCall.inputs unit workers) true (some files) =
      assess unit workers files := by
  rw [Driver.Gate.taskCall_inputs, Program.execute]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem calls_at_paths (unit : Job) (workers : List Reader.Worker) (files : Files)
    (lookup : String → Option Bytes)
    (stable : ∀ f : File, lookup (f.path (Driver.Gate.taskCall.inputs unit workers)) =
      some (f.read files)) :
    let input := Driver.Gate.taskCall.inputs unit workers
    program.execute input true (openFiles input lookup) = assess unit workers files := by
  dsimp only
  have readAll : openFiles (Driver.Gate.taskCall.inputs unit workers) lookup = some files := by
    rw [openFiles, stable .main, stable .mainPhase, stable .library, stable .libraryPhase]
    rfl
  rw [readAll, calls]

theorem fail_closed (input : Driver.Gate.TaskInput) (files : Option Files) :
    program.execute input false files = false ∧ program.execute input true none = false :=
  ⟨rfl, rfl⟩

/-- After the exact final marker the native root and singleton bits,
action array and three independent worker arrays must agree with these
tests. All positive indices beyond the active counts remain clear. -/
def CoveredFlags (main : Bool) (actions workers : Nat) (s : State) : Prop :=
  Key.root ∈ s ∧ (Key.singleton ∈ s ↔ main = false) ∧
  (∀ r, 0 < r → (Key.action r ∈ s ↔ main = false ∧ r ≤ actions)) ∧
  ∀ i, 0 < i →
    (Key.worker .instanceRow i ∈ s ↔ main = false ∧ i ≤ workers) ∧
    (Key.worker .direct i ∈ s ↔ Key.worker .instanceRow i ∈ s) ∧
    (Key.worker .locking i ∈ s ↔ Key.worker .instanceRow i ∈ s)

theorem covered_flags {ns main actions workers rows s}
    (scan : List.foldlM (consume ns main actions workers) [] rows = some s) :
    covered main actions workers s = true ↔ CoveredFlags main actions workers s := by
  constructor
  · intro full
    have cell := (covered_exact scan).mp full
    refine ⟨(cell .root).mpr rfl, ?_, ?_, ?_⟩
    · simp [cell, active]
    · intro r positive
      simp [cell, active, positive]
    · intro i positive
      simp [cell, active, positive]
  · intro valid
    apply List.all_eq_true.mpr
    intro key member
    have enabled := selected_exact.mp member
    apply decide_eq_true
    cases key with
    | root => exact valid.1
    | singleton => exact valid.2.1.mpr (by simpa [active] using enabled)
    | action i =>
      simp [active] at enabled
      exact (valid.2.2.1 i enabled.2.1).mpr ⟨enabled.1, enabled.2.2⟩
    | worker kind i =>
      simp [active] at enabled
      obtain ⟨registered, calls, locks⟩ := valid.2.2.2 i enabled.2.1
      have present := registered.mpr ⟨enabled.1, enabled.2.2⟩
      cases kind with
      | instanceRow => exact present
      | direct => exact calls.mpr present
      | locking => exact locks.mpr present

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

def Program.render (p : Program) : List Char :=
  driver_chars% r###"with Interfaces.C;
with System;
with Silver_Application_Report_Metadata;
with Silver_Application_Units;
with Silver_Libc;
with Silver_Platform;

package body Silver_Static_Task_Evidence with SPARK_Mode => On is
   package Metadata renames Silver_Application_Report_Metadata;
   package Packages renames Silver_Package_Bindings;
   package Tasks renames Silver_Static_Tasks;
   package Units renames Silver_Application_Units;
   use type Interfaces.C.int;
   use type System.Address;
   use type Packages.Routine_Kind;
   use type Packages.Routine_Set;

   function Bound_Worker
     (Source : String; Info : Packages.Metadata; Item : Tasks.Worker) return Boolean is
     (Packages.In_Unit ("### ++
  WorkerName.declaration.render ++
  driver_chars% r###", Info.Units (Units.Package_Specification))
      and then Packages.In_Unit (Item.Completion, Info.Units (Units.Package_Body))
      and then Packages.In_Unit (Item.Closing, Info.Units (Units.Package_Body))
      and then Packages.In_Unit (Item.Object_Name, Info.Units (Units.Package_Body))
      and then Packages.In_Unit ("### ++
  WorkerName.operation.render ++
  driver_chars% r###", Info.Units (Units.Package_Body))
      and then Packages.Same_Name (Source, Item.Completion, "### ++
  WorkerName.declaration.render ++
  driver_chars% r###")
      and then Packages.Same_Name (Source, Item.Closing, "### ++
  WorkerName.declaration.render ++
  driver_chars% r###")
      and then Packages.Same_Name (Source, Item.Object_Name, Info.Protected_Object)
      and then Item.Target in 1 .. Info.Protected_Routine_Count
      and then Packages.Same_Name (Source, "### ++
  WorkerName.operation.render ++
  driver_chars% r###", Info.Routines (Item.Target).Spec_Name))
     with Global => null;

   function Bound_Inventory
     (Source : String; Info : Packages.Metadata; Workers : Tasks.Topology) return Boolean is
     (Packages.Complete_Metadata (Source, Info) and then Packages.Has_Main_Declaration (Source, Info)
      and then Info.Export_Count = 0 and then Info.Parameter_Count = 0
      and then Info.State_Count = Info.Protected_State_Count and then Info.State_Count > 0
      and then Info.Routine_Count = Info.Protected_Routine_Count
      and then Info.Routine_Count in 1 .. Workers.Count
      and then not Info.Main_Acquires_Protected and then Info.Main_Direct_Callees = Packages.Empty_Routine_Set
      and then (for all I in 1 .. Workers.Count => Bound_Worker (Source, Info, Workers.Items (I)))
      and then (for all R in 1 .. Info.Routine_Count =>
        Info.Routines (R).Kind = Packages.Procedure_Routine and then Info.Routines (R).Count = 0
        and then (for some I in 1 .. Workers.Count => Workers.Items (I).Target = R)))
     with Global => null;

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

   --  Selected graph rows have at most five fields. Saturating at six
   --  detects trailing data without bounding the size of unrelated rows.
   type Word_Array is array (1 .. 5) of Word;
   type Line is record
      Fields : Word_Array;
      Count : Natural range 0 .. Word_Array'Last + 1 := 0;
      In_Word, Absolute_Dependency : Boolean := False;
   end record;

   procedure Append (Row : in out Line; C : Character) with Global => null is
   begin
      if not Row.In_Word then
         Row.In_Word := True;
         if Row.Count <= Word_Array'Last then Row.Count := Row.Count + 1; end if;
         if Row.Count in Word_Array'Range then
            Row.Fields (Row.Count).Last := 0;
            Row.Fields (Row.Count).Long := False;
         end if;
      end if;
      if Row.Count not in Word_Array'Range then return; end if;
      --  Only an absolute configuration dependency can contain high bytes.
      --  Its path may be quoted and contain spaces.
      if Row.Count = 2 and then C = '/' and then Matches (Row.Fields (1), "### ++
  literal (Ali.Tag.word .dependency) ++
  driver_chars% r###")
        and then (Row.Fields (2).Last = 0
          or else (Row.Fields (2).Last = 1 and then Row.Fields (2).Data (1) = '"'))
      then
         Row.Absolute_Dependency := True;
      end if;
      declare
         Index : constant Positive := Row.Count;
         Item : Word renames Row.Fields (Index);
      begin
         if Item.Last = Max_Word then
            Item.Long := True;
         else
            Item.Last := Item.Last + 1;
            Item.Data (Item.Last) := C;
         end if;
      end;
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
   type Parser is record
      Good : Boolean := True;
      Part : Section := Need_Body;
      Spec_Hash : Hash := (others => ' ');
      Release : Word;
      Root, Singleton : Boolean := False;
      Actions : Packages.Routine_Set := Packages.Empty_Routine_Set;
      Instances, Calls, Locks : Worker_Set := (others => False);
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
            State.Part := (if Main then Need_Dependency else Need_Spec);
         else
            State.Good := State.Part = Need_Spec and then Row.Count >= 4
              and then Matches (F (2), Unit_Name & "### ++
  literal (Ali.Tag.word .specMark) ++
  driver_chars% r###") and then Matches (F (3), Stem & "### ++
  literal (Ali.Tag.word .ads) ++
  driver_chars% r###");
            State.Part := Need_Dependency;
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
            State.Part := Need_Version;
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
         State.Part := Graph;
      elsif Matches (F (1), "### ++
  literal (Ali.Tag.word .graph) ++
  driver_chars% r###") then
         State.Good := False;
      end if;
   end Header_Row;

   type Worker_Row is (Instance, Direct, Locking);

   procedure Graph_Row
     (State : in out Parser; Row : Line; Main : Boolean; Source, Unit_Name : String;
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
         State.Part := Finished;
         return;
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
  literal actionSuffix.toList ++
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
            --  the resolved procedure declaration before either ALI is read.
            Target : constant String := Object_Name & "### ++
  literal actionSuffix.toList ++
  driver_chars% r###" & Spelling (Source, "### ++
  WorkerName.operation.render ++
  driver_chars% r###");
         begin
            if Matches (F (3), Worker_Name & "### ++
  literal taskSuffix.toList ++
  driver_chars% r###") then
               case Kind is
                  "### ++
  Kind.instanceRow.branch (pattern .instanceRow) ++
  driver_chars% r###"
                  "### ++
  Kind.direct.branch (pattern .direct) ++
  driver_chars% r###"
                  "### ++
  Kind.locking.branch (pattern .locking) ++
  driver_chars% r###"
               end case;
               return;
            end if;
         end;
      end loop;
      State.Good := False;
   end Graph_Row;

   function Covered
     (State : Parser; Main : Boolean; Info : Packages.Metadata; Workers : Tasks.Topology) return Boolean is
     (State.Part = Finished and then State.Root and then State.Singleton = (not Main)
      and then (for all R in Packages.Routine_Index =>
        State.Actions (R) = (not Main and then R <= Info.Protected_Routine_Count))
      and then (for all I in Tasks.Worker_Index =>
        State.Instances (I) = (not Main and then I <= Workers.Count)
        and then State.Calls (I) = State.Instances (I)
        and then State.Locks (I) = State.Instances (I)))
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
      Left, Right : System.Address;
      State : Parser;
      Row : Line;
      A, B : Interfaces.C.int;
      C : Character := ASCII.NUL;
      EOF : Boolean := False;
   begin
      Left := C_Open (Interfaces.C.To_C (Final), Interfaces.C.To_C ("rb"));
      Right := C_Open (Interfaces.C.To_C (Phase_One), Interfaces.C.To_C ("rb"));
      State.Good := Left /= System.Null_Address and then Right /= System.Null_Address;
      while State.Good and then not EOF loop
         A := C_Get (Left); B := C_Get (Right);
         if A /= B then
            State.Good := False;
         elsif A < 0 then
            A := C_Error (Left); B := C_Error (Right);
            EOF := True;
            State.Good := A = 0 and then B = 0;
         elsif A = 0 or else A > 255 or else (A > 127 and then not Row.Absolute_Dependency) then
            State.Good := False;
         else
            C := Character'Val (A);
            if C in ' ' | ASCII.HT | ASCII.CR | ASCII.LF then
               Row.In_Word := False;
            else
               Append (Row, C);
            end if;
         end if;
         if State.Good and then (EOF or else C = ASCII.LF) and then Row.Count > 0 then
            case State.Part is
               when Need_Body .. Need_Version => Header_Row (State, Row, Main, Stem, Unit_Name);
               when Graph => Graph_Row (State, Row, Main, Source, Unit_Name, Info, Workers);
               when Finished => State.Good := False;
            end case;
            Row.Count := 0;
            Row.Absolute_Dependency := False;
         end if;
      end loop;
      if Left /= System.Null_Address then A := C_Close (Left); State.Good := State.Good and then A = 0; end if;
      if Right /= System.Null_Address then B := C_Close (Right); State.Good := State.Good and then B = 0; end if;
      Spec_Checksum := State.Spec_Hash;
      Release := State.Release;
      Good := State.Good and then EOF and then Covered (State, Main, Info, Workers);
   end Read_Unit;

   procedure Assess
     (Report_Directory, Package_Stem, Source : String;
      Info : Silver_Package_Bindings.Metadata; Workers : Silver_Static_Tasks.Topology;
      Complete : out Boolean)
   is
   begin
      Complete := False;
      if not Bound_Inventory (Source, Info, Workers)
        or else not Silver_Platform.Valid_Path (Report_Directory)
        or else Package_Stem'Length not in 1 .. Metadata.Max_Package_Stem_Length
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
         if Stem = Metadata.Package_Stem (Unit_Name)
           and then Silver_Platform.Valid_Path (Main) and then Silver_Platform.Valid_Path (Main_Phase_One)
           and then Silver_Platform.Valid_Path (Unit_File) and then Silver_Platform.Valid_Path (Unit_Phase_One)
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
"###

theorem spec_exact : Source.taskEvidenceSpec = String.ofList specification := by
  kernel_exact (Eq.refl Source.taskEvidenceSpec)

theorem body_exact : Source.taskEvidenceBody = String.ofList program.render := by
  kernel_exact (Eq.refl Source.taskEvidenceBody)

end Silver.Packages.ProtectedObjects.StaticTasks.Graph
