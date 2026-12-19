module

public import Silver.ScalarWorkerPolicyAliScan
public import Silver.StaticTaskBoundSyntax
public meta import Silver.ProtectedToolLiterals

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Report.Graph
open StaticTasks.Bounds (decimal)

set_option maxRecDepth 8192
set_option maxHeartbeats 950000

def Entity.label : Entity → List Char
  | .root => driver_chars% "Unit_Root"
  | .feed => driver_chars% "Feed_Action"
  | .take => driver_chars% "Take_Action"
  | .publish => driver_chars% "Publish_Action"
  | .function => driver_chars% "Helper"
  | .first => driver_chars% "First_Task"
  | .second => driver_chars% "Second_Task"

def Stage.label : Stage → List Char
  | .empty => driver_chars% "No_Rows"
  | .instanceRow => driver_chars% "Instanced"
  | .direct => driver_chars% "Called"
  | .dependencies => driver_chars% "Dependencies"
  | .locking => driver_chars% "Locked"
  | .globals => driver_chars% "Analyzed"

def Shared.label : Shared → List Char
  | .singleton => driver_chars% "Singleton"
  | .queue => driver_chars% "Queue"
  | .volatiles => driver_chars% "Volatiles"
  | .synchronized => driver_chars% "Synchronized_Objects"

def Entity.operand : Entity → List Char
  | .root => driver_chars% "Unit_Name"
  | .feed => driver_chars% "Feed_Name"
  | .take => driver_chars% "Take_Name"
  | .publish => driver_chars% "Publish_Name"
  | .function => driver_chars% "Helper_Name"
  | .first => driver_chars% "First_Name"
  | .second => driver_chars% "Second_Name"


def states := List.intercalate (driver_chars% ", ") (stages.map Stage.label)
def accounts := List.intercalate (driver_chars% ", ") (entities.map Entity.label)
def switches := List.intercalate (driver_chars% ", ") (shared.map Shared.label)

/-- Decode the old-state guard through the same transition function
as the per-owner progress theorem. Task-only rows have an additional
Is_Task guard in the native program. -/
def prior (task : Bool) (stage : Stage) :=
  ((before task stage).getD .empty).label

def arguments (e : Entity) (first : Bool) :=
  List.intercalate (driver_chars% ", ") ((e.targets first).map Entity.operand)

def quoted (s : String) : List Char := ['"'] ++ s.toList ++ ['"']

def declaration : List Char :=
  List.flatten [
    driver_chars% r###"   --  Per-owner row order is independent of declaration order. Only
   --  tasks have instance and locking records.
   type Scalar_Owner is
     ("###,
    accounts,
    driver_chars% r###");
   type Scalar_Step is ("###,
    states,
    driver_chars% r###");
   type Scalar_Progress is array (Scalar_Owner) of Scalar_Step;
   type Scalar_Graph is record
      Progress : Scalar_Progress := (others => "###,
    Stage.empty.label,
    driver_chars% r###");
      "###,
    switches,
    driver_chars% r###" : Boolean := False;
   end record;"###]

def renderGlobals : List Char :=
  List.flatten [
    driver_chars% r###"   --  Set-valued records need the exact arity and all three distinct
   --  names. Their serialization order need not match the call sites.
   subtype Triple_Start is Positive range 1 .. Word_Array'Last - 2;
   function Triple (F : Word_Array; Start : Triple_Start; A, B, C : String) return Boolean is
     ((for some J in Start .. Start + 2 => Matches (F (J), A))
      and then (for some J in Start .. Start + 2 => Matches (F (J), B))
      and then (for some J in Start .. Start + 2 => Matches (F (J), C)))
     with Global => null;

   --  The protected action's implicit object and the helper's scalar
   --  parameter are not external globals. A worker reads and writes
   --  the singleton. The three package variables are that singleton and
   --  the two tasks, irrespective of the number of private components.
   function Scalar_Globals
     (Row : Line; Owner : Scalar_Owner; Main, Computing : Boolean;
      Unit_Name, Object_Name, Entry_Name, "###,
    Entity.first.operand,
    driver_chars% r###", "###,
    Entity.second.operand,
    driver_chars% r###" : String) return Boolean
     with Global => null
   is
      F : Word_Array renames Row.Fields;
      Is_Task : constant Boolean := Owner in "###,
    Entity.first.label,
    driver_chars% r###" | "###,
    Entity.second.label,
    driver_chars% r###";
      Is_Package : constant Boolean := Owner = "###,
    Entity.root.label,
    driver_chars% r###" and then not Main;
      Base : constant Positive range 10 .. 11 :=
        (if Owner in "###,
    Entity.root.label,
    driver_chars% r###" | "###,
    Entity.take.label,
    driver_chars% r###" or else Is_Task then 10 else 11);
      Calls : constant Positive range 22 .. 32 :=
        (if Is_Package then 32 elsif Is_Task then 26 else Base + 12);
      Flags : constant Positive range 28 .. 45 := (if Is_Package then 45 else Calls + 6);
   begin
      if Row.Count < 37 or else Row.Tail.Step /= Done or else Row.Tail.One /= Computing
        or else not Matches (F (4), "local") or else not Matches (F (5), "FALSE")
        or else not Matches (F (6),
          (case Owner is
             when "###,
    Entity.root.label,
    driver_chars% r###" => (if Main then "###,
    quoted (Entity.feed.kind false),
    driver_chars% r###" else "###,
    quoted (Entity.root.kind false),
    driver_chars% r###"),
             when "###,
    Entity.feed.label,
    driver_chars% r###" | "###,
    Entity.publish.label,
    driver_chars% r###" => "###,
    quoted (Entity.feed.kind false),
    driver_chars% r###",
             when "###,
    Entity.take.label,
    driver_chars% r###" => "###,
    quoted (Entity.take.kind false),
    driver_chars% r###",
             when "###,
    Entity.function.label,
    driver_chars% r###" => "###,
    quoted (Entity.function.kind false),
    driver_chars% r###",
             when "###,
    Entity.first.label,
    driver_chars% r###" | "###,
    Entity.second.label,
    driver_chars% r###" => "###,
    quoted (Entity.first.kind false),
    driver_chars% r###"))
      then return False; end if;
      if Owner /= "###,
    Entity.take.label,
    driver_chars% r###" and then not Is_Task
        and then not Matches (F (7), (if Main or else Owner = "###,
    Entity.function.label,
    driver_chars% r###" then "FALSE" else "TRUE"))
      then return False; end if;
      if not Matches (F (Base - (if Owner = "###,
    Entity.root.label,
    driver_chars% r###" then 2 else 3)), "ORIGIN_FLOW")
        or else (if Owner = "###,
    Entity.root.label,
    driver_chars% r###" then not Matches (F (9), "0")
                 else not Matches (F (Base - 2), "1") or else not Matches (F (Base - 1), Unit_Name))
        or else not Matches (F (Calls), "###,
    quoted (callsPart.getD 0 ""),
    driver_chars% r###") or else not Matches (F (Calls + 1), "0")
        or else not Matches (F (Calls + 2), "###,
    quoted (callsPart.getD 2 ""),
    driver_chars% r###") or else not Matches (F (Calls + 3), "0")
        or else not Matches (F (Calls + 4), "###,
    quoted (callsPart.getD 4 ""),
    driver_chars% r###") or else not Matches (F (Calls + 5), "0")
      then return False; end if;

      if Is_Task then
         return Row.Count = (if Computing then "###,
    decimal (width false true .first),
    driver_chars% r###" else "###,
    decimal (width false false .first),
    driver_chars% r###")
           and then Matches (F (10), "###,
    quoted ("proper" ++ "_proof_in"),
    driver_chars% r###") and then Matches (F (11), "0")
           and then Matches (F (12), "###,
    quoted ("proper" ++ "_input"),
    driver_chars% r###") and then Matches (F (13), "1")
           and then Matches (F (14), Object_Name)
           and then Matches (F (15), "###,
    quoted ("proper" ++ "_output"),
    driver_chars% r###") and then Matches (F (16), "1")
           and then Matches (F (17), Object_Name)
           and then Matches (F (18), "###,
    quoted ("refined" ++ "_proof_in"),
    driver_chars% r###") and then Matches (F (19), "0")
           and then Matches (F (20), "###,
    quoted ("refined" ++ "_input"),
    driver_chars% r###") and then Matches (F (21), "1")
           and then Matches (F (22), Object_Name)
           and then Matches (F (23), "###,
    quoted ("refined" ++ "_output"),
    driver_chars% r###") and then Matches (F (24), "1")
           and then Matches (F (25), Object_Name)
           and then Matches (F (32), "ENTRY_CALLS")
           and then (if Computing then Matches (Row.Tail.Target, Entry_Name));
      end if;
      return Row.Count = Flags + 11
        and then Matches (F (Base), "###,
    quoted ("proper" ++ "_proof_in"),
    driver_chars% r###")
        and then Matches (F (Base + 2), "###,
    quoted ("proper" ++ "_input"),
    driver_chars% r###")
        and then Matches (F (Base + 4), "###,
    quoted ("proper" ++ "_output"),
    driver_chars% r###")
        and then Matches (F (Base + 6), "###,
    quoted ("refined" ++ "_proof_in"),
    driver_chars% r###")
        and then Matches (F (Base + 8), "###,
    quoted ("refined" ++ "_input"),
    driver_chars% r###")
        and then Matches (F (Base + 10), "###,
    quoted ("refined" ++ "_output"),
    driver_chars% r###")
        and then (for all J in 0 .. 5 => Matches (F ((Base + 2 * J) + 1), "0"))
        and then (if Is_Package then
          Matches (F (22), "initializes") and then Matches (F (23), "3")
          and then Triple (F, 24, Object_Name, "###,
    Entity.first.operand,
    driver_chars% r###", "###,
    Entity.second.operand,
    driver_chars% r###")
          and then Matches (F (27), "refined_initializes") and then Matches (F (28), "3")
          and then Triple (F, 29, Object_Name, "###,
    Entity.first.operand,
    driver_chars% r###", "###,
    Entity.second.operand,
    driver_chars% r###")
          and then Matches (F (38), "local_packages") and then Matches (F (39), "0")
          and then Matches (F (40), "local_var") and then Matches (F (41), "3")
          and then Triple (F, 42, Object_Name, "###,
    Entity.first.operand,
    driver_chars% r###", "###,
    Entity.second.operand,
    driver_chars% r###"))
        and then Matches (F (Flags), (if Is_Package or else Owner = "###,
    Entity.function.label,
    driver_chars% r###" then "TRUE" else "FALSE"))
        and then (for all J in 1 .. 3 => Matches (F (Flags + J), "FALSE"))
        and then Matches (F (Flags + 4), (if Is_Package then "FALSE" else "TRUE"))
        and then Matches (F (Flags + 5), "FALSE")
        and then Matches (F (Flags + 6), "ENTRY_CALLS");
   end Scalar_Globals;

"###]

def renderOwner : List Char :=
  List.flatten [
    driver_chars% r###"   procedure Check_Scalar
     (State : in out Parser; Row : Line; Main : Boolean; Source, Unit_Name : String;
      Info : Packages.Metadata; Workers : Tasks.Topology)
     with Global => null, Pre => Bounded (Unit_Name)
   is
      F : Word_Array renames Row.Fields;
      G : Scalar_Graph renames State.Scalar;
      Object_Name : constant String := Unit_Name & "###,
    quoted StaticTasks.Graph.separator,
    driver_chars% r###" & Spelling (Source, Info.Protected_Object);
      "###,
    Entity.feed.operand,
    driver_chars% r###" : constant String := Object_Name & "###,
    quoted StaticTasks.Graph.actionSuffix,
    driver_chars% r###" & Spelling (Source, Info.Routines (1).Spec_Name);
      "###,
    Entity.take.operand,
    driver_chars% r###" : constant String := Object_Name & "###,
    quoted StaticTasks.Graph.actionSuffix,
    driver_chars% r###" & Spelling (Source, Info.Routines ("###,
    decimal recipe.take,
    driver_chars% r###").Spec_Name);
      "###,
    Entity.publish.operand,
    driver_chars% r###" : constant String := Object_Name & "###,
    quoted StaticTasks.Graph.actionSuffix,
    driver_chars% r###" & Spelling (Source, Info.Routines ("###,
    decimal recipe.publish,
    driver_chars% r###").Spec_Name);
      "###,
    Entity.function.operand,
    driver_chars% r###" : constant String := Unit_Name & "###,
    quoted StaticTasks.Graph.separator,
    driver_chars% r###" & Spelling (Source, Info.Routines ("###,
    decimal recipe.helper,
    driver_chars% r###").Spec_Name);
      Entry_Name : constant String := Object_Name & "###,
    quoted StaticTasks.Graph.separator,
    driver_chars% r###" & Spelling (Source, Info.Routines ("###,
    decimal recipe.take,
    driver_chars% r###").Spec_Name);
      "###,
    Entity.first.operand,
    driver_chars% r###" : constant String := Unit_Name & "###,
    quoted StaticTasks.Graph.separator,
    driver_chars% r###" & Spelling (Source, Workers.Items (1).Declaration);
      "###,
    Entity.second.operand,
    driver_chars% r###" : constant String := Unit_Name & "###,
    quoted StaticTasks.Graph.separator,
    driver_chars% r###" & Spelling (Source, Workers.Items (2).Declaration);
      Owner : Scalar_Owner;
   begin
      if Matches (F (2), "EK_FLOW_SCOPE") then
         --  Visibility records include external scopes even in null Main.
         return;
      elsif Row.Count < 4 then
         State.Good := False;
         return;
      elsif Matches (F (2), "###,
    quoted Shared.singleton.tag,
    driver_chars% r###") then
         State.Good := not Main and then not G."###,
    Shared.singleton.label,
    driver_chars% r###" and then Row.Count = 4
           and then Matches (F (3), Object_Name) and then Matches (F (4), "###,
    quoted StaticTasks.Graph.defaultPriority,
    driver_chars% r###");
         G."###,
    Shared.singleton.label,
    driver_chars% r###" := True;
         return;
      elsif Matches (F (2), "###,
    quoted Shared.queue.tag,
    driver_chars% r###") then
         State.Good := not Main and then not G."###,
    Shared.queue.label,
    driver_chars% r###" and then Row.Count = 4
           and then Matches (F (3), Entry_Name) and then Matches (F (4), "0");
         G."###,
    Shared.queue.label,
    driver_chars% r###" := True;
         return;
      elsif Matches (F (2), "###,
    quoted Shared.volatiles.tag,
    driver_chars% r###") then
         State.Good := not Main and then not G."###,
    Shared.volatiles.label,
    driver_chars% r###" and then Row.Count = 12
           and then Matches (F (3), "AR") and then Matches (F (4), "1")
           and then Matches (F (5), Object_Name)
           and then Matches (F (6), "AW") and then Matches (F (7), "1")
           and then Matches (F (8), Object_Name)
           and then Matches (F (9), "ER") and then Matches (F (10), "0")
           and then Matches (F (11), "EW") and then Matches (F (12), "0");
         G."###,
    Shared.volatiles.label,
    driver_chars% r###" := True;
         return;
      elsif Matches (F (2), "###,
    quoted Shared.synchronized.tag,
    driver_chars% r###") then
         State.Good := not Main and then not G."###,
    Shared.synchronized.label,
    driver_chars% r###" and then Row.Count = 6
           and then Matches (F (3), "3") and then Triple (F, 4, Object_Name, "###,
    Entity.first.operand,
    driver_chars% r###", "###,
    Entity.second.operand,
    driver_chars% r###");
         G."###,
    Shared.synchronized.label,
    driver_chars% r###" := True;
         return;
      end if;

      if Matches (F (3), (if Main then "main" else Unit_Name)) then Owner := "###,
    Entity.root.label,
    driver_chars% r###";
      elsif Main then State.Good := False; return;
      elsif Matches (F (3), "###,
    Entity.feed.operand,
    driver_chars% r###") then Owner := "###,
    Entity.feed.label,
    driver_chars% r###";
      elsif Matches (F (3), "###,
    Entity.take.operand,
    driver_chars% r###") then Owner := "###,
    Entity.take.label,
    driver_chars% r###";
      elsif Matches (F (3), "###,
    Entity.publish.operand,
    driver_chars% r###") then Owner := "###,
    Entity.publish.label,
    driver_chars% r###";
      elsif Matches (F (3), "###,
    Entity.function.operand,
    driver_chars% r###") then Owner := "###,
    Entity.function.label,
    driver_chars% r###";
      elsif Matches (F (3), "###,
    Entity.first.operand,
    driver_chars% r###" & "###,
    quoted StaticTasks.Graph.taskSuffix,
    driver_chars% r###") then Owner := "###,
    Entity.first.label,
    driver_chars% r###";
      elsif Matches (F (3), "###,
    Entity.second.operand,
    driver_chars% r###" & "###,
    quoted StaticTasks.Graph.taskSuffix,
    driver_chars% r###") then Owner := "###,
    Entity.second.label,
    driver_chars% r###";
      else State.Good := False; return;
      end if;

"###]

def renderRows : List Char :=
  List.flatten [
    driver_chars% r###"      declare
         Selected : constant Scalar_Owner := Owner;
         Step     : Scalar_Step renames G.Progress (Selected);
         Is_Task : constant Boolean := Owner in "###,
    Entity.first.label,
    driver_chars% r###" | "###,
    Entity.second.label,
    driver_chars% r###";
         Computing : constant Boolean := Is_Task and then
           Workers.Items ((if Owner = "###,
    Entity.first.label,
    driver_chars% r###" then 1 else 2)).Target = "###,
    decimal recipe.take,
    driver_chars% r###";
      begin
         if Matches (F (2), "###,
    quoted Stage.instanceRow.tag,
    driver_chars% r###") then
            State.Good := Is_Task and then Step = "###,
    prior true .instanceRow,
    driver_chars% r###" and then Row.Count = 5
              and then Matches (F (4), (if Owner = "###,
    Entity.first.label,
    driver_chars% r###" then "###,
    Entity.first.operand,
    driver_chars% r###" else "###,
    Entity.second.operand,
    driver_chars% r###"))
              and then Matches (F (5), "1");
            Step := "###,
    Stage.instanceRow.label,
    driver_chars% r###";
         elsif Matches (F (2), "###,
    quoted Stage.direct.tag,
    driver_chars% r###") then
            State.Good := Step = (if Is_Task then "###,
    prior true .direct,
    driver_chars% r###" else "###,
    prior false .direct,
    driver_chars% r###")
              and then (if Computing then Row.Count = 7 and then Matches (F (4), "3")
                          and then Triple (F, 5, "###,
    arguments .first true,
    driver_chars% r###")
                        elsif Is_Task then Row.Count = 5 and then Matches (F (4), "1")
                          and then Matches (F (5), "###,
    Entity.feed.operand,
    driver_chars% r###")
                        else Row.Count = 4 and then Matches (F (4), "0"));
            Step := "###,
    Stage.direct.label,
    driver_chars% r###";
         elsif Matches (F (2), "###,
    quoted Stage.dependencies.tag,
    driver_chars% r###") then
            State.Good := Step = "###,
    prior true .dependencies,
    driver_chars% r###" and then Row.Count = 4 and then Matches (F (4), "0");
            Step := "###,
    Stage.dependencies.label,
    driver_chars% r###";
         elsif Matches (F (2), "###,
    quoted Stage.locking.tag,
    driver_chars% r###") then
            --  GNAT keys this set by object prefix. The entry is the
            --  first acquisition in the computing worker, so a single
            --  row represents both acquisitions of this singleton.
            State.Good := Is_Task and then Step = "###,
    prior true .locking,
    driver_chars% r###" and then Row.Count = 5
              and then Matches (F (4), Object_Name)
              and then Matches (F (5), (if Computing then "###,
    Entity.take.operand,
    driver_chars% r###" else "###,
    Entity.feed.operand,
    driver_chars% r###"));
            Step := "###,
    Stage.locking.label,
    driver_chars% r###";
         elsif Matches (F (2), "###,
    quoted Stage.globals.tag,
    driver_chars% r###") then
            State.Good := Step = (if Is_Task then "###,
    prior true .globals,
    driver_chars% r###" else "###,
    prior false .globals,
    driver_chars% r###")
              and then Scalar_Globals (Row, Owner, Main, Computing, Unit_Name, Object_Name,
                                       Entry_Name, "###,
    Entity.first.operand,
    driver_chars% r###", "###,
    Entity.second.operand,
    driver_chars% r###");
            Step := "###,
    Stage.globals.label,
    driver_chars% r###";
         else
            State.Good := False;
         end if;
      end;
   end Check_Scalar;

   function Scalar_Covered (G : Scalar_Graph; Main : Boolean) return Boolean is
     (G."###,
    Shared.singleton.label,
    driver_chars% r###" = (not Main) and then G."###,
    Shared.queue.label,
    driver_chars% r###" = (not Main)
      and then G."###,
    Shared.volatiles.label,
    driver_chars% r###" = (not Main) and then G."###,
    Shared.synchronized.label,
    driver_chars% r###" = (not Main)
      and then (for all Owner in Scalar_Owner =>
        G.Progress (Owner) = (if not Main or else Owner = "###,
    Entity.root.label,
    driver_chars% r###" then "###,
    Stage.globals.label,
    driver_chars% r###" else "###,
    Stage.empty.label,
    driver_chars% r###")))
     with Global => null;"###]

def source := renderGlobals ++ renderOwner ++ renderRows

def selected := driver_chars% "Info.Protected_Routine_Count = " ++ decimal recipe.actions

end Silver.Packages.ProtectedObjects.ScalarWorkers.Report.Graph
