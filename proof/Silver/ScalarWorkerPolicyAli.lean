module

public import Silver.ScalarWorkerPolicy
public import Silver.StaticTaskAliProgram

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Report.Graph
open StaticTasks.Policy
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Ali (Bytes Line)

/-- The package has separate entries for the singleton, the anonymous
protected type, the ordinary helper and each of the two task types. -/
inductive Entity | root | feed | take | publish | function | first | second
  deriving DecidableEq, Repr

def entities : List Entity := [.root, .feed, .take, .publish, .function, .first, .second]

def Entity.owner : Entity → Owner
  | .root => .unit
  | .feed => .action 1
  | .take => taker
  | .publish => publisher
  | .function => helper
  | .first => task true
  | .second => task false

def Entity.worker : Entity → Bool
  | .first | .second => true
  | _ => false

def Entity.computes (first : Bool) : Entity → Bool
  | .first => first
  | .second => !first
  | _ => false

def Entity.targets (first : Bool) (e : Entity) : List Entity :=
  if e.computes first then [.take, .function, .publish]
  else if e.worker then [.feed] else []

theorem same_targets (first : Bool) (e : Entity) :
    (e.targets first).map Entity.owner = targets true first e.owner := by
  cases first <;> cases e <;> rfl

structure Names where
  base : StaticTasks.Graph.Names
  helperName : String
  first : Bool

def names (s : Source) (spell : PackageBindings.NameSpan → String) : Names :=
  let base := StaticTasks.Graph.names spell s.info [s.first, s.second]
  ⟨base, base.libraryName ++ StaticTasks.Graph.separator ++
    spell (s.info.routineAt recipe.helper).specName, s.workerFirst⟩

def Entity.name (n : Names) (main : Bool) : Entity → String
  | .root => if main then "main" else n.base.libraryName
  | .feed => n.base.action 1
  | .take => n.base.action recipe.take
  | .publish => n.base.action recipe.publish
  | .function => n.helperName
  | .first => n.base.worker 1 ++ StaticTasks.Graph.taskSuffix
  | .second => n.base.worker 2 ++ StaticTasks.Graph.taskSuffix

def objects (n : Names) := [n.base.singleton, n.base.worker 1, n.base.worker 2]

def directNames (n : Names) (e : Entity) :=
  (e.targets n.first).map (Entity.name n false)

/-- The producer key is the object prefix. Its first locking call is the
representative even when the same task publishes through the singleton. -/
def representative (n : Names) (e : Entity) : String :=
  (if e.computes n.first then Entity.take else .feed).name n false

theorem call_roles (n : Names) (e : Entity) (computing : e.computes n.first = true) :
    directNames n e = [n.base.action 2, n.helperName, n.base.action 3] ∧
      representative n e = n.base.action 2 := by
  simp [directNames, Entity.targets, computing, Entity.name, representative, recipe]

/-- Counting and requiring all keys is sufficient for an unordered
producer field, including the three-element direct and synchronized sets. -/
def setMatches (expected actual : List String) : Bool :=
  decide (actual.length = expected.length) &&
    expected.all fun x => decide (x ∈ actual)

private theorem permute {xs ys : List String} (distinct : xs.Nodup)
    (length : ys.length = xs.length) (hit : xs ⊆ ys) : ys.Perm xs := by
  induction xs generalizing ys with
  | nil => simpa using length
  | cons x xs ih =>
    have found := hit (List.mem_cons_self ..)
    have placed := List.perm_cons_erase found
    have shorter : (ys.erase x).length = xs.length := by
      have equal := placed.length_eq
      simp only [List.length_cons] at length equal
      omega
    refine placed.trans ((ih (List.nodup_cons.mp distinct).2 shorter ?_).cons _)
    intro y member
    have all := placed.mem_iff.mp (hit (List.mem_cons_of_mem x member))
    exact (List.mem_cons.mp all).resolve_left
      (fun eq => (List.nodup_cons.mp distinct).1 (eq ▸ member))

theorem set_iff (xs ys : List String) (distinct : xs.Nodup) :
    setMatches xs ys = true ↔ ys.Perm xs := by
  simp only [setMatches, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h => permute distinct h.1 (fun {_} member => h.2 _ member),
    fun perm => ⟨perm.length_eq, fun _ h => perm.mem_iff.mpr h⟩⟩

inductive Stage | empty | instanceRow | direct | dependencies | locking | globals
  deriving DecidableEq, Repr

def stages : List Stage := [.empty, .instanceRow, .direct, .dependencies, .locking, .globals]

def Stage.tag : Stage → String
  | .empty => ""
  | .instanceRow => StaticTasks.Graph.Kind.instanceRow.tag
  | .direct => StaticTasks.Graph.Kind.direct.tag
  | .dependencies => "EK_PROOF_DEPENDENCIES"
  | .locking => StaticTasks.Graph.Kind.locking.tag
  | .globals => "EK_GLOBALS"

/-- The incoming tag determines the state to be written, subject to the
old-state and task-only guards in Check_Scalar. -/
def before (worker : Bool) : Stage → Option Stage
  | .empty => none
  | .instanceRow => if worker then some .empty else none
  | .direct => some (if worker then .instanceRow else .empty)
  | .dependencies => some .direct
  | .locking => if worker then some .dependencies else none
  | .globals => some (if worker then .locking else .dependencies)

def progress (worker : Bool) (state : Stage) : List Stage → Bool
  | [] => decide (state = .globals)
  | h :: t => decide (before worker h = some state) && progress worker h t

def plan (worker : Bool) : List Stage :=
  if worker then [.instanceRow, .direct, .dependencies, .locking, .globals]
  else [.direct, .dependencies, .globals]

private def suffixOf (worker : Bool) : Stage → Option (List Stage)
  | .empty => some (plan worker)
  | .instanceRow => if worker then some [.direct, .dependencies, .locking, .globals] else none
  | .direct => some (if worker then [.dependencies, .locking, .globals] else [.dependencies, .globals])
  | .dependencies => some (if worker then [.locking, .globals] else [.globals])
  | .locking => if worker then some [.globals] else none
  | .globals => some []

private theorem remaining (worker : Bool) (state : Stage) (rows : List Stage) :
    progress worker state rows = true ↔ suffixOf worker state = some rows := by
  induction rows generalizing state with
  | nil => cases worker <;> cases state <;> decide
  | cons h t ih =>
    rw [progress, Bool.and_eq_true, ih]
    cases worker <;> cases state <;> cases h <;> simp [suffixOf, plan, before]

theorem progress_iff (worker : Bool) (rows : List Stage) :
    progress worker .empty rows = true ↔ rows = plan worker := by
  rw [remaining, suffixOf, Option.some.injEq, eq_comm]

inductive Shared | singleton | queue | volatiles | synchronized
  deriving DecidableEq, Repr

def shared : List Shared := [.singleton, .queue, .volatiles, .synchronized]

def Shared.tag : Shared → String
  | .singleton => StaticTasks.Graph.singletonTag
  | .queue => "EK_MAX_QUEUE_LENGTH"
  | .volatiles => "EK_VOLATILES"
  | .synchronized => "EK_SYNCHRONIZED"

def Shared.operands (n : Names) : Shared → List String
  | .singleton => [n.base.singleton, StaticTasks.Graph.defaultPriority]
  | .queue => [n.base.entryName, "0"]
  | .volatiles => ["AR", "1", n.base.singleton, "AW", "1", n.base.singleton, "ER", "0", "EW", "0"]
  | .synchronized => "3" :: objects n

inductive Field | fixed (s : String) | triple

def Field.width : Field → Nat
  | .fixed _ => 1
  | .triple => 3

def fields (n : Names) : List Field → List String → Bool
  | [], xs => xs.isEmpty
  | .fixed s :: tail, x :: xs => (x == s) && fields n tail xs
  | .triple :: tail, a :: b :: c :: xs => setMatches (objects n) [a,b,c] && fields n tail xs
  | _, _ => false

def fixed (xs : List String) : List Field := xs.map Field.fixed

def Entity.kind (main : Bool) : Entity → String
  | .root => if main then "E_PROCEDURE" else "E_PACKAGE"
  | .feed | .publish => "E_PROCEDURE"
  | .take => "E_ENTRY"
  | .function => "E_FUNCTION"
  | .first | .second => "E_TASK_TYPE"

def Entity.profile (n : Names) (main : Bool) (e : Entity) : List String :=
  ["local", "FALSE", e.kind main] ++
    (if e.worker || e == .take then [] else [if main || e == .function then "FALSE" else "TRUE"]) ++
    ["ORIGIN_FLOW"] ++ (if e == .root then ["0"] else ["1", n.base.libraryName])

def effectNames (n : Names) (worker : Bool) (pref : String) : List String :=
  let obj := if worker then ["1", n.base.singleton] else ["0"]
  [pref ++ "_proof_in", "0", pref ++ "_input"] ++ obj ++ [pref ++ "_output"] ++ obj

def callsPart := ["calls_proof", "0", "calls", "0", "calls_conditional", "0"]

def flags (packageUnit : Bool) (e : Entity) :=
  if e.worker then [] else
    [if packageUnit || e == .function then "TRUE" else "FALSE", "FALSE", "FALSE", "FALSE",
      if packageUnit then "FALSE" else "TRUE", "FALSE"]

def entryCalls (n : Names) (e : Entity) :=
  ["ENTRY_CALLS"] ++ (if e.computes n.first then ["1", n.base.entryName] else ["0"]) ++
    ["SUSPENDS_ON", "0", "UNSYNCH_ACCESSES", "0"]

def initializers : List Field :=
  [.fixed "initializes", .fixed "3", .triple, .fixed "refined_initializes", .fixed "3", .triple]
def locals : List Field :=
  [.fixed "local_packages", .fixed "0", .fixed "local_var", .fixed "3", .triple]

/-- Full field language after GG, EK_GLOBALS and the resolved entity.
Private cells never become external globals. The only unordered groups
are the three object triples on the package. -/
def globals (n : Names) (main : Bool) (e : Entity) : List Field :=
  let pkg := e == .root && !main
  fixed (e.profile n main ++ effectNames n e.worker "proper" ++ effectNames n e.worker "refined") ++
    (if pkg then initializers else []) ++ fixed callsPart ++ (if pkg then locals else []) ++
    fixed (flags pkg e ++ entryCalls n e)

def width (main first : Bool) (e : Entity) : Nat :=
  if e.worker then (if e.computes first then 38 else 37)
  else if e = .root ∧ !main then 56 else if e = .root ∨ e = .take then 39 else 40

private theorem fixed_width (xs : List String) :
    ((fixed xs).map Field.width).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((Field.fixed x :: fixed xs).map Field.width).sum = _
    rw [List.map_cons, List.sum_cons, Field.width, ih, List.length_cons, Nat.add_comm]

private theorem profile_width (n : Names) (main : Bool) (e : Entity) :
    (e.profile n main).length = (if e.worker || e == .root || e == .take then 6 else 7) := by
  cases e <;> rfl

private theorem effects_width (n : Names) (worker : Bool) (p : String) :
    (effectNames n worker p).length = (if worker then 8 else 6) := by cases worker <;> rfl

private theorem flags_width (unit : Bool) (e : Entity) :
    (flags unit e).length = (if e.worker then 0 else 6) := by cases e <;> rfl

private theorem trailer_width (n : Names) (e : Entity) :
    (entryCalls n e).length = (if e.computes n.first then 7 else 6) := by
  unfold entryCalls
  cases e.computes n.first <;> rfl

private theorem group_width (pkg : Bool) :
    (((if pkg then initializers else []).map Field.width).sum = (if pkg then 10 else 0)) ∧
    (((if pkg then locals else []).map Field.width).sum = (if pkg then 7 else 0)) := by
  cases pkg <;> exact ⟨rfl, rfl⟩

set_option maxHeartbeats 450000 in
theorem globals_width (n : Names) (main : Bool) (e : Entity) :
    3 + ((globals n main e).map Field.width).sum = width main n.first e ∧
      width main n.first e < 57 := by
  simp only [globals, List.map_append, List.sum_append, fixed_width, List.length_append,
    profile_width, effects_width, flags_width, trailer_width, (group_width _).1, (group_width _).2]
  cases n.first <;> cases main <;> cases e <;> decide

def operands (n : Names) (main : Bool) (e : Entity) (xs : List String) : Stage → Bool
  | .empty => false
  | .instanceRow =>
    decide (xs = [n.base.worker (if e = .first then 1 else 2), "1"])
  | .direct =>
    let names := directNames n e
    (xs.head? == some (toString names.length)) && setMatches names xs.tail
  | .dependencies => decide (xs = ["0"])
  | .locking => decide (xs = [n.base.singleton, representative n e])
  | .globals => decide (min (xs.length + 3) 57 = width main n.first e) && fields n (globals n main e) xs

theorem direct_iff (n : Names) (main : Bool) (e : Entity) (xs : List String)
    (distinct : (directNames n e).Nodup) :
    operands n main e xs .direct = true ↔
      xs.head? = some (toString (directNames n e).length) ∧ xs.tail.Perm (directNames n e) := by
  simp only [operands, Bool.and_eq_true, beq_iff_eq, set_iff _ _ distinct]

end Silver.Packages.ProtectedObjects.ScalarWorkers.Report.Graph
