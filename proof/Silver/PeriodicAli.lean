module

public import Silver.StaticTaskAliEntries
public meta import Silver.ProtectedToolLiterals

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Graph.Periodic
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Ali (Bytes Line)
open Ali.Native (Fragment quote)
open Driver (Job)

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

def enabled : Fragment (List Reader.Worker → Bool) :=
  ⟨driver_chars% "Workers.Count = 1 and then Workers.Items (1).Timing.Period_MS > 0",
    fun ws => decide (ws.length = 1) && decide (0 < (ws.head?.map (·.timing.periodMS)).getD 0)⟩

structure Env where
  main : Bool
  timed : Bool
  ns : Names

def context (u : Job) (ws : List Reader.Worker) (m : Bool) : Env :=
  ⟨m, enabled.run ws, forJob u ws⟩

inductive Item
  | root | action | instanceRow | calls | proof | lock | effects
  | remote | initialized | volatiles | synchronized
  deriving DecidableEq, Repr

def slots : List Item :=
  [.root, .action, .instanceRow, .calls, .proof, .lock, .effects,
   .remote, .initialized, .volatiles, .synchronized]

theorem member (k : Item) : k ∈ slots := by cases k <;> decide

def required : Fragment (Env → Item → Bool) :=
  ⟨driver_chars% "not Main or else Item = Unit_Proof", fun e k => !e.main || k == .root⟩

def prior : Item → Option Item
  | .calls => some .instanceRow
  | .proof => some .calls
  | .lock => some .proof
  | .effects => some .lock
  | _ => none

/-- Names are bound to the declaration table, with no author-supplied
spelling for the runtime package or its external state. -/
inductive Value
  | literal (s : String)
  | root | unit | action | worker | task | singleton
  deriving DecidableEq, Repr

def Value.bytes (e : Env) : Value → Bytes
  | .literal s => s.toList
  | .root => if e.main then Ali.mainName else e.ns.libraryName.toList
  | .unit => e.ns.libraryName.toList
  | .action => (e.ns.action 1).toList
  | .worker => (e.ns.worker 1).toList
  | .task => (e.ns.worker 1 ++ taskSuffix).toList
  | .singleton => e.ns.singleton.toList

def proofTag := "EK_PROOF_DEPENDENCIES"
def remoteTag := "EK_REMOTE_STATES"
def initTag := "EK_PREDEF_INIT_ENTITIES"
def volatileTag := "EK_VOLATILES"
def syncTag := "EK_SYNCHRONIZED"

def Item.tag : Item → String
  | .root | .action | .proof => proofTag
  | .instanceRow => Kind.instanceRow.tag
  | .calls => Kind.direct.tag
  | .lock => Kind.locking.tag
  | .effects => "EK_GLOBALS"
  | .remote => remoteTag
  | .initialized => initTag
  | .volatiles => volatileTag
  | .synchronized => syncTag

def Item.third : Item → Value
  | .root => .root
  | .action => .action
  | .instanceRow | .calls | .proof | .lock | .effects => .task
  | .remote | .initialized => .literal "1"
  | .volatiles => .literal "AR"
  | .synchronized => .literal "3"

def runtime (suffix : String) : Value := .literal ("ada___ada__real_time__" ++ suffix)
def clockState := runtime "clock_time"
def callees : List Value :=
  [.action, runtime "clock", runtime "Oadd", runtime "Osubtract",
   runtime "milliseconds", runtime "seconds"]
def inputs : List Value := [.singleton, clockState]

/-- Each group occupies consecutive columns, in any order within that
group. In particular both occurrences of the input set are checked. -/
def fixed (s : String) : List Value := [.literal s]

def Item.groups : Item → List (List Value)
  | .root | .action => [fixed "0"]
  | .instanceRow => [[.worker], fixed "1"]
  | .calls => [fixed "6", callees]
  | .proof => [fixed "1", [runtime "milliseconds"]]
  | .lock => [[.singleton], [.action]]
  | .effects =>
      [fixed "local", fixed "FALSE", fixed "E_TASK_TYPE", fixed "ORIGIN_FLOW", fixed "1", [.unit],
       fixed "proper_proof_in", fixed "0", fixed "proper_input", fixed "2", inputs,
       fixed "proper_output", fixed "1", [.singleton],
       fixed "refined_proof_in", fixed "0", fixed "refined_input", fixed "2", inputs,
       fixed "refined_output", fixed "1", [.singleton],
       fixed "calls_proof", fixed "0", fixed "calls", fixed "0", fixed "calls_conditional", fixed "0",
       fixed "ENTRY_CALLS", fixed "0", fixed "SUSPENDS_ON", fixed "0", fixed "UNSYNCH_ACCESSES", fixed "0"]
  | .remote | .initialized => [[clockState]]
  | .volatiles =>
      [fixed "2", inputs, fixed "AW", fixed "2", inputs, fixed "ER", fixed "0", fixed "EW", fixed "0"]
  | .synchronized => [[.singleton, .worker, clockState]]

structure Column where
  index : Nat
  width : Nat
  value : Value

def columns (start : Nat) : List (List Value) → List Column
  | [] => []
  | group :: rest =>
    group.map (fun v => ⟨start, group.length, v⟩) ++ columns (start + group.length) rest

def Item.columns (k : Item) := Periodic.columns 3 k.groups
def Item.arity (k : Item) := 3 + k.columns.length

def Column.words (row : Line) (c : Column) : Line := (row.drop c.index).take c.width

def Shape (e : Env) (k : Item) (row : Line) : Prop :=
  row.length = k.arity ∧ row[1]? = some k.tag.toList ∧ row[2]? = some (k.third.bytes e) ∧
    ∀ c ∈ k.columns, c.value.bytes e ∈ c.words row

def atWord (row : Line) (i : Nat) (expected : Bytes) : Bool :=
  row[i]?.any fun actual => Entries.field actual expected

def test (e : Env) (k : Item) (row : Line) : Bool :=
  decide (min row.length 40 = k.arity) && atWord row 1 k.tag.toList &&
    atWord row 2 (k.third.bytes e) && k.columns.all fun c =>
      (c.words row).any fun actual => Entries.field actual (c.value.bytes e)

/-- Reserve the last cell for excess fields. All selected positions
are strictly below it, including the final zero in EK_GLOBALS. -/
theorem arity (k : Item) : k.arity < 40 := by cases k <;> decide

theorem indices (k : Item) :
    k.columns.all (fun c => decide (3 ≤ c.index ∧ 0 < c.width ∧ c.index + c.width ≤ k.arity)) = true := by
  cases k <;> decide

structure Room (e : Env) : Prop where
  unit : e.ns.libraryName.length ≤ Ali.maxWord
  action : (e.ns.action 1).length ≤ Ali.maxWord
  worker : (e.ns.worker 1).length ≤ Ali.maxWord
  task : (e.ns.worker 1 ++ taskSuffix).length ≤ Ali.maxWord
  singleton : e.ns.singleton.length ≤ Ali.maxWord

def Value.small : Value → Bool
  | .literal value => decide (value.length ≤ Ali.maxWord)
  | _ => true

theorem parameters (k : Item) :
    k.tag.length ≤ Ali.maxWord ∧ k.third.small = true ∧
      k.columns.all (fun c => c.value.small) = true := by
  cases k <;> decide

theorem size {e : Env} (room : Room e) (v : Value) (small : v.small = true) :
    (v.bytes e).length ≤ Ali.maxWord := by
  cases v with
  | literal s => simpa only [Value.bytes, String.length_toList] using of_decide_eq_true small
  | root =>
    rw [Value.bytes]
    split
    · decide
    · simpa only [String.length_toList] using room.unit
  | unit => simpa only [Value.bytes, String.length_toList] using room.unit
  | action => simpa only [Value.bytes, String.length_toList] using room.action
  | worker => simpa only [Value.bytes, String.length_toList] using room.worker
  | task => simpa only [Value.bytes, String.length_toList] using room.task
  | singleton => simpa only [Value.bytes, String.length_toList] using room.singleton

theorem atWord_exact (row : Line) (i : Nat) (value : Bytes) (small : value.length ≤ Ali.maxWord) :
    atWord row i value = true ↔ row[i]? = some value := by
  unfold atWord
  cases row[i]? with
  | none => simp
  | some w => simp [Entries.field, Entries.literal_match small]

theorem test_exact {e : Env} (room : Room e) (k : Item) (row : Line) :
    test e k row = true ↔ Shape e k row := by
  obtain ⟨tag, third, all⟩ := parameters k
  have short := arity k
  have count : min row.length 40 = k.arity ↔ row.length = k.arity := by omega
  rw [test, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, count,
    atWord_exact _ _ _ (by simpa only [String.length_toList] using tag), atWord_exact _ _ _ (size room _ third),
    List.all_eq_true, Shape, and_assoc, and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  refine forall_congr' fun c => forall_congr' fun mem => ?_
  have bounded := size room c.value (List.all_eq_true.mp all _ mem)
  simp only [List.any_eq_true, Entries.field, Entries.literal_match bounded, exists_eq_right]

end Silver.Packages.ProtectedObjects.StaticTasks.Graph.Periodic
