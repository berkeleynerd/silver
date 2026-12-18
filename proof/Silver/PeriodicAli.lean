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
  ⟨driver_chars% r###"(Workers.Count >= 1 and then Workers.Items (1).Timing.Period_MS > 0)
      or else (Workers.Count = 2 and then Workers.Items (2).Timing.Period_MS > 0)"###,
   fun ws =>
     (decide (ws.length ≥ 1) && decide (0 < (ws[0]?.map (·.timing.periodMS)).getD 0)) ||
     (decide (ws.length = 2) && decide (0 < (ws[1]?.map (·.timing.periodMS)).getD 0))⟩

def producer : Fragment (List Reader.Worker → Nat) :=
  ⟨driver_chars% "if Workers.Items (1).Timing.Period_MS > 0 then 1 else 2",
   fun ws => if 0 < (ws[0]?.map (·.timing.periodMS)).getD 0 then 1 else 2⟩

def other (index : Nat) := if index = 1 then 2 else 1

def consumer : Fragment (List Reader.Worker → Nat) :=
  ⟨driver_chars% "if Producer (Workers) = 1 then 2 else 1", fun ws => other (producer.run ws)⟩

def aligned : Fragment (List Reader.Worker → Bool → Bool) :=
  ⟨driver_chars% r###"Workers.Items (Producer (Workers)).Target = 1
      and then (if Has_Entry then
        Workers.Count = 2 and then Workers.Items (Consumer (Workers)).Target = 2
        and then Workers.Items (Consumer (Workers)).Timing.Period_MS = 0
        else Workers.Count = 1)"###,
   fun ws has =>
     decide ((ws[producer.run ws - 1]?.map Reader.Worker.target).getD 0 = 1) &&
       if has then
         decide (ws.length = 2) &&
         decide ((ws[consumer.run ws - 1]?.map Reader.Worker.target).getD 0 = 2) &&
         decide ((ws[consumer.run ws - 1]?.map (·.timing.periodMS)).getD 0 = 0)
       else decide (ws.length = 1)⟩

theorem producer_index {ws : List Reader.Worker} (on : enabled.run ws = true) :
    0 < producer.run ws ∧ producer.run ws ≤ ws.length := by
  simp only [enabled, producer, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at on ⊢
  split <;> omega

/-- Alignment is a fact about the admitted source. It must be derived
independently of the producer's physical census. -/
def Aligned (u : Job) (ws : List Reader.Worker) : Prop :=
  enabled.run ws = true → aligned.run ws (Entries.declared u) = true

theorem ordinary {ws : List Reader.Worker} (off : ∀ w ∈ ws, w.timing.periodMS = 0) :
    enabled.run ws = false := by
  have zero (i : Nat) : (ws[i]?.map (·.timing.periodMS)).getD 0 = 0 := by
    cases found : ws[i]? with
    | none => rfl
    | some w => exact off _ (List.mem_of_getElem? found)
  simp [enabled, zero]

/-- Both declaration orders select the one positive-period worker. The
other slot, if present, calls the entry without a timing record. -/
theorem roles {ws : List Reader.Worker} {has : Bool} (i : Fin ws.length)
    (layout : (ws.length = 1 ∧ has = false) ∨ (ws.length = 2 ∧ has = true))
    (timed : ws[i].timing.periodMS ≠ 0) (owner : ws[i].target = 1)
    (peer : ∀ j : Fin ws.length, j ≠ i → ws[j].target = 2 ∧ ws[j].timing = {}) :
    enabled.run ws = true ∧ producer.run ws = i.val + 1 ∧ aligned.run ws has = true := by
  cases ws with
  | nil => exact Fin.elim0 i
  | cons a rest =>
    cases rest with
    | nil =>
      have index : i = ⟨0, by simp⟩ := Fin.ext (by have bound : i.val < 1 := i.isLt; exact Nat.eq_zero_of_le_zero (by omega))
      subst i
      have pos : 0 < a.timing.periodMS := Nat.pos_of_ne_zero timed
      have target : a.target = 1 := owner
      simp [enabled, producer, aligned, pos, target, show has = false by simpa using layout]
    | cons b tail =>
      have length : tail.length = 0 := by simp only [List.length_cons] at layout; omega
      cases List.eq_nil_of_length_eq_zero length
      have entry : has = true := by simpa using layout
      have index : i = ⟨0, by simp⟩ ∨ i = ⟨1, by simp⟩ := by
        have bound : i.val < 2 := i.isLt
        rw [Fin.ext_iff, Fin.ext_iff]
        simp only
        omega
      rcases index with rfl | rfl
      · have pos : 0 < a.timing.periodMS := Nat.pos_of_ne_zero timed
        have target : a.target = 1 := owner
        have peerFields : b.target = 2 ∧ b.timing = {} := peer ⟨1, by simp⟩ (by intro eq; have := congrArg Fin.val eq; contradiction)
        simp [enabled, producer, consumer, other, aligned, pos, Nat.ne_of_gt pos, entry, target, peerFields]
      · have pos : 0 < b.timing.periodMS := Nat.pos_of_ne_zero timed
        have target : b.target = 1 := owner
        have peerFields : a.target = 2 ∧ a.timing = {} := peer ⟨0, by simp⟩ (by intro eq; have := congrArg Fin.val eq; contradiction)
        simp [enabled, producer, consumer, other, aligned, pos, entry, target, peerFields]

structure Env where
  main : Bool
  timed : Bool
  has : Bool
  producer : Nat
  aligned : Bool
  ns : Names

def Env.consumer (e : Env) := other e.producer

def context (u : Job) (ws : List Reader.Worker) (m : Bool) : Env :=
  ⟨m, enabled.run ws, Entries.declared u, producer.run ws, aligned.run ws (Entries.declared u), forJob u ws⟩

inductive Item
  | root | action | instanceRow | calls | proof | lock | effects
  | remote | initialized | volatiles | synchronized
  | entryProof | consumerInstance | consumerCalls | consumerProof | consumerLock
  | consumerEffects | mailboxSync
  deriving DecidableEq, Repr

def mailboxSlots : List Item :=
  [.entryProof, .consumerInstance, .consumerCalls, .consumerProof, .consumerLock,
   .consumerEffects, .mailboxSync]

def slots : List Item :=
  [.root, .action, .instanceRow, .calls, .proof, .lock, .effects,
   .remote, .initialized, .volatiles, .synchronized] ++ mailboxSlots

theorem member (k : Item) : k ∈ slots := by cases k <;> decide

def required : Fragment (Env → Item → Bool) :=
  ⟨driver_chars% r###"if Main then Item = Unit_Proof
      elsif Item = Synchronized_Objects then not Has_Entry
      elsif Item in Entry_Proof .. Mailbox_Sync then Has_Entry
      else True"###,
   fun e k => if e.main then k == .root
     else if k = .synchronized then !e.has
     else if k ∈ mailboxSlots then e.has else true⟩

def prior : Item → Option Item
  | .calls => some .instanceRow
  | .proof => some .calls
  | .lock => some .proof
  | .effects => some .lock
  | .consumerCalls => some .consumerInstance
  | .consumerProof => some .consumerCalls
  | .consumerLock => some .consumerProof
  | .consumerEffects => some .consumerLock
  | _ => none

/-- Names are bound to the declaration table, with no author-supplied
spelling for the runtime package or its external state. -/
inductive Value
  | literal (s : String)
  | root | unit | action | worker | task | singleton
  | entryAction | entryName | peer | peerTask
  deriving DecidableEq, Repr

def Value.bytes (e : Env) : Value → Bytes
  | .literal s => s.toList
  | .root => if e.main then Ali.mainName else e.ns.libraryName.toList
  | .unit => e.ns.libraryName.toList
  | .action => (e.ns.action 1).toList
  | .worker => (e.ns.worker e.producer).toList
  | .task => (e.ns.worker e.producer ++ taskSuffix).toList
  | .entryAction => (e.ns.action 2).toList
  | .entryName => e.ns.entryName.toList
  | .peer => (e.ns.worker e.consumer).toList
  | .peerTask => (e.ns.worker e.consumer ++ taskSuffix).toList
  | .singleton => e.ns.singleton.toList

def proofTag := "EK_PROOF_DEPENDENCIES"
def remoteTag := "EK_REMOTE_STATES"
def initTag := "EK_PREDEF_INIT_ENTITIES"
def volatileTag := "EK_VOLATILES"
def syncTag := "EK_SYNCHRONIZED"

def Item.tag : Item → String
  | .root | .action | .proof | .entryProof | .consumerProof => proofTag
  | .instanceRow | .consumerInstance => Kind.instanceRow.tag
  | .calls | .consumerCalls => Kind.direct.tag
  | .lock | .consumerLock => Kind.locking.tag
  | .effects | .consumerEffects => "EK_GLOBALS"
  | .remote => remoteTag
  | .initialized => initTag
  | .volatiles => volatileTag
  | .synchronized | .mailboxSync => syncTag

def Item.third : Item → Value
  | .root => .root
  | .action => .action
  | .instanceRow | .calls | .proof | .lock | .effects => .task
  | .remote | .initialized => .literal "1"
  | .volatiles => .literal "AR"
  | .synchronized => .literal "3"
  | .entryProof => .entryAction
  | .consumerInstance | .consumerCalls | .consumerProof | .consumerLock | .consumerEffects => .peerTask
  | .mailboxSync => .literal "4"

def runtime (suffix : String) : Value := .literal ("ada___ada__real_time__" ++ suffix)
def clockState := runtime "clock_time"
def callees : List Value :=
  [.action, runtime "clock", runtime "Oadd", runtime "Osubtract",
   runtime "milliseconds", runtime "seconds"]
def inputs : List Value := [.singleton, clockState]

/-- Each group occupies consecutive columns, in any order within that
group. In particular both occurrences of the input set are checked. -/
def fixed (s : String) : List Value := [.literal s]

def effects (count : String) (reads : List Value) (entries : List (List Value)) : List (List Value) :=
  [fixed "local", fixed "FALSE", fixed "E_TASK_TYPE", fixed "ORIGIN_FLOW", fixed "1", [.unit],
   fixed "proper_proof_in", fixed "0", fixed "proper_input", fixed count, reads,
   fixed "proper_output", fixed "1", [.singleton],
   fixed "refined_proof_in", fixed "0", fixed "refined_input", fixed count, reads,
   fixed "refined_output", fixed "1", [.singleton],
   fixed "calls_proof", fixed "0", fixed "calls", fixed "0", fixed "calls_conditional", fixed "0",
   fixed "ENTRY_CALLS"] ++ entries ++ [fixed "SUSPENDS_ON", fixed "0", fixed "UNSYNCH_ACCESSES", fixed "0"]

def mailboxObjects : List Value := [.singleton, .worker, .peer, clockState]

def Item.groups : Item → List (List Value)
  | .root | .action | .entryProof | .consumerProof => [fixed "0"]
  | .instanceRow => [[.worker], fixed "1"]
  | .calls => [fixed "6", callees]
  | .proof => [fixed "1", [runtime "milliseconds"]]
  | .lock => [[.singleton], [.action]]
  | .effects => Periodic.effects "2" inputs [fixed "0"]
  | .remote | .initialized => [[clockState]]
  | .volatiles =>
      [fixed "2", inputs, fixed "AW", fixed "2", inputs, fixed "ER", fixed "0", fixed "EW", fixed "0"]
  | .synchronized => [[.singleton, .worker, clockState]]
  | .consumerInstance => [[.peer], fixed "1"]
  | .consumerCalls => [fixed "1", [.entryAction]]
  | .consumerLock => [[.singleton], [.entryAction]]
  | .consumerEffects => Periodic.effects "1" [.singleton] [fixed "1", [.entryName]]
  | .mailboxSync => [mailboxObjects]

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
  worker : (e.ns.worker e.producer).length ≤ Ali.maxWord
  task : (e.ns.worker e.producer ++ taskSuffix).length ≤ Ali.maxWord
  singleton : e.ns.singleton.length ≤ Ali.maxWord
  entryAction : e.has = true → (e.ns.action 2).length ≤ Ali.maxWord
  entryName : e.has = true → e.ns.entryName.length ≤ Ali.maxWord
  peer : e.has = true → (e.ns.worker e.consumer).length ≤ Ali.maxWord
  peerTask : e.has = true → (e.ns.worker e.consumer ++ taskSuffix).length ≤ Ali.maxWord

def Value.small (has : Bool) : Value → Bool
  | .literal value => decide (value.length ≤ Ali.maxWord)
  | .entryAction | .entryName | .peer | .peerTask => has
  | _ => true

theorem parameters (e : Env) (k : Item) (needed : required.run e k = true) :
    k.tag.length ≤ Ali.maxWord ∧ k.third.small e.has = true ∧
      k.columns.all (fun c => c.value.small e.has) = true := by
  cases has : e.has
  · cases k <;> first | decide | (cases m : e.main <;> simp [required, m, has, mailboxSlots] at needed)
  · cases k <;> decide

theorem size {e : Env} (room : Room e) (v : Value) (small : v.small e.has = true) :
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
  | entryAction => simpa only [Value.bytes, String.length_toList] using room.entryAction small
  | entryName => simpa only [Value.bytes, String.length_toList] using room.entryName small
  | peer => simpa only [Value.bytes, String.length_toList] using room.peer small
  | peerTask => simpa only [Value.bytes, String.length_toList] using room.peerTask small

theorem atWord_exact (row : Line) (i : Nat) (value : Bytes) (small : value.length ≤ Ali.maxWord) :
    atWord row i value = true ↔ row[i]? = some value := by
  unfold atWord
  cases row[i]? with
  | none => simp
  | some w => simp [Entries.field, Entries.literal_match small]

theorem test_exact {e : Env} (room : Room e) (k : Item) (row : Line)
    (needed : required.run e k = true) : test e k row = true ↔ Shape e k row := by
  obtain ⟨tag, third, all⟩ := parameters e k needed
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
