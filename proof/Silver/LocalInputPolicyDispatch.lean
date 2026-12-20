module

public import Silver.LocalInputPolicyClaims
public meta import Silver.ProtectedToolLiterals

@[expose] public section
namespace Silver.LocalInput.Policy

/-- Claim_Registry separates the existing task table from the five
reader and Main cells. The libc interface admits no decoded claim, so
the old task operations remain selected there, as for other jobs. -/
inductive Route | tasks | input
  deriving DecidableEq

def route : Option Job → Route
  | some .reader | some (.main _) => .input
  | _ => .tasks

structure Registry (α : Type) where
  tasks : α
  input : List Slot

def freshClaim {α} (job : Option Job) (seen : Registry α) (c : Claim) (old : α → Bool) : Bool :=
  match route job with
  | .input => decide (c.index ∉ seen.input)
  | .tasks => old seen.tasks

def addClaim {α} (job : Option Job) (seen : Registry α) (c : Claim) (old : α → α) : Registry α :=
  match route job with
  | .input => {seen with input := c.index :: seen.input}
  | .tasks => {seen with tasks := old seen.tasks}

def claimsComplete {α} (job : Option Job) (seen : Registry α) (n : Needs) (old : α → Prop) : Prop :=
  match job with
  | some .reader => .elaboration ∈ seen.input ∧ .readerSafety ∈ seen.input ∧ .readerPost ∈ seen.input
  | some (.main v) =>
    (.mainSafety ∈ seen.input ↔ n.safety = true) ∧
    (.mainEffects ∈ seen.input ↔ n.effects = true) ∧ (Job.main v).live n
  | _ => old seen.tasks

theorem tasks_unchanged {α} (seen : Registry α) (c : Claim) (n : Needs)
    (check : α → Bool) (add : α → α) (complete : α → Prop) :
    freshClaim none seen c check = check seen.tasks ∧
    (addClaim none seen c add).tasks = add seen.tasks ∧
    (addClaim none seen c add).input = seen.input ∧
    (claimsComplete none seen n complete ↔ complete seen.tasks) :=
  ⟨rfl, rfl, rfl, Iff.rfl⟩

theorem input_cells {α} {j : Job} (selected : route (some j) = .input)
    (seen : Registry α) (c : Claim) (check : α → Bool) (add : α → α) :
    (freshClaim (some j) seen c check = true ↔ c.index ∉ seen.input) ∧
    (addClaim (some j) seen c add).tasks = seen.tasks ∧
    (addClaim (some j) seen c add).input = c.index :: seen.input := by
  simp [freshClaim, addClaim, selected]

theorem allowed_slot {j : Job} {es : List Entry} (ok : ∀ e ∈ es, EntryOK j e)
    {s : Slot} (present : s ∈ es.map Entry.slot) : j.allowed s.claim = true := by
  obtain ⟨e, mem, rfl⟩ := List.mem_map.mp present
  have h := (ok e mem).allowed
  unfold Entry.slot
  rwa [claim_inverse h]

theorem input_complete {α} {j : Job} (selected : route (some j) = .input)
    (tasks : α) (es : List Entry) (n : Needs) (old : α → Prop)
    (ok : ∀ e ∈ es, EntryOK j e) :
    claimsComplete (some j) ⟨tasks, es.map Entry.slot⟩ n old ↔
    (∀ s, s ∈ es.map Entry.slot ↔ j.requiredSlot n s = true) ∧ j.live n := by
  have denied : ∀ s, j.allowed s.claim = false → s ∉ es.map Entry.slot := by
    intro s bad mem
    exact Bool.false_ne_true (bad.symm.trans (allowed_slot ok mem))
  cases j with
  | libc => contradiction
  | reader =>
    have a := denied .mainSafety rfl
    have b := denied .mainEffects rfl
    constructor
    · rintro ⟨e, s, p⟩
      exact ⟨fun slot => by cases slot <;> simp_all [Job.requiredSlot], trivial⟩
    · rintro ⟨all, _⟩
      exact ⟨(all _).mpr rfl, (all _).mpr rfl, (all _).mpr rfl⟩
  | main v =>
    have a := denied .elaboration rfl
    have b := denied .readerSafety rfl
    have c := denied .readerPost rfl
    constructor
    · rintro ⟨s, e, live⟩
      exact ⟨fun slot => by cases slot <;> simp_all [Job.requiredSlot], live⟩
    · rintro ⟨all, live⟩
      exact ⟨all .mainSafety, all .mainEffects, live⟩

namespace Code

def entity : Entity → List Char
  | .main => driver_chars% "Main_Entity"
  | .inputPackage => driver_chars% "Input_Package"
  | .readLine => driver_chars% "Read_Line"
  | .putLine => driver_chars% "Put_Line"
  | .readByte => driver_chars% "Read_Byte"
  | .setExitStatus => driver_chars% "Set_Exit_Status"
  | .inputLibc => driver_chars% "Input_Libc_Package"
  | .other => driver_chars% "Unknown"

def view : View → List Char
  | .eliminated => driver_chars% "Input_Eliminated"
  | .readOnly => driver_chars% "Read_Only_Main"
  | .replyOnly => driver_chars% "Reply_Only_Main"
  | .both => driver_chars% "Read_Reply_Main"

def slot : Slot → List Char
  | .elaboration => driver_chars% "Elaboration"
  | .readerSafety => driver_chars% "Reader_Safety"
  | .readerPost => driver_chars% "Reader_Post"
  | .mainSafety => driver_chars% "Main_Safety"
  | .mainEffects => driver_chars% "Main_Effects"

def selected : List Char := driver_chars% "Input_Audit | Reader_Body"

def views : List View := [.eliminated, .readOnly, .replyOnly, .both]
def retained (test : View → Bool) :=
  List.intercalate (driver_chars% " | ") ((views.filter test).map view)

def entities : List Entity := [.main, .inputPackage, .readLine, .putLine, .inputLibc, .readByte,
                               .setExitStatus, .other]

def members (test : Entity → Bool) :=
  List.intercalate (driver_chars% " | ") ((entities.filter test).map entity)

def coverage (j : Job) (c : Coverage) :=
  members fun e => decide (j.coverage e = some c)

theorem views_complete (v : View) : v ∈ views := by cases v <;> decide
theorem entities_complete (e : Entity) : e ∈ entities := by cases e <;> decide

def permissions : List Char :=
  driver_chars% r###"if Scope.Job in Input_Audit then
        (if Scope.Origin = Application_Claim then Name = "### ++ entity .main ++
  driver_chars% r###" and then not Is_Post
         else Scope.Owner = Main_Entity and then
           ((Name = "### ++ entity .readLine ++
  driver_chars% r###" and then Read_Retained (Scope.Job))
            or else (Name = "### ++ entity .putLine ++
  driver_chars% r###" and then Reply_Retained (Scope.Job))))
      elsif Scope.Job = Reader_Body then
        (if Scope.Origin = Application_Claim then
           not Is_Effects and then (Name = "### ++ entity .readLine ++
  driver_chars% " or else (Name = " ++ entity .inputPackage ++
  driver_chars% r###" and then not Is_Post))
         else Scope.Owner = Read_Line and then not Is_Post and then Name in "### ++
  members (fun e => Job.reader.requiredReference Slot.readerSafety.claim ⟨e, .safety⟩) ++
  driver_chars% r###")
      elsif Scope.Job = Input_Libc_Interface then False
      "###

def assumptions : List Char :=
  driver_chars% r###"if Scope.Job in Input_Audit then
        (declare Need : constant Predicate_Set :=
           (Effects_Token => True, others => Scope.Origin = Application_Assumption);
         begin Seen = Assumption_Sets'
           ("### ++ entity .readLine ++
  driver_chars% r###" => (if Read_Retained (Scope.Job) then Need else No_Predicates),
            "### ++ entity .putLine ++
  driver_chars% r###" => (if Reply_Retained (Scope.Job) then Need else No_Predicates),
            others => No_Predicates))
      elsif Scope.Job = Reader_Body then
        (if Scope.Owner = "### ++ entity .inputPackage ++
  driver_chars% r###" then Seen = No_Assumptions
         else Seen = Assumption_Sets'
           ("### ++ members (fun e => Job.reader.requiredReference Slot.readerPost.claim ⟨e, .effects⟩) ++
  driver_chars% r###" => (Effects_Token | AoRTE_Token => True, Post_Token => False),
            others => No_Predicates))
      else "###

end Code
end Silver.LocalInput.Policy
