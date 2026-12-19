module

public import Silver.ScalarWorkerPolicy
public meta import Silver.ProtectedToolLiterals

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Report
open StaticTasks.Policy PackageBindings

/-- The four information records of the flow projection. Accepted
advisories are checked separately, before projecting the successes. -/
inductive Duty | request | candidate | output | termination
  deriving DecidableEq

def Duty.label : Duty → List Char
  | .request => driver_chars% "Request_Witness"
  | .candidate => driver_chars% "Candidate_Witness"
  | .output => driver_chars% "Initialization_Witness_Base + 1"
  | .termination => driver_chars% "Argument_Postconditions + 1"

def Duty.field : Duty → List Char
  | .request => driver_chars% "Scalar.Request"
  | .candidate => driver_chars% "Scalar.Candidate"
  | .output => driver_chars% "Procedures.Parameters (1)"
  | .termination => driver_chars% "Functions.Items (1)"

def Duty.site (s : Source) : Duty → NameSpan
  | .request => s.sites.request
  | .candidate => s.sites.candidate
  | .output => (s.info.parameterAt recipe.output).specName
  | .termination => (s.info.routineAt recipe.helper).specName

def Duty.owner (s : Source) : Duty → Owner
  | .request | .candidate => task s.workerFirst
  | .output => taker
  | .termination => helper

def Duty.body : Duty → Bool
  | .request | .candidate => true
  | .output | .termination => false

def spelling (text : Text) (site : NameSpan) : String :=
  String.ofList ((text.slice site.first (site.after - 1)).bytes.map Char.ofNat)

def Duty.message (s : Source) (text : Text) (d : Duty) : String :=
  let name := spelling text (d.site s)
  if d = .termination then
    "implicit aspect Always_Terminates on \"" ++ name ++ "\" has been proved, subprogram will terminate"
  else "initialization of \"" ++ name ++ "\" proved"

/-- The normalized status bits mean severity info, how_proved flow,
unknown unproved status and no justification or suppression metadata.
File and position are the results of the physical file/coordinate map. -/
structure Success where
  owner : Owner
  body : Bool
  position : Nat
  termination : Bool
  message : String
  info : Bool
  flow : Bool
  unknown : Bool
  unaltered : Bool
  deriving DecidableEq

def Duty.row (s : Source) (text : Text) (d : Duty) : Success :=
  ⟨d.owner s, d.body, (d.site s).first, decide (d = .termination), d.message s text,
    true, true, true, true⟩

def localSlot (s : Source) (owns : Bool) (owner : Owner) (position : Nat) : Option Duty :=
  if !owns || owner != task s.workerFirst || position == 0 then none
  else if position = (Duty.request.site s).first then some .request
  else if position = (Duty.candidate.site s).first then some .candidate
  else none

theorem local_slot_iff (s : Source) (owns : Bool) (owner : Owner) (p : Nat) (d : Duty)
    (distinct : s.sites.request.first ≠ s.sites.candidate.first) :
    localSlot s owns owner p = some d ↔
      owns = true ∧ owner = task s.workerFirst ∧ p ≠ 0 ∧ d.body = true ∧ p = (d.site s).first := by
  cases d <;> simp [localSlot, Duty.site, Duty.body] <;> grind

def expectedFlow (s : Source) (text : Text) (owns : Bool) : List Success :=
  if owns then [Duty.request.row s text, Duty.candidate.row s text, Duty.output.row s text,
    Duty.termination.row s text] else []

theorem distinct_flow (s : Source) (text : Text) (owns : Bool)
    (different : s.sites.request.first ≠ s.sites.candidate.first) :
    (expectedFlow s text owns).Nodup := by
  cases owns <;> simp [expectedFlow, Duty.row, Duty.owner, Duty.site, Duty.body, different,
    task, taker, helper, recipe]

def found (expected : Success) : List Success → Bool → Bool
  | [], seen => seen
  | r :: rows, seen =>
    if r == expected then !seen && found expected rows true else found expected rows seen

theorem found_iff (expected : Success) (rows : List Success) (seen : Bool) :
    found expected rows seen = true ↔ rows.count expected + (if seen then 1 else 0) = 1 := by
  induction rows generalizing seen with
  | nil => cases seen <;> simp [found]
  | cons r rows ih =>
    by_cases hit : r = expected <;> cases seen <;>
      simp [found, hit, ih] <;> omega

def flowCheck (s : Source) (text : Text) (owns : Bool) (rows : List Success) : Bool :=
  let expected := expectedFlow s text owns
  rows.all (fun r => decide (r ∈ expected)) &&
    expected.all (fun r => found r rows false)

theorem flow_iff (s : Source) (text : Text) (owns : Bool) (rows : List Success)
    (different : s.sites.request.first ≠ s.sites.candidate.first) :
    flowCheck s text owns rows = true ↔ rows.Perm (expectedFlow s text owns) := by
  have unique := List.nodup_iff_count_of_mem.mp (distinct_flow s text owns different)
  simp only [flowCheck, Bool.and_eq_true, List.all_eq_true, found_iff, Bool.false_eq_true,
    ↓reduceIte, Nat.add_zero]
  constructor
  · rintro ⟨allowed, each⟩
    apply List.perm_iff_count.mpr
    intro r
    by_cases hit : r ∈ expectedFlow s text owns
    · rw [each r hit, unique r hit]
    · have absent : r ∉ rows := fun h => hit (of_decide_eq_true (allowed r h))
      simp [List.count_eq_zero_of_not_mem hit, List.count_eq_zero_of_not_mem absent]
  · intro perm
    exact ⟨fun r h => decide_eq_true (perm.mem_iff.mp h),
      fun r h => (List.perm_iff_count.mp perm r).trans (unique r h)⟩

/-- Both original task declarations need independent ceiling and
nontermination records, even when the report orders them differently. -/
theorem task_iff (s : Source) (rows : List Row) :
    checks true [s.first, s.second] rows = true ↔
    (∀ r ∈ rows, Row.valid [s.first, s.second] r = true) ∧
    ∀ i : Fin 2, ∀ rule, (rows.filter (pair i.val rule)).length = 1 := by
  constructor
  · intro ok
    exact ⟨List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2,
      fun i rule => witnessed ok i rule⟩
  · exact fun h => complete h.1 h.2

end Silver.Packages.ProtectedObjects.ScalarWorkers.Report
