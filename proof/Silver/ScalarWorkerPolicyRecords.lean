module

public import Silver.ScalarWorkerPolicyChecks

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Report
open StaticTasks.Policy PackageBindings

/-- A flow warning after common status, rule and message decoding.
Formal diagnostics retain the input name from the declaration. -/
structure Advisory where
  owner : Owner
  body : Bool
  rule : String
  position : Nat
  unknown : Bool
  unsuppressed : Bool
  message : String

def Advisory.formal (r : Advisory) : Bool :=
  decide (r.rule = InputNotice.unused.rule ∨ r.rule = InputNotice.initial.rule)

def Advisory.valid (s : Source) (text : Text) (r : Advisory) : Bool :=
  r.unknown && r.unsuppressed && advisorySite s r.owner r.body r.formal r.position &&
    (if r.formal then
      let parameter := if r.owner = publisher then 2 else recipe.argument
      let name := spelling text (s.info.parameterAt parameter).specName
      !r.body && decide (
        (r.rule = InputNotice.unused.rule ∧ r.message = InputNotice.unused.message name) ∨
        (r.rule = InputNotice.initial.rule ∧ r.message = InputNotice.initial.message name))
    else true)

/-- Both rules compare their own exact message to the case-preserving
source slice at the corresponding input declaration. -/
theorem Advisory.formal_iff (s : Source) (text : Text) (r : Advisory) (formal : r.formal = true) :
    r.valid s text = true ↔
      r.unknown = true ∧ r.unsuppressed = true ∧ r.body = false ∧ r.position ≠ 0 ∧
      ((r.owner = publisher ∧ r.position = (s.info.parameterAt 2).specName.first) ∨
       (r.owner = helper ∧ r.position = (s.info.parameterAt 3).specName.first)) ∧
      (let name := spelling text (s.info.parameterAt (if r.owner = publisher then 2 else 3)).specName
       (r.rule = "UNUSED_VARIABLE" ∧ r.message = "unused variable \"" ++ name ++ "\"") ∨
       (r.rule = "UNUSED_INITIAL_VALUE" ∧ r.message = "unused initial value of \"" ++ name ++ "\"")) := by
  have unused (name : String) :
      InputNotice.unused.message name = "unused variable \"" ++ name ++ "\"" := by
    rw [InputNotice.message, show String.ofList InputNotice.unused.lead = "unused variable " by rfl]
    rfl
  have initial (name : String) :
      InputNotice.initial.message name = "unused initial value of \"" ++ name ++ "\"" := by
    rw [InputNotice.message, show String.ofList InputNotice.initial.lead = "unused initial value of " by rfl]
    rfl
  have ru : InputNotice.unused.rule = "UNUSED_VARIABLE" := rfl
  have ri : InputNotice.initial.rule = "UNUSED_INITIAL_VALUE" := rfl
  cases body : r.body <;> simp [Advisory.valid, formal, body, input_advisory, recipe, and_assoc, unused, initial, ru, ri]

structure Records where
  flow : List Success
  warnings : List Advisory
  tasks : List Row
  arithmetic : List Record
  assumptions : List Entry

def Records.diagnostics (r : Records) : List Diagnostic :=
  r.warnings.map fun warning => ⟨warning.owner⟩

def Records.read (s : Source) (text : Text) (owns : Bool) (r : Records) : Bool :=
  flowCheck s text owns r.flow &&
    (if owns then r.warnings.all (Advisory.valid s text) else r.warnings.isEmpty) &&
    checks owns [s.first,s.second] r.tasks &&
    (if owns then r.arithmetic.all (Record.passes s) else r.arithmetic.isEmpty) &&
    checkEntries owns s.workerFirst r.diagnostics r.assumptions

/-- The physical producer may reorder assumptions, premises and flow
successes. Every task row is required once for its own source site.
There is no arithmetic count guessed from the surface syntax. -/
structure Faithful (s : Source) (text : Text) (owns : Bool) (r : Records) : Prop where
  flow : r.flow.Perm (expectedFlow s text owns)
  warnings : if owns then ∀ row ∈ r.warnings, row.valid s text = true else r.warnings = []
  tasks : if owns then
    (∀ row ∈ r.tasks, row.valid [s.first,s.second] = true) ∧
      ∀ i : Fin 2, ∀ rule, (r.tasks.filter (pair i.val rule)).length = 1
    else r.tasks = []
  arithmetic : if owns then ∀ row ∈ r.arithmetic, row.passes s = true else r.arithmetic = []
  claims : (r.assumptions.map Entry.claim).Perm (requiredClaims owns s.workerFirst r.diagnostics)
  premises : ∀ e ∈ r.assumptions, e.premises.Perm (Report.premises owns s.workerFirst e.claim)

private theorem empty_iff (s : Source) (rows : List Row) :
    checks false [s.first,s.second] rows = true ↔ rows = [] := by
  constructor
  · intro h
    exact List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  · rintro rfl
    rfl

theorem Records.read_iff (s : Source) (text : Text) (owns : Bool) (r : Records)
    (different : s.sites.request.first ≠ s.sites.candidate.first) :
    r.read s text owns = true ↔ Faithful s text owns r := by
  simp only [Records.read, Bool.and_eq_true, flow_iff _ _ _ _ different, entries_iff]
  cases owns <;> simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_iff, List.all_eq_true,
    empty_iff, task_iff] <;> constructor
  all_goals
    first
    | rintro ⟨⟨⟨⟨flow, warnings⟩, tasks⟩, arithmetic⟩, claims, refs⟩
      exact ⟨flow, warnings, tasks, arithmetic, claims, refs⟩
    | intro h
      exact ⟨⟨⟨⟨h.flow, h.warnings⟩, h.tasks⟩, h.arithmetic⟩, h.claims, h.premises⟩

end Silver.Packages.ProtectedObjects.ScalarWorkers.Report
