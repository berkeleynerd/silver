module

public import Silver.ScalarWorkerPolicyTable
public import Silver.ScalarWorkerPolicyWitness

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Report
open StaticTasks.Policy PackageBindings

inductive Arithmetic | range | overflow | division
  deriving DecidableEq

/-- The common key is the original identity, physical file, source
offset and check kind after each report's entity and location decoder. -/
structure Check where
  owner : Owner
  body : Bool
  position : Nat
  rule : Arithmetic
  deriving DecidableEq

structure Record where
  key : Check
  checkBody : Bool
  checkPosition : Nat
  proved : Bool
  unsuppressed : Bool
  originalStatus : Bool

def withinRoutine (s : Source) (i position : Nat) : Bool :=
  let routine := s.info.routineAt i
  decide (routine.bodyFirst ≤ position ∧ position < routine.bodyAfter)

def initializer (s : Source) (position : Nat) : Bool :=
  (s.info.states.take s.info.protectedStateCount).any fun state =>
    decide (state.kind = .integer ∧ state.initializerFirst ≤ position ∧ position < state.initializerAfter)

def Check.located (s : Source) (c : Check) : Bool :=
  decide (c.position ≠ 0) &&
    match c.owner with
    | .singleton => !c.body && decide (c.rule ≠ .division) && initializer s c.position
    | .action i => c.body &&
        decide (1 ≤ i ∧ (i ≤ recipe.actions ∨ i = recipe.helper)) && withinRoutine s i c.position
    | _ => false

def Record.passes (s : Source) (row : Record) : Bool :=
  row.proved && row.unsuppressed && row.originalStatus &&
  decide (row.checkBody = row.key.body ∧ row.checkPosition = row.key.position) && row.key.located s

/-- The two declaration diagnostics use different producer rules and
different messages. These are also the operands of the native rendering.
The common JSON decoder removes the escapes around the original name. -/
inductive InputNotice | unused | initial

def InputNotice.atom : InputNotice → List Char
  | .unused => driver_chars% "UNUSED_VARIABLE"
  | .initial => driver_chars% "UNUSED_INITIAL_VALUE"

def InputNotice.lead : InputNotice → List Char
  | .unused => driver_chars% "unused variable "
  | .initial => driver_chars% "unused initial value of "

def InputNotice.rule (n : InputNotice) := String.ofList n.atom

def InputNotice.message (n : InputNotice) (name : String) :=
  String.ofList n.lead ++ "\"" ++ name ++ "\""

def advisorySite (s : Source) (owner : Owner) (body formal : Bool) (p : Nat) : Bool :=
  match owner with
  | .action i =>
    decide (1 ≤ i ∧ i ≤ recipe.routines ∧ p ≠ 0) &&
      (if body then withinRoutine s i p
       else if formal then
         if i = recipe.publish then decide (p = (s.info.parameterAt 2).specName.first)
         else decide (i = recipe.helper ∧ p = (s.info.parameterAt recipe.argument).specName.first)
       else decide (p = (s.info.routineAt i).specName.first))
  | _ => false

theorem input_advisory (s : Source) (owner : Owner) (p : Nat) :
    advisorySite s owner false true p = true ↔ p ≠ 0 ∧
      ((owner = publisher ∧ p = (s.info.parameterAt 2).specName.first) ∨
       (owner = helper ∧ p = (s.info.parameterAt 3).specName.first)) := by
  cases owner <;> simp [advisorySite, publisher, helper, recipe] <;> grind

/-- Native SPARK acceptance checks every supplied arithmetic record.
Only the four structural flow duties and the two checks per task have
fixed multiplicities. Arithmetic generation and valid elimination belong
to the pinned producer. The separate Why and SARIF comparisons preserve
each occurrence, including repeated occurrences at one coordinate. -/
structure Audited (s : Source) (spark : List Record) (why sarif : List Check) : Prop where
  native : spark.all (Record.passes s) = true
  generated : (spark.map Record.key).Perm why
  diagnostic : (spark.map Record.key).Perm sarif

theorem arithmetic_coverage {s spark why sarif} (h : Audited s spark why sarif)
    (c : Check) :
    (spark.map Record.key).count c = why.count c ∧ why.count c = sarif.count c ∧
    (c ∈ why → c.located s = true ∧ ∃ row ∈ spark, row.key = c ∧
      row.proved = true ∧ row.unsuppressed = true ∧ row.originalStatus = true ∧
      row.checkBody = c.body ∧ row.checkPosition = c.position) := by
  refine ⟨h.generated.count_eq _, (h.generated.symm.trans h.diagnostic).count_eq _, ?_⟩
  intro member
  obtain ⟨r, hit, rfl⟩ := List.mem_map.mp (h.generated.mem_iff.mpr member)
  have valid := List.all_eq_true.mp h.native r hit
  simp only [Record.passes, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨ok, clean⟩, status⟩, pos⟩, located⟩ := valid
  exact ⟨located, r, hit, rfl, ok, clean, status, pos⟩

theorem helper_site {s spark why sarif} (h : Audited s spark why sarif)
    (c : Check) (owner : c.owner = helper) (generated : c ∈ why) :
    c.body = true ∧ (s.info.routineAt 4).bodyFirst ≤ c.position ∧
      c.position < (s.info.routineAt 4).bodyAfter := by
  have present := ((arithmetic_coverage h c).2.2 generated).1
  simp [Check.located, owner, helper, recipe, withinRoutine] at present
  exact present.2

end Silver.Packages.ProtectedObjects.ScalarWorkers.Report
