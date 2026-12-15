module

public import Silver.ScalarControlApplicationGuardFlow
public import Silver.ScalarControlApplicationBasicMasks

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages ApplicationPackages ApplicationPackageEffects
open ApplicationPackageBodies
open Ordinary (OriginalBody Scope)

/-- These are facts about the concrete reader parameters used throughout
this file. Inner lexical scopes extend only the scalar-name table. -/
structure Family {file} (p : OriginalBody file) (scope : Scope) : Prop where
  mainStates : scope.catalog.role = .main → ∀ state ∈ scope.catalog.library.states, state.name.first < file.first
  bounds : NonemptyStates scope.catalog
  flow : ∀ names, let c := {scope.ctx with scalarNames := names}; p.sources.model [] c = c.flow
  lengths : ∀ names, let c := {scope.ctx with scalarNames := names}
    (p.sources.lengths [] c).Valid c c.flow (p.sources.bodies scope.catalog)
  lengthSource : (scope.catalog.role = .packageRoutine ∨ scope.catalog.role = .protectedAction) → ∀ names, let c := {scope.ctx with scalarNames := names}
    LengthSources file.prefixBytes c (p.sources.lengths [] c)

def PriorStates (scope : Scope) (before : ApplicationScan) : Prop :=
  (scope.catalog.role = .packageRoutine ∨ scope.catalog.role = .protectedAction) → ∀ state ∈ scope.catalog.library.states, state.name.first < before.scan.position

theorem PriorStates.forward {scope before after} (prior : PriorStates scope before)
    (advanced : before.scan.position ≤ after.scan.position) : PriorStates scope after :=
  fun role state mem => Nat.lt_of_lt_of_le (prior role state mem) advanced

structure Success {file} (p : OriginalBody file) (scope : Scope) (before after : ApplicationScan) : Prop where
  trace : TracedReading p scope before.allowProcedureCalls before after
  entry : p.Entry scope after
  flag : after.allowProcedureCalls = before.allowProcedureCalls
  forward : before.scan.position ≤ after.scan.position

theorem Success.reading {file p scope before after} (value : Success (file := file) p scope before after) :
    p.Reading scope before.allowProcedureCalls before after := value.trace.reading

def TailSound {file} (p : OriginalBody file) (child : Tail) (scope : Scope) :=
  ∀ {before stop required}, p.Entry scope before → PriorStates scope before →
    (child scope before stop required).scan.position ≠ 0 →
    Success p scope before (child scope before stop required)

structure GuardFrames {file} (p : OriginalBody file) (scope : Scope) (state : Statement.Arms)
    (item : Statement.ReadArm) (guard : Control.Arm) : Prop where
  parsed : ((reachedSource file scope.ctx scope.catalog ⟨0, 0⟩ scope.ctx.flow (p.sources.bodies scope.catalog)
    (p.sources.lengths [] scope.ctx)).condition .allElements).At state.value.scan.facts state.value.scan.position guard.condition
  source : Control.Original file scope.ctx scope.catalog scope.ctx.flow (p.sources.bodies scope.catalog) state.value guard
  positive : guard.thenInput = positiveScan p scope state
  entered : p.Entry scope (positiveScan p scope state)
  negative : item.whenFalse = guard.condition.whenFalse
  otherwise : ∀ next : ApplicationScan, next.scan.facts = item.whenFalse →
    file.first ≤ next.scan.position → next.scan.position ≤ file.prefixBytes.length + 1 → p.Entry scope next

attribute [local irreducible] Control.effects ReadEffects.complete

/-- A successful condition and advancing THEN establish the child domain
before Application_Tail is invoked. On return, the saved false flow can be
restored at a bounded cursor independently of the child's result. -/
theorem guard_frames {file : OriginalFile} {p : OriginalBody file} {scope : Scope} {state : Statement.Arms}
    (family : Family p scope) (entry : p.Entry scope state.value)
    (condition : (tested p scope state).1.after ≠ 0)
    (advances : state.value.scan.position < (positiveScan p scope state).scan.position) :
    p.Entry scope (positiveScan p scope state) ∧
      ∃ guard, ∀ item : Statement.ReadArm, item.whenFalse = (tested p scope state).1.whenFalse →
        GuardFrames p scope state item guard := by
  let g := (reachedSource file scope.ctx scope.catalog ⟨0, 0⟩ scope.ctx.flow
    (p.sources.bodies scope.catalog) (p.sources.lengths [] scope.ctx)).condition .allElements
  have native : tested p scope state = Guard.projected scope.ctx scope.catalog g state.value := Guard.native_projection ..
  cases hit : g.read state.value.scan.facts state.value.scan.position with
  | none =>
    have missing : (tested p scope state).1.after = 0 := by rw [native, Guard.projected, hit]; rfl
    exact False.elim (condition missing)
  | some r =>
    have raw : tested p scope state = (r.result, Control.effects scope.ctx scope.catalog r) := by rw [native, Guard.projected, hit]
    have source := (g.recognizes entry.bounded).mp hit
    have typed := entry.readers.readers.condition .allElements entry.started entry.bounded entry.compatible entry.path source
    let arm : Control.Arm := ⟨r, positiveScan p scope state⟩
    have yes : (positiveScan p scope state).scan.facts = r.whenTrue := by rw [positiveScan, raw]; rfl
    have ranges (role : (scope.catalog.role = .packageRoutine ∨ scope.catalog.role = .protectedAction)) (truth : Bool) :
        Hidden file.prefixBytes scope.ctx p.layout (scope.ctx.flow (outcome r.result truth)) :=
      condition_hidden entry family.bounds role (family.lengthSource role scope.ctx.scalarNames) source typed truth
    have entered : p.Entry scope (positiveScan p scope state) := by
      apply entry_with_facts entry _ (Nat.le_trans entry.started (Nat.le_of_lt advances))
      · rw [positiveScan, entry.text]
        exact fixedAfter_result_bound _ _ "then" true (by decide)
      · rw [yes]
        exact ⟨typed.branches.compatible true, typed.branches.bounded true⟩
      · rw [yes]
        exact fun role => ranges role true
    refine ⟨entered, arm, ?_⟩
    intro item otherwise
    have no : item.whenFalse = r.whenFalse := otherwise.trans (congrArg (fun v : Guard.Result => v.1.whenFalse) raw)
    refine ⟨source, ⟨typed, ?_, advances⟩, rfl, entered, no, ?_⟩
    · simp only [arm, positiveScan, Guard.branch, raw, Control.thenInput, ConditionReading.result, entry.text]
    · intro next same first bounded
      apply entry_with_facts entry next first bounded
      · rw [same, no]
        exact ⟨typed.branches.compatible false, typed.branches.bounded false⟩
      · rw [same, no]
        exact fun role => ranges role false

/-- The physical call of Read_Condition_Into selects a unique original
condition reading and exactly its positive and negative reader domains. -/
theorem Visit.guard {file p child scope state item} (visit : Visit (file := file) p child scope state item)
    (family : Family p scope) (entry : p.Entry scope state.value) : ∃ guard, GuardFrames p scope state item guard := by
  obtain ⟨_, guard, frame⟩ := guard_frames family entry visit.condition visit.advances
  exact ⟨guard, frame item visit.otherwise⟩

/-- One visit retains the exact successful Application_Tail call on the
positive flow; the restored negative flow still carries that body's effects. -/
theorem Visit.positive_body {file p child scope state item} (visit : Visit (file := file) p child scope state item)
    (family : Family p scope) (entry : p.Entry scope state.value) (states : PriorStates scope state.value)
    (tails : TailSound p child scope) :
    ∃ guard, GuardFrames p scope state item guard ∧ Success p scope (positiveScan p scope state) item.branch := by
  obtain ⟨guard, checked⟩ := visit.guard family entry
  refine ⟨guard, checked, ?_⟩
  rw [visit.called]
  exact tails checked.entered (states.forward (Nat.le_of_lt visit.advances)) (visit.called ▸ visit.present)

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
