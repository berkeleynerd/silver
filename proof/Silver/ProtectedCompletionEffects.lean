module

public import Silver.ProtectedCompletion
public import Silver.ProcedureEffectSummary

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Completion
open Compose Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

/-- The native procedure footer explicitly resets the runtime summary of an
action. No assumption about the incoming metadata or scan is needed. -/
theorem ending_procedure_effects {calls : Calls} {text globals h scanned result}
    (kind : h.item.kind = .procedure)
    (ending : checkedEnding calls text globals h scanned = some result) :
    result.value.runtimeEffects = some (if h.inAction then {} else scanned.completedEffects) := by
  obtain ⟨value, read, same⟩ := Option.map_eq_some_iff.mp ending
  cases same
  have effects := PackageNative.checkedEnding_procedure kind read
  simp only [kind, true_and, effects]
  cases h.inAction <;> rfl

/-- Functions keep the ordinary footer unchanged, including arbitrary input
metadata. The expression-function arm is unchanged separately. -/
theorem ending_function_effects {calls : Calls} {text globals h scanned result}
    (kind : h.item.kind = .function)
    (ending : checkedEnding calls text globals h scanned = some result) :
    result.value.runtimeEffects = none := by
  obtain ⟨value, read, same⟩ := Option.map_eq_some_iff.mp ending
  cases same
  obtain ⟨_, _, stored⟩ := PackageNative.checkedEnding_source read
  rw [stored]
  simp only [kind, reduceCtorEq, false_and, ↓reduceIte]

/-- Ordinary completions retain their full scan summary and every other
result field; their accepted and rejected domains are identical. -/
theorem ending_ordinary (calls : Calls) (text : Source) (globals : ParserState)
    (h : PackageHeader) (scanned : ApplicationScan) (outside : h.inAction = false) :
    checkedEnding calls text globals h scanned =
      (PackageNative.checkedEnding calls.ordinary text globals h scanned).map
        (fun value => ⟨value, scanned.acquiresProtected⟩) := by
  simp only [checkedEnding, outside, Bool.false_eq_true, and_false, ↓reduceIte]

theorem ending_rejected (calls : Calls) (text : Source) (globals : ParserState)
    (h : PackageHeader) (scanned : ApplicationScan) :
    checkedEnding calls text globals h scanned = none ↔
      PackageNative.checkedEnding calls.ordinary text globals h scanned = none := by
  simp only [checkedEnding, Option.map_eq_none_iff]

/-- Runtime-summary normalization does not alter the exact state masks,
assignment bit, direct callees or acquisition recorded by the body scan. -/
theorem ending_payload {calls : Calls} {text globals h scanned result}
    (ending : checkedEnding calls text globals h scanned = some result) :
    result.value.reads = scanned.reads ∧ result.value.writes = scanned.writes ∧
      result.value.assigned = scanned.scan.assigned ∧
      result.value.directCallees = scanned.directCallees ∧
      result.acquiresProtected = scanned.acquiresProtected := by
  obtain ⟨value, read, same⟩ := Option.map_eq_some_iff.mp ending
  cases same
  obtain ⟨_, _, stored⟩ := PackageNative.checkedEnding_source read
  rw [stored]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem installed_procedure_effects {calls : Calls} {text globals h scanned result}
    (kind : h.item.kind = .procedure)
    (ending : checkedEnding calls text globals h scanned = some result)
    (room : h.index - 1 < h.signature.info.routines.length) :
    let out := result.install h globals
    (out.info.routineAt out.info.completed).effectSummary =
      (if h.inAction then {} else scanned.completedEffects) := by
  dsimp only
  rw [result.installed_routine h globals room]
  change result.value.runtimeEffects.getD h.item.effectSummary = _
  rw [ending_procedure_effects kind ending]
  rfl

/-- A protected procedure contributes no runtime uses even when its incoming
metadata carries arbitrary effects. Its stored state effects remain separate. -/
theorem installed_action_effects {calls : Calls} {text globals h scanned result}
    (kind : h.item.kind = .procedure) (inside : h.inAction = true)
    (ending : checkedEnding calls text globals h scanned = some result)
    (room : h.index - 1 < h.signature.info.routines.length) :
    let out := result.install h globals
    (out.info.routineAt out.info.completed).effectSummary = {} ∧
      out.info.directUses = h.signature.info.directUses := by
  have effects : result.value.runtimeEffects = some {} := by
    simpa only [inside, ↓reduceIte] using ending_procedure_effects kind ending
  constructor
  · simpa only [inside, ↓reduceIte] using installed_procedure_effects kind ending room
  · change (match result.value.runtimeEffects with
      | none => h.signature.info.directUses
      | some effects => h.signature.info.directUses.union effects.directUses) = _
    rw [effects]
    simp only [Names.OperationSet.union, Names.OperationSet.ofFunction,
      Names.OperationSet.get, Bool.or_false]

/-- Silence satisfies the reset summary for every incoming validity flag;
invalid caller worlds are not excluded or rewritten. -/
theorem action_summary_describes (valid : Bool) :
    (ProcedureEffects.ofMetadata ({} : ProcedureBindings.EffectSummary)).Describes valid [] := by
  constructor
  · intro _ _ event member
    nomatch member
  · intro _ rejected
    contradiction

end Silver.Packages.ProtectedObjects.Completion
