module

public import Silver.ScalarWorkerPolicyBound
public import Silver.StaticTaskBoundMetadata

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission
open Compose PackageBindings ApplicationUnits ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageNames ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open MainPhysical.Application StaticTasks

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Prefix

variable {ctx : CurrentTools.Context} {sources : Bundle} (r : Prefix ctx sources)

private theorem before_function :
    BoundMetadata.Kept r.outer.info r.protectedBody.info ∧ r.outer.info.completed = 0 := by
  obtain ⟨saved, inner, rows, ended, entry, trace, live, _, _, _, footer, _⟩ := r.body.source
  have preserved := BoundMetadata.kept trace live
  rw [entry.name] at preserved
  rw [footer]
  exact ⟨⟨preserved.closing, preserved.loaded, preserved.uses, preserved.rows⟩, entry.empty⟩

private theorem initial {calls : UnitCalls} {text frame info outer}
    (read : startUnit calls text frame info = .continued outer) :
    outer.info.directUses = info.directUses := by
  dsimp only [startUnit] at read
  split at read
  · contradiction
  · split at read
    · contradiction
    · cases read
      rfl

private theorem no_effects {text globals} {h : PackageHeader} {expression calls result}
    (fn : h.item.kind = .function)
    (parsed : Completion.arm expression calls text globals h = some result) :
    result.value.runtimeEffects = none := by
  unfold Completion.arm at parsed
  split at parsed
  · unfold Completion.expression at parsed
    split at parsed
    · contradiction
    · obtain ⟨value, accepted, same⟩ := Option.map_eq_some_iff.mp parsed
      cases same
      unfold expressionResult at accepted
      split at accepted
      · contradiction
      · cases accepted
        rfl
  · obtain ⟨_, _, _, _, _, _, _, ending⟩ := Completion.ordinary_source parsed
    exact Completion.ending_function_effects fn ending

private theorem installed {text frame info expression calls result}
    (accepted : Completion.run expression calls text frame info = result)
    (live : result.globals.position ≠ 0)
    (kind : (result.info.routineAt result.info.completed).kind = .function) :
    result.info.directUses = info.directUses ∧ result.info.ioLoaded = info.ioLoaded ∧
    result.info.protectedObject = info.protectedObject := by
  subst result
  obtain ⟨room, _, _, _, result, parsed, stored⟩ := Completion.accepted_arm live
  obtain ⟨_, _, _, row⟩ := result.stored (text := text) (globals := frame) room
  rw [stored, row] at kind
  have effects := no_effects (h := packageHeader text frame info) kind parsed
  have same := (readSignature_exec text frame info true).retains_fields
  have uses := congrArg Metadata.directUses same
  have loaded := congrArg Metadata.ioLoaded same
  have owner := congrArg Metadata.protectedObject same
  rw [stored]
  refine ⟨?_, loaded, owner⟩
  let h := packageHeader text frame info
  change (match result.value.runtimeEffects with
    | none => h.signature.info.directUses
    | some effects => h.signature.info.directUses.union effects.directUses) = _
  rw [effects]
  exact uses

theorem context (fn : (r.completed.info.routineAt r.completed.info.completed).kind = .function) :
    r.completed.info.directUses = {} ∧ r.completed.info.ioLoaded = false ∧
    r.completed.info.protectedObject ≠ {} ∧ 0 < r.completed.info.states.length := by
  obtain ⟨uses, loaded, kept⟩ := installed r.ordinary r.done fn
  obtain ⟨history⟩ := r.declaration
  have empty := (BoundMetadata.declaration_fields r.entered history r.present).1
  have same := (readSignature_exec (sources.prefix .packageSpecification)
    r.spec.exports r.spec.info false).retains_fields
  have read := Specification.read_post ctx.booleans.condition
    (sources.prefix .packageSpecification) r.first.exports r.first.info
  rw [r.declared] at read
  obtain ⟨_, _, _, owner, nonempty, _⟩ := read.2.2 r.present
  have retained := congrArg Metadata.protectedObject same
  have header : r.signature.info.protectedObject = r.spec.info.protectedObject := retained
  rw [uses, loaded, kept, r.before_function.1.uses, r.before_function.1.loaded,
    initial r.started, r.body.owner, (header_fields r.started).2.1, header, r.tables.1, r.states]
  exact ⟨(congrArg Metadata.directUses same).trans empty, (startUnit_context r.started).2,
    owner, nonempty⟩

theorem action_summary (id : Nat) (pos : 0 < id) (within : id ≤ 3) :
    (r.completed.info.routineAt id).effectSummary = {} := by
  have retained := r.tables.2.otherRoutines (id - 1) (by rw [r.completed_three]; omega)
  have row : r.completed.info.routineAt id = r.protectedBody.info.routineAt id := by
    simp only [Metadata.routineAt, List.getD_eq_getElem?_getD, retained]
  rw [row]
  exact r.before_function.1.rows id (by rw [r.before_function.2]; exact pos)
    (by rw [r.completed_three]; exact within) (r.interfaces.procedures id pos within)

end Prefix
end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission
