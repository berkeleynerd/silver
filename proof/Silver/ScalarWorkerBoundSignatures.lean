module

public import Silver.ScalarWorkerPrefix
public import Silver.ScalarWorkerReaderBridge

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission

open Compose PackageBindings ApplicationUnits ApplicationPackageDeclarations ApplicationPackageBodies
open ScalarFunctions.Initializers.MainPhysical.Application ActionSource
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace SignatureFields

/-- Project away the body fields and Main. The original declaration table
is exactly the part used by all three slot checks and the result check. -/
def declared (info : Metadata) : Metadata :=
  {exports := info.exports, states := info.states, protectedStateCount := info.protectedStateCount,
    protectedRoutineCount := info.protectedRoutineCount, routines := info.routines.map routineDeclaration,
    parameters := info.parameters.map formalDeclaration}

theorem routine (info : Metadata) (id : Nat) (live : id - 1 < info.routines.length) :
    (declared info).routineAt id = routineDeclaration (info.routineAt id) := by
  simp only [Metadata.routineAt, declared, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem live, Option.map_some, Option.getD_some]

theorem formal (info : Metadata) (id : Nat) :
    (declared info).parameterAt id = formalDeclaration (info.parameterAt id) := by
  change (info.parameters.map formalDeclaration).getD (id - 1) (formalDeclaration {}) = _
  simp only [Metadata.parameterAt, List.getD_eq_getElem?_getD, List.getElem?_map, Option.getD_map]

theorem slot_eq (text : Source) (info : Metadata) (id : Nat) (live : id < info.routines.length) :
    slot text (declared info) id = slot text info id := by
  simp only [slot, routine info id (by omega), routine info (id+1) (by omega), formal,
    routineDeclaration, formalDeclaration]

theorem signatures_eq (text : Source) (info : Metadata) (count : info.routines.length = 4) :
    signatures text (declared info) = signatures text info := by
  apply Bool.eq_iff_iff.mpr
  simp only [signatures, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, slot_eq text info 1 (by omega), slot_eq text info 2 (by omega),
    slot_eq text info 3 (by omega), routine info 1 (by omega), routine info 4 (by omega),
    routineDeclaration]
  simp only [declared, List.length_map]

theorem completion {text frame info expression calls result}
    (accepted : Completion.run expression calls text frame info = result)
    (live : result.globals.position ≠ 0) :
    result.info.exports = info.exports ∧ result.info.protectedStateCount = info.protectedStateCount := by
  subst result
  refine ⟨?_, (Completion.accepted_scopes live).1⟩
  obtain ⟨_, _, _, _, result, _, installed⟩ := Completion.accepted_arm live
  rw [installed]
  have kept := congrArg Metadata.exports (readSignature_exec text frame info true).retains_fields
  exact kept

end SignatureFields

namespace Inventory

variable {ctx : CurrentTools.Context} {sources : Bundle} (a : Inventory ctx sources)

theorem declarations :
    SignatureFields.declared a.original.finalInfo =
      SignatureFields.declared a.original.toStart.signature.info := by
  have pre := a.prefix.declarationTables
  obtain ⟨states, tables⟩ := a.prefix.tables
  obtain ⟨exports, count⟩ := SignatureFields.completion a.original.ordinary a.original.done
  have empty := exports.trans pre.exports
  have stateTable := states.trans (a.prefix.states.trans a.prefix.retained.1.symm)
  have protectedCount := (roles a).2.protectedCount.trans a.prefix.retained.2.2.symm
  have before : a.original.toStart.signature.info.states.length =
      a.original.toStart.signature.info.protectedStateCount := by
    have checked := a.original.roles
    simp only [Admission.signatures, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at checked
    exact checked.2.1
  have number := count.trans (a.prefix.body.prefix_shape.1.trans
    ((congrArg List.length (a.prefix.states.trans a.prefix.retained.1.symm)).trans before))
  have routines := tables.routineDeclarations.trans pre.routines
  have formals := tables.declared.trans pre.parameters
  change SignatureFields.declared a.prefix.completed.info =
    SignatureFields.declared a.prefix.signature.info
  unfold SignatureFields.declared
  change a.prefix.completed.info.exports = a.prefix.signature.info.exports at empty
  change a.prefix.completed.info.protectedStateCount = a.prefix.signature.info.protectedStateCount at number
  change a.prefix.completed.info.protectedRoutineCount = a.prefix.signature.info.protectedRoutineCount at protectedCount
  rw [empty, stateTable, number, protectedCount, routines, formals]

theorem routine_declaration (i : Nat) :
    routineDeclaration (a.original.finalInfo.routineAt i) =
    routineDeclaration (a.original.toStart.signature.info.routineAt i) := by
  have table := congrArg Metadata.routines a.declarations
  change a.original.finalInfo.routines.map routineDeclaration =
      a.original.toStart.signature.info.routines.map routineDeclaration at table
  have eq := congrArg (fun rs => rs.getD (i - 1) (routineDeclaration {})) table
  simpa only [Metadata.routineAt, List.getD_eq_getElem?_getD, List.getElem?_map, Option.getD_map] using eq

theorem parameter_declaration (i : Nat) :
    formalDeclaration (a.original.finalInfo.parameterAt i) =
    formalDeclaration (a.original.toStart.signature.info.parameterAt i) := by
  rw [← SignatureFields.formal, ← SignatureFields.formal, a.declarations]

theorem signatures :
    Admission.signatures (sources.prefix .packageSpecification) a.original.finalInfo = true := by
  have finalCount : a.original.finalInfo.routines.length = 4 := (roles a).2.routineCount
  rw [← SignatureFields.signatures_eq _ _ finalCount, a.declarations,
    SignatureFields.signatures_eq _ _ (roles a).1.routineCount]
  exact a.original.roles

end Inventory
end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission
