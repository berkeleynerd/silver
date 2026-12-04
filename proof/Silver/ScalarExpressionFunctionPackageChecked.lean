module

public import Silver.ScalarExpressionFunctionPackageEntry
public import Silver.ScalarExpressionFunctionPackageLocality
public import Silver.ScalarExpressionFunctionPackageSourceReaders

@[expose] public section

namespace Silver.ApplicationPackageRoutineSources
open Compose Compose.Expressions Predicate Packages ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageInitializers ApplicationPackageFrameLayout
open ScalarFunctions.ExpressionFunctions ScalarFunctions.Occurrence ApplicationPackageFormalStorage
open ApplicationPackageRoutineClosedFrames

theorem original_expression_local {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    {reader : BooleanElaboration.Native.Reader} {specText : Source} {specStart specEnd : SpecificationState}
    {specRows : List SpecificationItem}
    (specified : SpecificationInventories reader specText specStart specRows (.ready specEnd))
    (specValid : ValidText specText) (specFrame : ReaderFrame specText specStart.exports)
    (history : RoutineFrameFacts specText specEnd.exports.scalarNames file.prefixBytes globals info)
    (schemaValid : info.stateSchema.Valid) {prior : ScalarFunctions.ExpressionFunctions.Prefix}
    (safe : prior.Valid info.stateSchema) (count : prior.routines.length = info.completed) (stored : prior.StoredReads info)
    (started : file.first ≤ globals.position)
    {grammars : ParseContext → ScalarFunctions.Visibility.Catalog → ScalarFunctions.ExpressionFunctions.Readers file.prefixBytes}
    (grammatical : let h := packageHeader file.prefixBytes globals info
      (grammars h.context h.catalog).Original (callerAt h.context))
    (grammarShape : let h := packageHeader file.prefixBytes globals info
      ClosedFunctionContext h.context → PackageShape.ReadersShape (grammars h.context h.catalog))
    {body : CheckedBody} (read : readPackage file grammars globals info prior = some body) :
    let h := packageHeader file.prefixBytes globals info
    let function := h.function file prior body (routineInputs h.signature.info h.item)
      ((specificationSeeds specRows).map ConstantSeed.initializer)
    function.LocalOn info.stateSchema := by
  let h := packageHeader file.prefixBytes globals info
  obtain ⟨eligible, _, _, _, spelling, _, _, _⟩ := readPackage_source started grammatical read
  obtain ⟨_, _, _, states⟩ := packageHeader_source eligible
  have schema : h.signature.info.stateSchema = info.stateSchema := state_schema_equal states
  have tables : CompletedTables info h.signature.info := readSignature_tables file.prefixBytes globals info
  have modes : DeclaredFormalModes h.signature.info := readSignature_formal_modes file.prefixBytes globals info true history.declared
  have interfaces := history.interfaces.of_declarations tables.declared tables.routineDeclarations
  have within : info.completed < h.signature.info.routines.length := by rw [tables.lengths.2]; exact eligible.1
  have member : h.item ∈ h.signature.info.routines := by
    change h.signature.info.routineAt (info.completed + 1) ∈ h.signature.info.routines
    simp only [PackageBindings.Metadata.routineAt, Nat.add_one_sub_one, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem within, Option.getD_some]
    exact List.getElem_mem within
  have kind : h.item.kind = .function := eligible.2.2.2.2.1
  have domains : (routineInputs h.signature.info h.item).map InputBinding.domain = h.valueSignature.formals := by
    simpa only [PackageBindings.Routine.signature, kind, RoutineSignature.inputTypes,
      PackageHeader.valueSignature] using routineInputs_interface modes member
  have room : h.signature.info.states.length ≤ PackageBindings.maxStates := by
    rw [states]
    exact history.typed.2.2.2.2.1
  have shaped := PackageShape.result_shape (grammarShape (packageHeader_closed history.tables eligible)) spelling.operand
  rw [← schema]
  exact packageFunction_local (schema ▸ safe) room (stored.transfer count states tables) (schema ▸ schemaValid)
    (interfaces.routine_inputs modes member) domains (specified.seeds_valid specValid specFrame) shaped

/-- A successful original expression completion advances one physical routine
slot and preserves all invocation-domain, private-read and storage facts for
the next declaration. The last local and procedure slots keep their identities. -/
theorem expression_prefix_step {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    {reader : BooleanElaboration.Native.Reader} {specText : Source} {specStart specEnd : SpecificationState}
    {specRows : List SpecificationItem}
    (specified : SpecificationInventories reader specText specStart specRows (.ready specEnd))
    (specValid : ValidText specText) (specFrame : ReaderFrame specText specStart.exports)
    (specOrder : ApplicationPackageObjectRows.FrameOrder specStart.exports) (specEmpty : specStart.exports.scalarNames = [])
    (history : RoutineFrameFacts specText specEnd.exports.scalarNames file.prefixBytes globals info)
    (schemaValid : info.stateSchema.Valid) {prior : ScalarFunctions.ExpressionFunctions.Prefix}
    (safe : prior.Valid info.stateSchema) (count : prior.routines.length = info.completed) (stored : prior.StoredReads info)
    (started : file.first ≤ globals.position)
    {grammars : ParseContext → ScalarFunctions.Visibility.Catalog → ScalarFunctions.ExpressionFunctions.Readers file.prefixBytes}
    (grammatical : let h := packageHeader file.prefixBytes globals info
      (grammars h.context h.catalog).Original (callerAt h.context))
    (grammarShape : let h := packageHeader file.prefixBytes globals info
      ClosedFunctionContext h.context → PackageShape.ReadersShape (grammars h.context h.catalog))
    {out} (complete : readPackageCompletion file grammars globals info prior = some out) :
    let h := packageHeader file.prefixBytes globals info
    ∃ body, readPackage file grammars globals info prior = some body ∧
      let routine := h.function file prior body (routineInputs h.signature.info h.item)
        ((specificationSeeds specRows).map ConstantSeed.initializer)
      let next := prior.appendRoutine (some routine)
      routine.signature.Valid ∧ next.Valid out.info.stateSchema ∧ next.routines.length = out.info.completed ∧
      next.StoredReads out.info ∧ ∀ frame, next.bodies frame (.packageFunction out.info.completed) = some (routine.atFrame frame) := by
  let h := packageHeader file.prefixBytes globals info
  let inputs := routineInputs h.signature.info h.item
  let seeds := (specificationSeeds specRows).map ConstantSeed.initializer
  obtain ⟨body, parsed, length, table⟩ := readPackageCompletion_stored started grammatical count stored complete inputs seeds
  obtain ⟨sig, sound⟩ := original_expression_function specified specValid specFrame specOrder specEmpty
    history schemaValid safe started grammatical parsed
  have localReads := original_expression_local specified specValid specFrame history schemaValid safe count stored
    started grammatical grammarShape parsed
  have values := Option.map_eq_some_iff.mp complete
  obtain ⟨sameBody, accepted, result⟩ := values
  have equal := Option.some.inj (accepted.symm.trans parsed)
  subst sameBody
  have states : out.info.states = info.states := by
    rw [← result]
    exact readSignature_states file.prefixBytes globals info true
  have schema := state_schema_equal states
  refine ⟨body, parsed, sig, ?_, length, table, ?_⟩
  · rw [schema]
    apply Prefix.appendRoutine_valid safe
    · intro f selected
      cases selected
      exact sound
    · intro f selected
      cases selected
      exact localReads
  · intro frame
    let routine := h.function file prior body inputs seeds
    have completed : out.info.completed = prior.routines.length + 1 := by
      simpa only [Prefix.appendRoutine, List.length_append, List.length_singleton] using length.symm
    rw [completed]
    exact prior.appendRoutine_new (some routine) frame

end Silver.ApplicationPackageRoutineSources
