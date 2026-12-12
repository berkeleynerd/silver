module

public import Silver.ProtectedOrdinaryBlockSource
public import Silver.ProtectedActionReturnSource

@[expose] public section

namespace Silver.Packages.ProtectedObjects.OrdinarySource
open Compose Predicate Packages PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageFrameLayout ApplicationPackageRoutineResults ApplicationPackageSourceEffects
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Occurrence.Mixed.ControlBlocks ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Initializers

structure FullResultAt (file : OriginalFile) (h : PackageHeader) (state : InitializationFrame) (static : Bodies)
    (env : Statements.Environment) (scan : ApplicationScan) (arm : ArmResult) (value : ParsedInput ReadExpression) : Prop where
  source : RoutineReturn.read file (bodyContext h state) h.catalog scan.scan static
    (initializerLengths file.prefixBytes (bodyContext h state)) (mark h) = some value
  reads : ∀ cell ∈ resultCells file h state env.functions value, cell ∈ h.signature.info.effectCells arm.reads
  readOnly : arm.writes = emptyStateSet

inductive FullTerminalAt (file : OriginalFile) (h : PackageHeader) (state : InitializationFrame) (static : Bodies)
    (env : Statements.Environment) (scan : ApplicationScan) (arm : ArmResult) : Option (ParsedInput ReadExpression) → Prop
  | function {v} (kind : h.item.kind = .function) (returned : FullResultAt file h state static env scan arm v) :
      FullTerminalAt file h state static env scan arm (some v)
  | procedure (kind : h.item.kind = .procedure) {actuals}
      (rows : ProcedureResultsAt (context state) (h.item.formals h.signature.info) actuals)
      (locals : ∀ formal ∈ h.item.formals h.signature.info,
        ApplicationPackageNames.outerDeclaration h.signature.info formal.bodyName = false) :
      FullTerminalAt file h state static env scan arm none

theorem FullTerminalAt.executed {w file h s env scan code arm value} {reference : ScalarFunctions.Frame} {schema : StateSchema}
    (source : FullTerminalAt file h s (env.functions.bodies reference) env scan arm value)
    (block : FullBlockAt w file h s (env.functions.bodies reference) env scan code)
    (prefixValid : env.functions.Valid schema) (empty : s.frame.arrayNames.names = []) {state : Statements.Runtime}
    (fit : state.Fits (bodyContext h s) (layout file.prefixBytes.length h.signature.info (bodyContext h s))
      schema ((bodyContext h s).flow scan.scan.facts)) :
    ∃ values, resultValues file h s env.functions state value = some values ∧
      ArgumentsFit (h.item.signature h.signature.info).outputTypes values := by
  cases source with
  | procedure kind rows locals =>
    refine ⟨_, rfl, ?_⟩
    simp only [Routine.signature, kind, RoutineSignature.outputTypes]
    exact procedure_outputs_fit rows locals empty state.world state.shared fit.declared
  | @function v kind returned =>
    obtain ⟨_, _, original, checked, _⟩ := RoutineReturn.source_checks (input := v) (resultType := mark h)
      block.readers.readers block.started block.bounded block.compatible block.path block.arrays block.readers.body returned.source
    have allowed : (callerAt (bodyContext h s)).Allows ((bodyContext h s).flow scan.scan.facts)
        (state.state (layout file.prefixBytes.length h.signature.info (bodyContext h s))) :=
      ⟨trivial, fit.strings, state.effects.contains .reject, fit.allowed⟩
    obtain ⟨v, ran, fits⟩ := NativeInput.checked_execution original checked
      (env.functions.bodies_declarations reference state.shared.globals)
      (fun _ _ found _ => (Prefix.ready prefixValid).sound fit.globals found _) allowed
    refine ⟨[v], ?_, ?_⟩
    · simp only [resultValues, ran]
      rfl
    · simp only [Routine.signature, kind, RoutineSignature.outputTypes, ArgumentsFit]
      exact ⟨fits, trivial⟩

/-- Body and return checks use the same full source-selected block and its
actual exit frame, even if that routine is never called. -/
theorem FullTerminalAt.checked {w file h s static env scan code arm value}
    (source : FullTerminalAt file h s static env scan arm value)
    (block : FullBlockAt w file h s static env scan code) :
    match value with
    | none => ∃ checks, code.check (bodyContext h s) (layout file.prefixBytes.length h.signature.info (bodyContext h s)) static
        ((bodyContext h s).flow (input h s).scan.facts) = some ⟨(bodyContext h s).flow scan.scan.facts, checks⟩ ∧ discharged checks = true
    | some v => ∃ checks, (Mixed.Ordinary.Tail.mk code v).check (bodyContext h s)
        (layout file.prefixBytes.length h.signature.info (bodyContext h s)) static ((bodyContext h s).flow (input h s).scan.facts)
        (RoutineReturn.domain (mark h)) = some checks ∧ discharged checks = true := by
  cases source with
  | procedure => exact block.source.checked block.readers
  | @function v _ returned =>
    obtain ⟨bodyChecks, bodyChecked, bodyDischarged⟩ := block.source.checked block.readers
    obtain ⟨_, _, _, returnedChecked, returnedDischarged⟩ := RoutineReturn.source_checks
      block.readers.readers block.started block.bounded block.compatible block.path block.arrays block.readers.body returned.source
    refine ⟨bodyChecks ++ NativeInput.obligations v (callerAt (bodyContext h s)) static
      ((bodyContext h s).flow scan.scan.facts) (RoutineReturn.domain (mark h)), ?_, ?_⟩
    · rw [Mixed.Ordinary.Tail.check, bodyChecked]
      change (if v.value.term.check (callerAt (bodyContext h s))
        (checkAt (expressionActualOps (callerAt (bodyContext h s))) v.value.nested static)
        ((bodyContext h s).flow scan.scan.facts) (RoutineReturn.domain (mark h)) then some _ else none) = _
      rw [returnedChecked]
      rfl
    · rw [discharged_append, bodyDischarged, returnedDischarged]
      rfl

theorem FullTerminalAt.agrees {file h s static env scan arm value} {schema : StateSchema} {cells : List Cell}
    (source : FullTerminalAt file h s static env scan arm value)
    (prefixValid : env.functions.Valid schema) (empty : (bodyContext h s).arrayNames = [])
    (covered : ∀ v, value = some v → ∀ cell ∈ resultCells file h s env.functions v, cell ∈ cells)
    {left right : Statements.Runtime} (first : schema.Fits left.shared.globals) (second : schema.Fits right.shared.globals)
    (same : left.Agrees cells right) :
    resultValues file h s env.functions right value = resultValues file h s env.functions left value := by
  cases source with
  | procedure => simp only [resultValues, same.shared.locals]
  | @function v _ returned =>
    let ctx := bodyContext h s
    let frame := layout file.prefixBytes.length h.signature.info ctx
    have raw := returned.source
    dsimp only [RoutineReturn.read] at raw
    split at raw
    · contradiction
    have shape := Application.package_input_shape (file := file) (ctx := ctx) empty
      (PackageReaderShapes.lengths file.prefixBytes ctx)
      (fixedAfter_result_bound file.prefixBytes scan.scan.position "return" true (by decide)) raw
    have observed := ReadEffects.Locality.complete_agrees (left.state frame) frame (callerAt ctx) v.value.nested v.value.term
      prefixValid first second shape.1 shape.2 (same.shared.mono (covered v rfl))
    have rightView : ReadEffects.Locality.state (left.state frame) frame right.shared = right.state frame := by
      simp only [ReadEffects.Locality.state, Statements.Runtime.state, same.values, same.input, same.inputValid]
    rw [rightView] at observed
    change v.value.term.evaluate _ (right.state frame) = v.value.term.evaluate _ (left.state frame) at observed
    unfold resultValues
    exact congrArg (fun a => a.bind (fun x => some [x])) observed

attribute [local irreducible] stateUnion Metadata.effectCells ReadEffects.complete

/-- The actual Current return reader supplies its scalar operand and the
footer's complete read/write masks after a full ordinary body. -/
theorem function_result {file : OriginalFile} {length reader cells base state static scan returned result globals}
    {h : PackageHeader} {env : Statements.Environment}
    (outside : h.inAction = false) (kind : h.item.kind = .function)
    (same : SameDeclarations (CatalogDeclarations.lookup h.catalog (bodyContext h state).arrayTypes) static)
    (stored : env.functions.StoredReads h.signature.info)
    (capacity : h.signature.info.states.length ≤ maxStates)
    (parsed : let calls := PackageReaders.completionCalls file length reader cells base
      Completion.checkedReturn calls file.prefixBytes h (Completion.context calls h state) scan = some returned)
    (ending : Completion.checkedEnding (PackageReaders.completionCalls file length reader cells base)
      file.prefixBytes globals h returned = some result) :
    ∃ value, FullResultAt file h state static env scan result.value value := by
  let calls := PackageReaders.completionCalls file length reader cells base
  have ctx := current_context (length := length) (reader := reader) (cells := cells) (base := base) (state := state) outside
  change Completion.checkedReturn calls file.prefixBytes h (Completion.context calls h state) scan = some returned at parsed
  rw [ctx] at parsed
  have readOnly := Completion.function_read_only kind parsed
  have positive : (calls.ordinary.returned file.prefixBytes (bodyContext h state) scan.scan (mark h) h.catalog).after ≠ 0 := by
    unfold Completion.checkedReturn at parsed
    split at parsed
    · contradiction
    · dsimp only at parsed
      split at parsed
      · contradiction
      · rename_i allowed
        have semicolon : calls.ordinary.primitives.takeToken file.prefixBytes
            (calls.ordinary.returned file.prefixBytes (bodyContext h state) scan.scan (mark h) h.catalog).after
              (.symbol ";") ≠ 0 := fun absent => allowed (.inl absent)
        exact Expressions.model_fixed_input_nonzero _ _ ";" false semicolon
  change (ClosedPhysical.returned file file.prefixBytes (bodyContext h state) scan.scan (mark h) h.catalog).after ≠ 0 at positive
  obtain ⟨value, source, projected⟩ := ClosedPhysical.returned_original same scan.scan (mark h) positive
  have masks := Completion.checkedEnding_masks ending
  have reads := Completion.checkedReturn_function_reads kind parsed
  refine ⟨value, source, ?_, masks.2.trans readOnly⟩
  have role : h.catalog.role = .packageRoutine ∨ h.catalog.role = .protectedAction := by
    cases held : h.inAction <;> simp [PackageHeader.catalog, held]
  have cover := ReadEffects.complete_covered (⟨bodyContext h state, h.catalog, none⟩ : ReadEffects.Context)
    (Or.inr role) capacity file.prefixBytes.length env.functions.reads
    (stored.covered (ctx := ⟨bodyContext h state, h.catalog, none⟩)) value.value.term value.value.nested
  intro cell member
  rw [masks.1, reads]
  change cell ∈ h.signature.info.effectCells (stateUnion scan.reads
    (ClosedPhysical.returned file file.prefixBytes (bodyContext h state) scan.scan (mark h) h.catalog).reads.stateReads)
  rw [projected]
  exact union_right (info := h.signature.info) capacity scan.reads _ cell (cover cell member)

end Silver.Packages.ProtectedObjects.OrdinarySource
