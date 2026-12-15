module

public import Silver.ProtectedGetterSelection
public import Silver.ScalarCallWrittenInputChecks

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Getter
open Compose PackageBindings ScalarFunctions ScalarFunctions.Occurrence

/-- The source-checked environment may close over any fitting private store.
Only its native declarations are needed to check this getter occurrence. -/
theorem At.check_bodies {file ctx catalog g position kind call bodies}
    (source : At file ctx catalog g position kind call)
    (started : file.first ≤ position) (bounded : position ≤ file.prefixBytes.length + 1)
    (valid : file.Valid) (completed : catalog.library.completed ≤ catalog.library.routines.length)
    (declarations : SameDeclarations (CatalogDeclarations.lookup catalog ctx.arrayTypes) bodies)
    (flow : Predicate.Flow)
    (inputs : ∀ formal p value, position < p → p ≤ file.prefixBytes.length + 1 → g.At formal p value →
      PayloadFacts file (callerAt ctx) p value ∧ value.value.term.check (callerAt ctx)
        (checkAt (expressionActualOps (callerAt ctx)) value.value.nested bodies)
        flow (Predicate.formalType formal ctx.arrayTypes) = true) :
    let root := call.entry file position kind ReadExpression.term
    checkAt (expressionActualOps (callerAt ctx)) (call.materialize file position kind).nested bodies flow root.key =
      some (Predicate.resultType (sourceSignature catalog call.header.callee)) := by
  let domain := fun slot => Predicate.formalType (sourceFormal catalog call.header.callee slot) ctx.arrayTypes
  obtain ⟨resolved, found, signature, permutation, slots⟩ := source.resolve_bodies started bounded valid
    (fun f p v later last parsed => (inputs f p v later last parsed).1) bodies
    (source.header.declared_body ctx.arrayTypes completed declarations)
  have aligned : resolved.body.signature.formals = resolved.arguments.map (fun a => domain a.1) := by
    rw [signature]
    change (List.range' _ _).map domain = _
    rw [← slots, List.map_map]
    rfl
  have checked (arg : WrittenInput ReadExpression) (member : arg ∈ call.args.written) := by
    have all := source.associations bounded
    have limits := all.2.2.2 arg member
    exact inputs _ _ _ limits.1 (by omega) (source.payloads arg member)
  have result := call.check_resolved bodies flow domain resolved found aligned permutation
    (source.entry_bounds started bounded valid ReadExpression.term).2.2.2.2
    (source.actuals.separated source.header.opening (source.header.bounds bounded).2) checked
  rw [signature] at result
  exact result

/-- The same checked occurrence executes in the reached environment, keeping
its original source table and the caller's current scalar/process state. -/
theorem At.execute_bodies {file ctx catalog g position kind call static reached flow}
    (source : At file ctx catalog g position kind call)
    (started : file.first ≤ position) (bounded : position ≤ file.prefixBytes.length + 1)
    (valid : file.Valid) (completed : catalog.library.completed ≤ catalog.library.routines.length)
    (declarations : SameDeclarations (CatalogDeclarations.lookup catalog ctx.arrayTypes) static)
    (inputs : ∀ formal p value, position < p → p ≤ file.prefixBytes.length + 1 → g.At formal p value →
      PayloadFacts file (callerAt ctx) p value ∧ value.value.term.check (callerAt ctx)
        (checkAt (expressionActualOps (callerAt ctx)) value.value.nested static)
        flow (Predicate.formalType formal ctx.arrayTypes) = true)
    (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ incoming, body.Sound ((callerAt ctx).Allows incoming))
    (state : State) (allowed : (callerAt ctx).Allows flow state) :
    ∃ value, evaluateAt (expressionActualOps (callerAt ctx)) (call.materialize file position kind).nested
      reached state (call.entry file position kind ReadExpression.term).key = some value ∧
        (Predicate.resultType (sourceSignature catalog call.header.callee)).Contains value := by
  have table := source.materialize_in_unit started bounded valid
    (fun f p v later last parsed => (inputs f p v later last parsed).1)
  have checked := source.check_bodies started bounded valid completed declarations flow inputs
  rw [checkAt_declarations _ _ same] at checked
  exact checked_execution (expressionActualOps_sound (callerAt ctx)) table.readable safe _ _ _ checked state allowed

/-- The original protected head and every actual's own successful check
establish the complete getter call, including nested calls and associations. -/
theorem At.check_selected_body {file ctx catalog g position kind call}
    (source : At file ctx catalog g position kind call)
    (started : file.first ≤ position) (bounded : position ≤ file.prefixBytes.length + 1)
    (valid : file.Valid) {defs packages}
    (summaries : packages.map SummaryRoutineEntry.summary = ApplicationPackageCalls.completedEnvironment catalog.library)
    (completed : catalog.library.completed ≤ catalog.library.routines.length)
    (frame : Frame) (flow : Predicate.Flow)
    (inputs : ∀ formal p value, position < p → p ≤ file.prefixBytes.length + 1 → g.At formal p value →
      PayloadFacts file (callerAt ctx) p value ∧ value.value.term.check (callerAt ctx)
        (checkAt (expressionActualOps (callerAt ctx)) value.value.nested (selectedBodies catalog defs packages frame))
        flow (Predicate.formalType formal ctx.arrayTypes) = true) :
    let root := call.entry file position kind ReadExpression.term
    checkAt (expressionActualOps (callerAt ctx)) (call.materialize file position kind).nested
      (selectedBodies catalog defs packages frame) flow root.key =
        some (Predicate.resultType (sourceSignature catalog call.header.callee)) := by
  let bodies := selectedBodies catalog defs packages frame
  let domain := fun slot => Predicate.formalType (sourceFormal catalog call.header.callee slot) ctx.arrayTypes
  obtain ⟨resolved, found, signature, permutation, slots⟩ := source.resolve_body started bounded valid
    (fun f p v later last parsed => (inputs f p v later last parsed).1) summaries completed frame
  have aligned : resolved.body.signature.formals = resolved.arguments.map (fun a => domain a.1) := by
    rw [signature]
    change (List.range' _ _).map domain = _
    rw [← slots, List.map_map]
    rfl
  have checked (arg : WrittenInput ReadExpression) (member : arg ∈ call.args.written) := by
    have all := source.associations bounded
    have limits := all.2.2.2 arg member
    exact inputs _ _ _ limits.1 (by omega) (source.payloads arg member)
  have result := call.check_resolved bodies flow domain resolved found aligned permutation
    (source.entry_bounds started bounded valid ReadExpression.term).2.2.2.2
    (source.actuals.separated source.header.opening (source.header.bounds bounded).2) checked
  rw [signature] at result
  exact result

/-- A protected getter executes from the store at this invocation. Static
checking uses only declarations; the body closes over the arbitrary fitting
current store, so preceding protected writes are observed. -/
theorem At.execute_selected {file ctx catalog g position kind call defs packages schema flow}
    (source : At file ctx catalog g position kind call)
    (started : file.first ≤ position) (bounded : position ≤ file.prefixBytes.length + 1)
    (valid : file.Valid)
    (summaries : packages.map SummaryRoutineEntry.summary = ApplicationPackageCalls.completedEnvironment catalog.library)
    (completed : catalog.library.completed ≤ catalog.library.routines.length)
    (locals : DefinitionsChecked [] defs) (safe : SummaryRoutinesSafeFrom schema .empty packages)
    (inputs : ∀ formal p value, position < p → p ≤ file.prefixBytes.length + 1 → g.At formal p value →
      PayloadFacts file (callerAt ctx) p value ∧ value.value.term.check (callerAt ctx)
        (checkAt (expressionActualOps (callerAt ctx)) value.value.nested
          (selectedBodies catalog defs packages (initialState schema)))
        flow (Predicate.formalType formal ctx.arrayTypes) = true)
    (store : Frame) (fits : schema.Fits store) (state : State) (allowed : (callerAt ctx).Allows flow state) :
    ∃ value, evaluateAt (expressionActualOps (callerAt ctx)) (call.materialize file position kind).nested
      (selectedBodies catalog defs packages store) state (call.entry file position kind ReadExpression.term).key = some value ∧
        (Predicate.resultType (sourceSignature catalog call.header.callee)).Contains value := by
  have table := source.materialize_in_unit started bounded valid
    (fun f p v later last parsed => (inputs f p v later last parsed).1)
  have checked := source.check_selected_body started bounded valid summaries completed (initialState schema) flow inputs
  rw [checkAt_declarations _ _ (selectedBodies_declarations catalog defs packages (initialState schema) store)] at checked
  exact checked_execution (expressionActualOps_sound (callerAt ctx)) table.readable
    (fun _ _ selected _ => selectedBodies_sound locals safe fits selected _) _ _ _ checked state allowed

end Silver.Packages.ProtectedObjects.Getter
