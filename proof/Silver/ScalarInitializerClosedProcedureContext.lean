module

public import Silver.ScalarInitializerClosedOutputFrames
public import Silver.ScalarInitializerClosedStatements

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.ClosedPhysical
open Predicate Compose Occurrence Occurrence.Mixed ExpressionFunctions

private theorem emptyLength (text : Source) {ctx : ParseContext} (names : ctx.names = []) (p : Nat) :
    (lengthAt text ctx p false).after = 0 := by
  have absent (first last : Nat) : lookupName text ctx.names first last = 0 := by
    simp [lookupName, names, lookupFrom, lookupList]
  simp [lengthAt, absent]

private theorem noComparison {text ctx facts p r} (names : ctx.names = []) :
    ¬LengthComparisonAt text ctx facts p r := by
  rintro ⟨_, live, left, _, _⟩
  exact live ((congrArg LengthResult.after (lengthAt_complete left)).symm.trans (emptyLength text names p))

private theorem grammarEq {text} {a b : ConditionGrammar text}
    (read : a.read = b.read) (relation : a.At = b.At) : a = b := by
  cases a
  cases b
  cases read
  cases relation
  rfl

/-- Closed routines have no String bindings. Both the executable Length_At
branch and its original grammar reject the leading operand before and after
the written output assignments, even when their scalar shadowing differs. -/
theorem closedLengths (text : Source) {a b : ParseContext} (left : a.names = []) (right : b.names = []) :
    initializerLengths text a = initializerLengths text b := by
  apply grammarEq
  · funext facts p
    simp only [initializerLengths, readLengthComparison, emptyLength text left, emptyLength text right,
      ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte]
  · funext facts p r
    exact propext ⟨fun bad => (noComparison left bad).elim, fun bad => (noComparison right bad).elim⟩

/-- The original header extends the incoming typed formal pool in order.
The decoder therefore recovers every mode restriction of the exact suffix. -/
theorem procedureModes {text outer arguments} (known : CallableTypesKnown outer)
    (header : ProcedureHeaderReady text outer arguments) :
    ∀ formal ∈ procedureFormals (procedureHeaderFrame text outer arguments), formal.mode = .input ∨ formal.domain.IsScalar := by
  let h := procedureHeaderFrame text outer arguments
  have initial : CallableTypesKnown (procedureHeaderInitial text outer) := ⟨known.functions, known.procedures⟩
  have params := procedureParametersModel_callable_types_known text _ arguments initial
  have typed : CallableTypesKnown h := ⟨params.functions, params.procedures⟩
  have first : 0 < h.firstProcedureParameter := header.firstPositive
  have within : h.firstProcedureParameter ≤ h.procedures.parameters.length := header.signature.2.2.2.1
  let count := h.procedures.parameters.length + 1 - h.firstProcedureParameter
  have bounded : h.firstProcedureParameter + count - 1 ≤ h.procedures.parameters.length := by dsimp only [count]; omega
  intro formal member
  exact (ProcedureBindings.formalModels_valid h.procedures h.firstProcedureParameter count header.valid.procedures first bounded
    header.valid.arrayTypes (fun i lo hi => typed.procedures _ (ProcedureBindings.parameter_mem (by omega) (by omega))) formal member).2

/-- Read_Body is mandatory until an actual output assignment advances the
cursor. The other arm calls Body_Tail on exactly the same original state. -/
theorem procedureBody {file : OriginalFile} {calls : ProcedureBodyNative.Calls} {outer arguments locals bound ready result}
    (seen : Ordinary.ProcedureObservations calls file.prefixBytes outer arguments locals bound ready result)
    (tail : calls.bodyTail = body file false) (whole : calls.readBody = body file true) :
    let text := file.prefixBytes
    let h := procedureHeaderFrame text outer arguments
    let assigned := Ordinary.procedureInitialized text bound ready
    body file (!assigned) text (procedurePrefixContext ready locals.scalarNames.length) (Ordinary.procedureScan text bound ready)
      .endOnly (ProcedureBodyNative.closedCatalog h) h.procedures = result := by
  by_cases positive : (Ordinary.procedureStart file.prefixBytes bound).position < ready.position
  · have observed := seen.tailSelected positive
    rw [tail] at observed
    simpa only [Ordinary.procedureInitialized, decide_eq_true positive, Bool.not_true] using observed
  · have observed := seen.readSelected (Nat.le_of_not_gt positive)
    rw [whole] at observed
    simpa only [Ordinary.procedureInitialized, decide_eq_false positive, Bool.not_false] using observed

end Silver.ScalarFunctions.Initializers.ClosedPhysical
