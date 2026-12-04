module

public import Silver.ScalarInitializerClosedPhysical
public import Silver.ScalarCallLocalFunctionNative
public import Silver.ScalarCallProcedureObservations
public import Silver.ScalarCallReachedDeclarations

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.ClosedPhysical
open Compose Predicate Occurrence Occurrence.Mixed ExpressionFunctions

/-- The initial scalar/Boolean local pool at a routine declaration is empty.
The positive cursor strictly reduces the remaining source window on every
successful step, as required by Function_Locals_Model. -/
noncomputable def locals (invocation : OriginalFile) (text : Source) (frame : ParserState)
    (arguments : Bool) (catalog : Visibility.Catalog) : ParserState :=
  let file := CatalogOperands.fileAt invocation text
  scan file arguments catalog emptyFacts.cells (remainingAt text frame.position + 1) frame

private theorem locals_here (file : OriginalFile) (frame : ParserState) (arguments : Bool) (catalog : Visibility.Catalog) :
    locals file file.prefixBytes frame arguments catalog =
      scan file arguments catalog emptyFacts.cells (remainingAt file.prefixBytes frame.position + 1) frame := by
  simp only [locals, CatalogOperands.fileAt, ↓reduceIte]

/-- Recover the actual local declarations invoked by both native routine
wrappers from the source and the reached catalogue at the original header. -/
theorem locals_original {file : OriginalFile} {outer arguments proc header} (source : ClosedHeaderAt file.prefixBytes outer arguments proc header)
    (valid : file.Valid) (outerValid : Expressions.ValidState file.prefixBytes outer) (first : file.first ≤ header.position)
    (prior : Prefix) {schema : Packages.StateSchema} (safe : prior.Valid schema) (matched : prior.Matches header)
    (accepted : (locals file file.prefixBytes header arguments (closedObjectScope header proc prior).catalog).position ≠ 0) :
    let s := closedObjectScope header proc prior
    ∃ result, readStoredObjects .closedLocal file arguments closedContext s (storedReaders file closedContext s) header emptyFacts = some result ∧
      locals file file.prefixBytes header arguments s.catalog = result.control ∧
      ObjectElaboration file closedContext emptyFacts closedInputs (freshStores emptyFrame) result
        (readStoredChecks .closedLocal file arguments closedContext s (storedReaders file closedContext s) header emptyFacts) := by
  rw [locals_here] at accepted
  obtain ⟨result, read, control, checked⟩ := fromHeader source valid outerValid first prior safe matched _ accepted
  exact ⟨result, read, (locals_here ..).trans control.symm, checked⟩

/-- Function_Return uses the terminal statement cursor and active facts. The
call table for its result is reconstructed from the original native catalogue. -/
noncomputable def returned (invocation : OriginalFile) (text : Source) (ctx : ParseContext) (scan : BodyScan)
    (mark : FunctionTypeResult) (catalog : Visibility.Catalog) : NativeInput.Result :=
  let file := CatalogOperands.fileAt invocation text
  RoutineReturn.native file ctx catalog scan (CatalogDeclarations.lookup catalog ctx.arrayTypes)
    (initializerLengths file.prefixBytes ctx) mark

attribute [local irreducible] NativeInput.callsAt reachedSource initializerLengths

theorem returned_original {file : OriginalFile} {ctx : ParseContext} {catalog : Visibility.Catalog}
    {static : Bodies} (same : SameDeclarations (CatalogDeclarations.lookup catalog ctx.arrayTypes) static)
    (scan : BodyScan) (mark : FunctionTypeResult)
    (accepted : (returned file file.prefixBytes ctx scan mark catalog).after ≠ 0) :
    ∃ input, RoutineReturn.read file ctx catalog scan static (initializerLengths file.prefixBytes ctx) mark = some input ∧
      returned file file.prefixBytes ctx scan mark catalog = NativeInput.parsedResult ⟨ctx, catalog, none⟩ input := by
  have raw : returned file file.prefixBytes ctx scan mark catalog =
      RoutineReturn.native file ctx catalog scan static (initializerLengths file.prefixBytes ctx) mark := by
    unfold returned
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
    dsimp only [RoutineReturn.native]
    rw [NativeInput.callsAt_declarations file ctx catalog NativeInput.ordinary scan.facts ctx.flow (initializerLengths file.prefixBytes ctx) same]
  obtain ⟨input, read, projection⟩ := RoutineReturn.native_accepted (raw ▸ accepted)
  exact ⟨input, read, raw.trans projection⟩

end Silver.ScalarFunctions.Initializers.ClosedPhysical
