module

public import Silver.ScalarInitializerClosedParameterEntry
public import Silver.ScalarCallOutputPrefixNative

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.ClosedPhysical
open Predicate Compose Occurrence Occurrence.Mixed ExpressionFunctions

noncomputable def outputs (invocation : OriginalFile) (text : Source) (frame : ParserState)
    (count : Nat) (catalog : Visibility.Catalog) : ParserState :=
  let file := CatalogOperands.fileAt invocation text
  let c := procedurePrefixContext frame count
  OutputPrefix.prefixImplementation.eval file frame count catalog (CatalogDeclarations.lookup catalog c.arrayTypes)
    (initializerLengths file.prefixBytes c)

private theorem outputRun {file : OriginalFile} {frame count catalog a b lengths} (same : SameDeclarations a b)
    (window : List ProcedureBindings.Formal) (current : ParserState) :
    OutputPrefix.run file frame count catalog a lengths window current = OutputPrefix.run file frame count catalog b lengths window current := by
  induction window generalizing current with
  | nil => rfl
  | cons formal rest ih =>
    have step : OutputPrefix.nativeStep file frame current formal count catalog a lengths =
        OutputPrefix.nativeStep file frame current formal count catalog b lengths := by
      dsimp only [OutputPrefix.nativeStep]
      rw [NativeInput.callsAt_declarations file (procedurePrefixContext frame count) catalog NativeInput.ordinary
        (procedurePrefixFacts frame count) (fun facts => (procedurePrefixContext frame count).flow facts) lengths same]
    let remaining := fun static => OutputPrefix.run file frame count catalog static lengths rest
    let next := fun static => OutputPrefix.nativeStep file frame current formal count catalog static lengths
    change (if current.position = 0 then invalidState else if formal.mode ≠ .output then remaining a current else remaining a (next a)) =
      (if current.position = 0 then invalidState else if formal.mode ≠ .output then remaining b current else remaining b (next b))
    split
    · rfl
    · split
      · exact ih _
      · change remaining a (OutputPrefix.nativeStep file frame current formal count catalog a lengths) = _
        rw [step]
        exact ih _

/-- Each successful output assignment is read in the fixed input frame
and installed in order. Later RHS expressions see the original formal window. -/
theorem outputs_original {file : OriginalFile} {frame count catalog semantic}
    (same : SameDeclarations (CatalogDeclarations.lookup catalog frame.arrayNames.types) semantic)
    (accepted : (outputs file file.prefixBytes frame count catalog).position ≠ 0) (first : 0 < frame.firstProcedureParameter) :
    let c := procedurePrefixContext frame count
    ∃ rows, OutputPrefix.SourceAt file frame count catalog semantic (initializerLengths file.prefixBytes c)
      (OutputPrefix.formalWindow frame) frame rows (outputs file file.prefixBytes frame count catalog) := by
  let c := procedurePrefixContext frame count
  have seen : outputs file file.prefixBytes frame count catalog = OutputPrefix.run file frame count catalog semantic
      (initializerLengths file.prefixBytes c) (OutputPrefix.formalWindow frame) frame := by
    unfold outputs
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl, OutputPrefix.prefix_eq_run _ _ _ _ _ _ first]
    exact outputRun same _ _
  rw [seen] at accepted ⊢
  exact OutputPrefix.run_source accepted

end Silver.ScalarFunctions.Initializers.ClosedPhysical
