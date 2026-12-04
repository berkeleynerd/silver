module

public import Silver.ScalarControlPackageTerminal

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Compose Predicate Packages PackageBindings ApplicationPackages ApplicationPackageFrameLayout ApplicationPackageBodies
open ExpressionFunctions ExpressionFunctions.PackageNative Initializers ControlBlocks

theorem TerminalAt.agrees {file h s static env scan code arm value} {schema : StateSchema} {cells : List Cell}
    (source : TerminalAt file h s static env scan code arm value)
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
    have raw := returned.original.returned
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

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
