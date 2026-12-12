module

public import Silver.ProtectedActionEntry
public import Silver.ScalarControlPackageOutputSource

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionSource
open Compose Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Occurrence.Mixed.ControlBlocks
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ApplicationPackageFrameLayout Initializers

/-- Bind the completion's existing scalar, declaration and tail callbacks to
their original source readers. The separate getter callback is retained. -/
noncomputable def physicalCalls (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    (base : Completion.Calls) : Completion.Calls :=
  {base with ordinary := PackageBody.ordinaryCalls file length reader cells base.ordinary}

/-- The current completion invokes the action reader with the disabled effect
context and the exact incoming prefix masks. No ordinary-procedure context is
substituted for this protected procedure. -/
theorem scan_eq (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    (base : Completion.Calls) (h : PackageHeader) (state : InitializationFrame)
    (locked : h.inAction = true) :
    Completion.bodyScan (physicalCalls file length reader cells base) file.prefixBytes h state =
      Application.body
        (PackageBody.machine file (context state) h.catalog
          (fun catalog => CatalogDeclarations.lookup catalog (context state).arrayTypes))
        (scope file h state) (input state)
        (if h.item.kind = .function then .returnOnly else .endOnly)
        (decide (h.item.kind = .procedure) && !state.initialized) := by
  let calls := physicalCalls file length reader cells base
  have ctx := current_context calls h state locked rfl
  have scan := current_input calls h state locked rfl
  change calls.ordinary.tail file.prefixBytes (Completion.context calls h state)
    (Completion.input calls h state) _ _ h.catalog {} = _
  rw [ctx, scan]
  change PackageBody.tail file file.prefixBytes (context state) (input state) _ _ h.catalog {} = _
  unfold PackageBody.tail
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
  rfl

/-- A positive scan from the current original callback supplies both its
executable source composition and the complete scalar action restriction. -/
theorem accepted {file : OriginalFile} {length reader cells base h state}
    (frame : PackageBody.Frame file h state) (valid : file.Valid) (locked : h.inAction = true)
    (positive : (Completion.bodyScan (physicalCalls file length reader cells base)
      file.prefixBytes h state).scan.position ≠ 0) :
    let tables := fun catalog => CatalogDeclarations.lookup catalog (context state).arrayTypes
    let machine := PackageBody.machine file (context state) h.catalog tables
    let actual := Completion.bodyScan (physicalCalls file length reader cells base) file.prefixBytes h state
    ∃ code, Application.SourceTrace machine (scope file h state) (input state) actual code ∧
      Composition file (context state) h.catalog (tables h.catalog)
        (layout file.prefixBytes.length h.signature.info (context state))
        (initializerLengths file.prefixBytes (context state)) (input state) code actual ∧
      ActionControl.LoopFree code ∧ code.NoProcedures ∧ code.Silent ∧ code.PackageShape ∧
      actionBlock code = true := by
  dsimp only
  rw [scan_eq file length reader cells base h state locked] at positive ⊢
  exact body_restrictions frame valid locked _ _ _ positive

end Silver.Packages.ProtectedObjects.ActionSource
