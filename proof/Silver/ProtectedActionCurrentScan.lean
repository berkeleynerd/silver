module

public import Silver.ProtectedPackageReaders
public import Silver.ProtectedCompletionPhysical
public import Silver.ScalarControlApplicationDisabled

@[expose] public section

namespace Silver.Packages.ProtectedObjects.PackageReaders
open Compose Predicate ApplicationPackages ApplicationPackageBodies
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open Initializers

private theorem body_disabled (file : OriginalFile) (text : Source) (ctx : ParseContext)
    (before : ApplicationScan) (stop : BodyStop) (required : Bool) (catalog : Visibility.Catalog)
    (procedures : ProcedureBindings.Metadata) (disabled : catalog.allowsProtectedCalls = false) :
    body file text ctx before stop required catalog procedures =
      PackageBody.tail file text ctx before stop required catalog procedures :=
  Application.fullBody_disabled
    (PackageBody.machine (CatalogOperands.fileAt file text) ctx catalog
      (fun c => CatalogDeclarations.lookup c ctx.arrayTypes))
    ⟨text, ctx, catalog, procedures⟩ before stop required disabled

/-- The actual current package completion and the original action callback
return identical scans under the header's protected-action guard. The tail
override leaves the actual completion context and input unchanged, and the
equality includes every rejected input and all returned masks and flags. -/
theorem action_bodyScan_eq (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    (base : OrdinaryCalls) (text : Source) (h : PackageHeader) (state : InitializationFrame)
    (locked : h.inAction = true) :
    Completion.bodyScan (completionCalls file length reader cells base) text h state =
      Completion.bodyScan (Completion.originalCalls file length reader cells base) text h state := by
  have disabled : h.catalog.allowsProtectedCalls = false := by
    simp only [PackageHeader.catalog, locked, Bool.not_true, Bool.false_and]
  let calls := completionCalls file length reader cells base
  change body file text (Completion.context calls h state) (Completion.input calls h state)
      _ _ h.catalog {} =
    PackageBody.tail file text (Completion.context calls h state) (Completion.input calls h state)
      _ _ h.catalog {}
  exact body_disabled file text _ _ _ _ h.catalog {} disabled

end Silver.Packages.ProtectedObjects.PackageReaders

namespace Silver.Packages.ProtectedObjects.ActionSource
open Compose Predicate ApplicationPackageBodies ApplicationPackages
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlBlocks
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ApplicationPackageFrameLayout Initializers

/-- Acceptance by the actual current package reader supplies the original
action source and executable composition at its actual disabled context and
input. The same decoded block has every existing action syntax restriction. -/
theorem package_accepted {file : OriginalFile} {length reader cells base h state}
    (frame : PackageBody.Frame file h state) (valid : file.Valid) (locked : h.inAction = true)
    (positive : (Completion.bodyScan (PackageReaders.completionCalls file length reader cells base)
      file.prefixBytes h state).scan.position ≠ 0) :
    let calls := PackageReaders.completionCalls file length reader cells base
    let ctx := Completion.context calls h state
    let before := Completion.input calls h state
    let tables := fun catalog => CatalogDeclarations.lookup catalog ctx.arrayTypes
    let machine := PackageBody.machine file ctx h.catalog tables
    let entered : Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary.Scope :=
      ⟨file.prefixBytes, ctx, h.catalog, {}⟩
    let actual := Completion.bodyScan calls file.prefixBytes h state
    ∃ code, Application.SourceTrace machine entered before actual code ∧
      Composition file ctx h.catalog (tables h.catalog)
        (layout file.prefixBytes.length h.signature.info ctx)
        (initializerLengths file.prefixBytes ctx) before code actual ∧
      ActionControl.LoopFree code ∧ code.NoProcedures ∧ code.Silent ∧ code.PackageShape ∧
      actionBlock code = true := by
  let calls := PackageReaders.completionCalls file length reader cells base
  have ctx := current_context calls h state locked rfl
  have initial := current_input calls h state locked rfl
  have scanned := PackageReaders.action_bodyScan_eq file length reader cells base file.prefixBytes h state locked
  have oldPositive : (Completion.bodyScan (Completion.originalCalls file length reader cells base)
      file.prefixBytes h state).scan.position ≠ 0 := by
    rw [← scanned]
    exact positive
  have source := current_accepted frame valid locked oldPositive
  dsimp only
  rw [ctx, initial, scanned]
  exact source

end Silver.Packages.ProtectedObjects.ActionSource
