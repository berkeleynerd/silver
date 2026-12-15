module

public import Silver.ProtectedCompletionGetters
public import Silver.ProtectedActionScan

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Completion
open Compose Predicate
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.ExpressionFunctions.PackageNative

/-- One original completion interface supplies both the scalar/declaration
callbacks and the separate protected getter. The getter's arguments use the
same physical input callback as the ordinary output fallback. -/
noncomputable def originalCalls (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    (base : OrdinaryCalls) : Calls :=
  originalGetterCalls file (PackageBody.ordinaryCalls file length reader cells base)

end Silver.Packages.ProtectedObjects.Completion

namespace Silver.Packages.ProtectedObjects.ActionSource
open Compose Predicate ApplicationPackageBodies ApplicationPackages
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlBlocks
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ApplicationPackageFrameLayout Initializers

/-- The current completion's fully selected original callbacks supply the
executable action body and its complete syntax restriction. This interface has
no arbitrary getter callback; the same calls serve the output-prefix theorem. -/
theorem current_accepted {file : OriginalFile} {length reader cells base h state}
    (frame : PackageBody.Frame file h state) (valid : file.Valid) (locked : h.inAction = true)
    (positive : (Completion.bodyScan (Completion.originalCalls file length reader cells base)
      file.prefixBytes h state).scan.position ≠ 0) :
    let tables := fun catalog => CatalogDeclarations.lookup catalog (context state).arrayTypes
    let machine := PackageBody.machine file (context state) h.catalog tables
    let actual := Completion.bodyScan (Completion.originalCalls file length reader cells base) file.prefixBytes h state
    ∃ code, Application.SourceTrace machine (scope file h state) (input state) actual code ∧
      Composition file (context state) h.catalog (tables h.catalog)
        (layout file.prefixBytes.length h.signature.info (context state))
        (initializerLengths file.prefixBytes (context state)) (input state) code actual ∧
      ActionControl.LoopFree code ∧ code.NoProcedures ∧ code.Silent ∧ code.PackageShape ∧
      actionBlock code = true := by
  let seed : Completion.Calls :=
    {Completion.originalCalls file length reader cells base with ordinary := base}
  have selected : physicalCalls file length reader cells seed =
      Completion.originalCalls file length reader cells base := rfl
  have scanned : (Completion.bodyScan (physicalCalls file length reader cells seed)
      file.prefixBytes h state).scan.position ≠ 0 := by
    simpa only [selected] using positive
  have source := accepted (base := seed) frame valid locked scanned
  simpa only [selected] using source

end Silver.Packages.ProtectedObjects.ActionSource
