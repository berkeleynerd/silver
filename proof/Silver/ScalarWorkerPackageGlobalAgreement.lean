module

public import Silver.ScalarWorkerPackageGlobalObjects
public import Silver.ScalarWorkerPackageGlobalScope
public import Silver.ScalarInitializerStaticBooleanReaders
public import Silver.StaticBooleanActualSource

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
open Compose Compose.Expressions Predicate Occurrence Occurrence.Mixed ApplicationPackageDeclarations
open ConditionNative.Reached ArrayBindings.InitializerCells BooleanElaboration.Native.SourceImports

/-- Both condition computations must pass the Object's own static end and
terminator checks on every reachable initializer, including failing inputs. -/
def ConditionAgreement (lib : PhysicalLibrary) : Prop :=
  ∀ {file : OriginalFile} (s : ParserState), file.Valid → ValidText file.prefixBytes →
    ReaderFrame file.prefixBytes s → PackageNoCalls.GlobalScope file.prefixBytes s →
    ∀ (cells : Storage), ArrayBindings.Native.StorageType cells → ∀ (p first last prior : Nat),
      newNameAllowed file.prefixBytes s first last false = true → last ≤ file.prefixBytes.length + 1 →
      file.first ≤ p → p ≤ file.prefixBytes.length + 1 →
      let text := file.prefixBytes
      let pass := acceptsCursor text prior (BooleanElaboration.Native.closedReader .condition text s p).after
      pass (condition lib.toPhysicalWorkers text s cells p first last).value.after ↔
        pass (booleanInitializerAfter text s p first last)

/-- Execute both actual global value workers before observing the original
static reader and terminating semicolon at the physical Object call site. -/
theorem selected_object (lib : PhysicalLibrary) (static : Current.Library)
    (known : ConditionAgreement lib) (backing : PackageCompletion.ObjectStorage) {file : OriginalFile}
    (original : file.Valid) (size : ValidText file.prefixBytes) (s : ParserState)
    (reader : ReaderFrame file.prefixBytes s) (scope : PackageNoCalls.GlobalScope file.prefixBytes s)
    (start : file.first ≤ max 1 s.position) (info : PackageBindings.Metadata) :
    read lib.toPhysicalWorkers static.condition backing (flag lib.toPhysicalWorkers backing) file.prefixBytes s info =
      ⟨objectStep (modelObjectCalls static.condition) file.prefixBytes s info false, PackageBindings.emptyStateSet⟩ := by
  apply read_equal lib static.condition backing _ _ size s reader info
  intro first last span skipped _ fresh frame p later upper
  have retained := reader.hidden_name (hideName file.prefixBytes s.hiding first last)
  have framed := scope.hidden (hideName file.prefixBytes s.hiding first last)
  have afterStart : file.first ≤ p :=
    Nat.le_trans start (Nat.max_le.mpr ⟨by have := span.1; have := span.2.1; omega,
      by have := span.2.1; omega⟩)
  have checked := static.checkedReaders.bodies.determined BooleanElaboration.Native.SourceChecks.actual_checked
    file.prefixBytes frame .condition p ⟨size, retained.typed, retained.valid, upper⟩
  change static.condition file.prefixBytes frame p = _ at checked
  change acceptsCursor _ _ (static.condition file.prefixBytes frame p).after _ ↔
    acceptsCursor _ _ (static.condition file.prefixBytes frame p).after _
  rw [checked]
  exact known frame original size retained framed (backing frame).val (backing frame).property p first last s.position
    fresh span.2.2 afterStart upper

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
end
