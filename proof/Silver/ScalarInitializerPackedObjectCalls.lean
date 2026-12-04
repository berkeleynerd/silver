module

public import Silver.ScalarInitializerPackedObjectSite
public import Silver.ScalarInitializerPackedContext
public import Silver.ScalarCallRoutineCatalogRepresentation

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Compose.Expressions Predicate Packages Occurrence Occurrence.Mixed ExpressionFunctions
open PackageNative ConditionNative ConditionNative.Reached ApplicationPackageDeclarations ApplicationPackageBodies
open ControlNative.PackageBody PackageObjectNative ArrayBindings.InitializerCells

/-- The source chooses Integer_Initializer or Read_Condition_Into only after
it has read the object name and type. The former uses the declared name mask.
The latter passes that name in the context and an empty input-policy mask. -/
def PackageObjectCalls (physical : PhysicalWorkers) (file : OriginalFile) (reader : BooleanElaboration.Native.Reader)
    (modelCells : Storage) (typed : PackageObjectNative.Frame) : Prop :=
  let state := typed.result.object.frame
  let p := typed.result.object.initFirst
  let ctx := initializerContext state typed.first typed.last
  let catalog := {typed.catalog with subtypes := state.subtypeNames}
  let f := booleanDeclarationFacts state
  ∀ nativeCells : Storage, ArrayBindings.Native.StorageType nativeCells →
    let inputs (mask : PackageBindings.NameSpan) : Workers.Inputs := ⟨file.prefixBytes, ctx, nativeCells, catalog, {mask}⟩
    physical.integerAt (inputs ⟨ctx.maskFirst, ctx.maskAfter⟩) f p =
      (PackagePhysical.calls file reader modelCells).integer file.prefixBytes state p typed.first typed.last catalog ∧
    (let value := physical.out.read .condition (inputs ⟨0, 0⟩) p f f.count
     (value.value, value.reads) =
       (PackagePhysical.calls file reader modelCells).boolean file.prefixBytes state p typed.first typed.last catalog)

attribute [local irreducible] CatalogOperands.calls NativeInput.callsAt

theorem packageLocalStage {file : OriginalFile} (physical : PhysicalLibrary)
    {reader cells} {h : PackageHeader} {info state named typed} (original : file.Valid) (size : ValidText file.prefixBytes)
    (prior : ObjectFields file.prefixBytes info state) (started : file.first ≤ state.position)
    (within : h.catalog.library.completed ≤ h.catalog.library.routines.length)
    (libraryType : h.catalog.library.Typed) (writes : CompletedFunctionWrites h.catalog.library)
    (first : nameStep (PackagePhysical.calls file reader cells)
      (initial (PackagePhysical.calls file reader cells) file.prefixBytes state info true h.catalog) = some named)
    (second : typeStep (PackagePhysical.calls file reader cells) named = some typed) :
    PackageObjectCalls physical.toPhysicalWorkers file reader cells typed := by
  let state' := typed.result.object.frame
  let cat := {typed.catalog with subtypes := state'.subtypeNames}
  let c := initializationContext state' typed.first typed.last
  let f := booleanDeclarationFacts state'
  obtain ⟨_, _, _, catalog, atName, _⟩ := local_header reader rfl first second
  have window := local_window reader rfl first second
  have hidden := name_local_frame rfl first
  have present := hidden.2.2.2
  rw [hidden.2.2.1] at present
  have frameEq := (type_frame second).trans hidden.2.2.1
  have fr : ReaderFrame file.prefixBytes state' := by
    change ReaderFrame file.prefixBytes typed.result.object.frame
    rw [frameEq]
    exact prior.reader.hide_outer _ _ present
  have arrays : state'.arrayNames.names = [] := (local_arrays reader rfl first second) ▸ prior.closed.arrayNames
  have locals : cat.locals = {} := congrArg Visibility.Catalog.locals catalog
  have library : cat.library = h.catalog.library := by
    change typed.catalog.library = h.catalog.library
    exact congrArg Visibility.Catalog.library catalog
  have formals : Visibility.FormalNamesTyped cat.formals := by
    change Visibility.FormalNamesTyped typed.catalog.formals
    rw [catalog]
    exact RoutineCatalogNative.header_formals_typed h libraryType
  have localValid : FunctionBindings.ValidMetadata file.prefixBytes cat.locals := locals ▸ FunctionBindings.valid_empty _
  have name := skipAt_advances file.prefixBytes state.position prior.reader.cursor
    (atName ▸ Nat.ne_of_gt window.1)
  have start : file.first ≤ typed.result.object.initFirst :=
    Nat.le_trans (Nat.le_trans started (atName ▸ name)) (Nat.le_of_lt (Nat.lt_trans window.2.1 window.2.2.1))
  have mask : (⟨c.maskFirst, c.maskAfter⟩ : Named.NameState).Valid file.prefixBytes := by
    apply Or.inr
    simpa only [c, initializationContext, window.1, window.2.1, and_self, ↓reduceIte] using
      And.intro window.1 (And.intro window.2.1 (Nat.le_trans (Nat.le_of_lt window.2.2.1) window.2.2.2))
  intro raw rawType
  have inputs := packedObjectReaders physical state' raw original size fr arrays rawType cat localValid
    fr.native.base.2.2.2.2.2.2.2.1 (by rw [library]; exact within) (by rw [library]; exact libraryType) formals (by rw [library]; exact writes)
  have ints := (inputs typed.first typed.last mask ⟨c.maskFirst,c.maskAfter⟩ mask _ start window.2.2.2).1
  have flags := (inputs typed.first typed.last mask ⟨0,0⟩ (.inl ⟨rfl,rfl⟩) _ start window.2.2.2).2.1
  have same (m : PackageBindings.NameSpan) := PackagePhysical.calls_cells (file := file) (native := c) (catalog := cat)
    (mask := m) (facts := f) arrays raw cells
  apply And.intro
  · apply ints.trans
    change (CatalogOperands.calls file c cat ⟨c.maskFirst, c.maskAfter⟩ f raw).integer typed.result.object.initFirst =
      (CatalogOperands.calls (CatalogOperands.fileAt file file.prefixBytes) c cat ⟨c.maskFirst, c.maskAfter⟩ f cells).integer typed.result.object.initFirst
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl, same]
  · apply flags.trans
    change (CatalogOperands.calls file c cat ⟨0,0⟩ f raw).boolean typed.result.object.initFirst =
      (CatalogOperands.calls (CatalogOperands.fileAt file file.prefixBytes) c cat ⟨0,0⟩ f cells).boolean typed.result.object.initFirst
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl, same]

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
