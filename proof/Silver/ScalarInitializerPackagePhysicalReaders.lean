module

public import Silver.ScalarInitializerPackageReaders
public import Silver.ScalarInitializerPackageObjectNative

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackagePhysical
open Occurrence Occurrence.Mixed Predicate Compose Packages PackageStored

/-- The concrete changed callbacks use the same Initialization_Context,
initial flow, self mask and physical array pool as the original Ada calls.
Package locals cannot introduce arrays; the pool is still an explicit input. -/
noncomputable def calls (file : OriginalFile) (staticBoolean : BooleanElaboration.Native.Reader)
    (cells : ArrayBindings.InitializerCells.Storage) : PackageObjectNative.Calls where
  base := ApplicationPackageDeclarations.modelObjectCalls staticBoolean
  integer := fun text state p first after catalog =>
    NativeInteger.initializer (CatalogOperands.integer file) text state cells p first after catalog
  boolean := fun text state p first after catalog =>
    CatalogOperands.condition file text (initializationContext state first after) p
      (booleanDeclarationFacts state) cells catalog

/-- An array-free package frame cannot inspect a physical array cell. This
equation retains the entire returned call/read-effect record, not just a cursor. -/
theorem calls_cells {file native catalog mask facts} (empty : native.arrayNames = [])
    (left right : ArrayBindings.InitializerCells.Storage) :
    CatalogOperands.calls file native catalog mask facts left =
      CatalogOperands.calls file native catalog mask facts right := by
  have model : (fun f => ArrayBindings.InitializerCells.flow native f left) =
      (fun f => ArrayBindings.InitializerCells.flow native f right) := by
    funext f
    simp only [ArrayBindings.InitializerCells.flow, ArrayBindings.InitializerCells.projectRanges,
      empty, ArrayBindings.viewNames, List.map_nil, ArrayBindings.integerNames, List.filter_nil,
      ArrayBindings.covers, List.any_nil, Bool.false_eq_true, ↓reduceIte]
  unfold CatalogOperands.calls
  rw [model]

theorem initialFlow {ctx : EntryContext} {state : ParserState} (first after : Nat)
    (path : ctx.path = (booleanDeclarationFacts state).path) :
    booleanDeclarationFacts state = PackageStored.initial ctx (initializationContext state first after) := by
  rw [PackageStored.initial, path]
  rfl

/-- Concrete Integer_Initializer fields match the source checker from the
stored prefix and completed callable catalogue, over the full reader domain. -/
theorem integer_read {file : OriginalFile} {bound info ctx before state first after}
    (stored : Stored bound info ctx (initializationContext state first after) before)
    (scope : Scope)
    (layout : scope.layout = ApplicationPackageFrameLayout.layout bound info (initializationContext state first after))
    (matched : SameDeclarations (CatalogDeclarations.lookup scope.catalog state.arrayNames.types)
      (scope.earlier (initialState ctx.schema)))
    (path : ctx.path = (booleanDeclarationFacts state).path)
    (mask : 0 < first ∧ first < after) (p : Nat) (bounded : p ≤ file.prefixBytes.length + 1)
    (staticBoolean : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage) :
    OperandReading.fields ((calls file staticBoolean cells).integer file.prefixBytes state p first after scope.catalog) =
      NativeInteger.Operand.fromSource (scope.caller ctx before)
        (checkInteger ((readers file (initializationContext state first after) ctx scope before ⟨first, after⟩).integer
          .allElements (PackageStored.initial ctx (initializationContext state first after)))
          (scope.caller ctx before) (scope.earlier (initialState ctx.schema)) p (scope.flow ctx before)) := by
  have masked : (⟨(initializationContext state first after).maskFirst,
      (initializationContext state first after).maskAfter⟩ : PackageBindings.NameSpan) = ⟨first, after⟩ := by
    simp only [initializationContext, mask.1, mask.2, and_self, ↓reduceIte]
  change OperandReading.fields ((CatalogOperands.calls (CatalogOperands.fileAt file file.prefixBytes)
    (initializationContext state first after) scope.catalog
    ⟨(initializationContext state first after).maskFirst, (initializationContext state first after).maskAfter⟩
    (booleanDeclarationFacts state) cells).integer p) = _
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl,
    masked, initialFlow first after path, calls_cells stored.arrays cells before.cells]
  exact stored.integerRead scope layout matched ⟨first, after⟩ p bounded

/-- The native Boolean call uses an empty explicit input mask while keeping
the declared-name mask in Initialization_Context. -/
theorem boolean_read {file : OriginalFile} {bound info ctx before state first after}
    (stored : Stored bound info ctx (initializationContext state first after) before)
    (scope : Scope)
    (layout : scope.layout = ApplicationPackageFrameLayout.layout bound info (initializationContext state first after))
    (matched : SameDeclarations (CatalogDeclarations.lookup scope.catalog state.arrayNames.types)
      (scope.earlier (initialState ctx.schema)))
    (path : ctx.path = (booleanDeclarationFacts state).path)
    (env : ReachedContext (file := file) (initializationContext state first after)
      (fun f => ArrayBindings.InitializerCells.flow (initializationContext state first after) f before.cells)
      (scope.earlier (initialState ctx.schema)) (initializerLengths file.prefixBytes (initializationContext state first after)))
    (within : ctx.path.Bounded) (p : Nat) (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1)
    (staticBoolean : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage) :
    ((calls file staticBoolean cells).boolean file.prefixBytes state p first after scope.catalog).1.after =
      NativeBoolean.cursor (checkBoolean
        (conditionOperand ((readers file (initializationContext state first after) ctx scope before ⟨0, 0⟩).condition .allElements)
          (PackageStored.initial ctx (initializationContext state first after)))
        (scope.caller ctx before) (scope.earlier (initialState ctx.schema)) p (scope.flow ctx before)) := by
  change ((CatalogOperands.calls (CatalogOperands.fileAt file file.prefixBytes)
    (initializationContext state first after) scope.catalog ⟨0, 0⟩ (booleanDeclarationFacts state) cells).boolean p).1.after = _
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl,
    initialFlow first after path, calls_cells stored.arrays cells before.cells]
  exact stored.booleanRead scope layout matched ⟨0, 0⟩ env within p started bounded

end Silver.ScalarFunctions.Initializers.PackagePhysical
