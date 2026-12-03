module

public import Silver.ScalarWorkerStaticBounds
public import Silver.ScalarInitializerFlatCellBounds
public import Silver.ScalarInitializerPhysicalArrayObject

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.StaticHeaders
open Compose ScalarExpression ScalarExpression.Native
open Occurrence.Mixed.ConditionNative.Reached
open ArrayBindings.InitializerCells

/-- Anonymous array bounds and single-element choices pass the actual interval
pool, rather than replacing its cells with singleton values. -/
def arrayRead (w : PhysicalWorkers) (text : Source) (state : ParserState)
    (cells : Storage) (p : Nat) : ScalarExpression.Result :=
  (w.integer.expressionAt (OutputReader.FlatReader.defaultFrame state.scalarNames 0 0
    state.arrayNames.table cells true) text p true .allElements).toResult

theorem arrayRead_static (lib : PhysicalLibrary) {text state cells}
    (valid : ScalarExpression.Native.ValidText text)
    (named : ScalarExpression.ValidEnvironment text state.scalarNames)
    (metadata : ArrayBindings.ValidTable text state.arrayNames.table)
    (initials : ArrayBindings.ValidInitials state.arrayNames.values)
    (typed : ArrayBindings.Native.StorageType cells) :
    PhysicalArrayHeaders.ReadsStatic text state (arrayRead lib.toPhysicalWorkers text state cells) := by
  intro p within
  obtain ⟨bodies, returns, loops⟩ := lib.rawInteger _ _ _
    (OutputReader.FlatReader.default_cells_contracts valid named (Or.inl ⟨rfl, rfl⟩) metadata typed true)
  exact OutputReader.FlatReader.physical_static_table lib.integer lib.user valid named
    (Or.inl ⟨rfl, rfl⟩) metadata cells initials true true .allElements within bodies returns loops

theorem arrayParts_eq (lib : PhysicalLibrary) {text state cells}
    (valid : ScalarExpression.Native.ValidText text)
    (named : ScalarExpression.ValidEnvironment text state.scalarNames)
    (metadata : ArrayBindings.ValidTable text state.arrayNames.table)
    (initials : ArrayBindings.ValidInitials state.arrayNames.values)
    (typed : ArrayBindings.Native.StorageType cells) :
    PhysicalArrayHeaders.staticParts (PhysicalArrayHeaders.parts text state
      (arrayRead lib.toPhysicalWorkers text state cells)) =
      PhysicalArrayHeaders.staticParts (arrayDeclarationParts text state) :=
  PhysicalArrayHeaders.headers_of_read (arrayRead_static lib valid named metadata initials typed)

theorem arrayChoice_eq (lib : PhysicalLibrary) {text state cells}
    (valid : ScalarExpression.Native.ValidText text)
    (named : ScalarExpression.ValidEnvironment text state.scalarNames)
    (metadata : ArrayBindings.ValidTable text state.arrayNames.table)
    (initials : ArrayBindings.ValidInitials state.arrayNames.values)
    (typed : ArrayBindings.Native.StorageType cells)
    (parts : ArrayDeclarationParts) (within : parts.position ≤ text.length + 1) :
    PhysicalArrayHeaders.choice text parts (arrayRead lib.toPhysicalWorkers text state cells) =
      arrayComponentsFirst text state parts :=
  PhysicalArrayHeaders.choices_of_read (arrayRead_static lib valid named metadata initials typed) parts within

/-- Compare the entire Integer or Boolean array declaration, not just its
successful header. A nonstatic bound rejects with the same invalid state;
static headers retain the complete singleton-choice and component results. -/
theorem arrayObject_eq (lib : PhysicalLibrary) (ri : NativeInteger.Reader) (rb : NativeArrayReads.ModelReader)
    {text state cells arguments catalog}
    (valid : ScalarExpression.Native.ValidText text)
    (named : ScalarExpression.ValidEnvironment text state.scalarNames)
    (metadata : ArrayBindings.ValidTable text state.arrayNames.table)
    (initials : ArrayBindings.ValidInitials state.arrayNames.values)
    (typed : ArrayBindings.Native.StorageType cells) :
    PhysicalArrayHeaders.objectWith (arrayRead lib.toPhysicalWorkers text state cells) ri rb text state cells arguments catalog =
      PhysicalArrayHeaders.object ri rb text state cells arguments catalog :=
  (PhysicalArrayHeaders.objectWith_eq ri rb text state cells arguments catalog
    (arrayRead_static lib valid named metadata initials typed)).trans
      (PhysicalArrayHeaders.object_eq ri rb text state cells arguments catalog named.1).symm

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.StaticHeaders
