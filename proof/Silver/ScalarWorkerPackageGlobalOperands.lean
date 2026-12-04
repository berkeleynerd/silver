module

public import Silver.ScalarInitializerPackedObjectSite
public import Silver.ScalarInitializerPackageGlobalBridge

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached
open ScalarExpression.Native ArrayBindings.InitializerCells

/-- The nonlocal Integer arm passes the declaring name, and uses the native
defaults for the entire array store, caller, flow, role, sign and read mode. -/
def integer (w : PhysicalWorkers) (text : Source) (p : Nat) (names : ScalarExpression.Environment)
    (first after : Nat) : FullResult :=
  w.integer.expressionAt (valueFrame names first after {} [] true) text p true .allElements

theorem integer_result (lib : PhysicalLibrary) {text names first after p} (size : Expressions.ValidText text)
    (named : ScalarExpression.ValidEnvironment text names) (mask : ScalarExpression.ValidMask text first after)
    (bound : p ≤ text.length + 1) :
    integer lib.toPhysicalWorkers text p names first after =
      ⟨ScalarExpression.read text p names first after (elaborating := true), ScalarReadEffects.noReads⟩ := by
  have arrays := ArrayBindings.ValidTable.emptyItems (ArrayBindings.valid_empty_types text)
  have cells : ArrayBindings.ValidInitials [] := by simp [ArrayBindings.ValidInitials]
  have read := lib.default_table size named mask arrays cells true true .allElements bound
  rw [table_read_empty] at read
  exact read

/-- Boolean_Initializer_After executes Read_Condition_Into on the normalized
declaration context, No_Functions and Ordinary_Input. The out discriminant
comes from the actual state's scalar table independently of the flow. -/
def condition (w : PhysicalWorkers) (text : Source) (s : ParserState) (cells : Storage)
    (p first after : Nat) : ConditionNative.Result :=
  let a : Workers.Inputs := ⟨text, initializerContext s first after, cells, PackageNoCalls.noFunctions, NativeInput.ordinary⟩
  w.out.read .condition a p (booleanDeclarationFacts s) s.scalarNames.length

/-- At an array-free package declaration, arbitrary machine-representable
backing cells give the same original Boolean reading. The comparison retains
the result flows and every read effect before the wrapper takes After. -/
theorem condition_result (lib : PhysicalLibrary) {file : OriginalFile} (s : ParserState)
    (original : file.Valid) (size : Expressions.ValidText file.prefixBytes)
    (frame : ApplicationPackageDeclarations.ReaderFrame file.prefixBytes s) (arrays : s.arrayNames.names = [])
    (cells : Storage) (typed : ArrayBindings.Native.StorageType cells) (modelCells : Storage)
    (p first after : Nat) (mask : (⟨(initializationContext s first after).maskFirst,
      (initializationContext s first after).maskAfter⟩ : Named.NameState).Valid file.prefixBytes)
    (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) :
    let result := condition lib.toPhysicalWorkers file.prefixBytes s cells p first after
    (result.value, result.reads) =
      CatalogOperands.condition file file.prefixBytes (initializationContext s first after) p
        (booleanDeclarationFacts s) modelCells PackageNoCalls.noFunctions := by
  let cat := PackageNoCalls.noFunctions
  have libraryType : cat.library.Typed := by
    simp [cat, PackageNoCalls.noFunctions, PackageBindings.Metadata.Typed, PackageBindings.NameSpan.Typed]
  have writes : ApplicationPackageDeclarations.CompletedFunctionWrites cat.library := fun i positive within _ =>
    False.elim (Nat.not_lt_of_ge within positive)
  have operands := Application.packedObjectReaders lib s cells original size frame arrays typed cat
    (FunctionBindings.valid_empty _) (IntegerSubtypes.valid_empty _) (Nat.zero_le _) libraryType
    Visibility.FormalNamesTyped.empty writes
  have read := (operands first after mask ⟨0, 0⟩ (.inl ⟨rfl, rfl⟩) p start bound).2.1
  have count : (booleanDeclarationFacts s).count = s.scalarNames.length := by
    simp only [booleanDeclarationFacts, ActiveFlow.initial_count]
  dsimp only [condition]
  rw [← count]
  refine read.trans ?_
  change (CatalogOperands.calls file (initializationContext s first after) cat ⟨0, 0⟩ (booleanDeclarationFacts s) cells).boolean p =
    (CatalogOperands.calls (CatalogOperands.fileAt file file.prefixBytes) _ _ _ _ modelCells).boolean p
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl, PackagePhysical.calls_cells
    (native := initializationContext s first after) (file := file) arrays cells modelCells]

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
