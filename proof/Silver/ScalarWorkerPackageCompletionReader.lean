module

public import Silver.ScalarWorkerApplicationScanner
public import Silver.ScalarWorkerStaticBounds
public import Silver.ProtectedCompletionGetters
public import Silver.ProtectedCompletionTables

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageCompletion
open Compose Compose.Expressions Predicate Occurrence Occurrence.Mixed ExpressionFunctions PackageNative
open ConditionNative ConditionNative.Reached ControlNative.PackageBody
open ApplicationPackageBodies ApplicationPackageDeclarations ApplicationPackageRoutineSources
open ApplicationPackageRoutineClosedFrames ApplicationPackageObjectRows ApplicationPackageFrameLayout
open ApplicationPackageFormalStorage ApplicationPackages ArrayBindings.InitializerCells

/-- The original local object reads the array backing of the hidden frame.
Every choice of machine-representable inactive slots is allowed. -/
abbrev ObjectStorage := ParserState → { raw : Storage // ArrayBindings.Native.StorageType raw }

/-- Package_Object_At omits the array-table argument of Scalar_Constraint_At
in both its global and local mode. -/
def constraint (workers : PhysicalWorkers) (text : Source) (p : Nat)
    (names : ScalarExpression.Environment) (base : Integer.Interval) : ScalarConstraintResult :=
  StaticHeaders.constraint workers text p names base {}

theorem constraint_eq (lib : PhysicalLibrary) {text p names base} (size : ValidText text)
    (valid : ScalarExpression.ValidEnvironment text names) :
    constraint lib.toPhysicalWorkers text p names base = scalarConstraintAt text p names base :=
  StaticHeaders.constraint_eq lib size valid (ArrayBindings.ValidTable.emptyItems (ArrayBindings.valid_empty_types text))

def objectCalls (workers : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader)
    (storage : ObjectStorage) : PackageObjectNative.Calls where
  base := {modelObjectCalls reader with constraint := constraint workers}
  integer text state pos first last catalog :=
    let ctx := initializerContext state first last
    let args : Workers.Inputs := ⟨text, ctx, (storage state).val, catalog, {mask := ⟨ctx.maskFirst, ctx.maskAfter⟩}⟩
    workers.integerAt args (booleanDeclarationFacts state) pos
  boolean text state pos first last catalog :=
    let ctx := initializerContext state first last
    let args : Workers.Inputs := ⟨text, ctx, (storage state).val, catalog, NativeInput.ordinary⟩
    let f := booleanDeclarationFacts state
    let result := workers.out.read .condition args pos f f.count
    (result.value, result.reads)

theorem object_cursor {calls : PackageObjectNative.Calls} (take : calls.base.take = tokenAfter)
    (text : Source) (state info localObject catalog) :
    (PackageObjectNative.run calls text state info localObject catalog).object.frame.position ≤ text.length + 1 := by
  by_cases failed : (PackageObjectNative.run calls text state info localObject catalog).object.frame.position = 0
  · rw [failed]
    exact Nat.zero_le _
  obtain ⟨named, typed, value, name, kind, parsed, done, _⟩ := PackageObjectNative.source failed
  have a := congrArg PackageObjectNative.Frame.text (PackageObjectNative.name_header name)
  have b := congrArg PackageObjectNative.Frame.text (PackageObjectNative.type_header kind)
  change named.text = text at a
  change typed.text = named.text at b
  have c : value.text = typed.text := by
    split at parsed
    · have eq := congrArg PackageObjectNative.Frame.text (PackageObjectNative.scalar_header parsed)
      exact eq
    · have eq := congrArg PackageObjectNative.Frame.text (PackageObjectNative.boolean_header parsed)
      exact eq
  have bounded := (PackageObjectNative.finish_window take (done ▸ failed)).2.1
  rwa [c, b, a, done] at bounded

def object (workers : PhysicalWorkers) (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (reader : BooleanElaboration.Native.Reader) (storage : ObjectStorage)
    (state : ParserState) (info : PackageBindings.Metadata) (localObject : Bool)
    (catalog : Visibility.Catalog) : NativeObject :=
  let calls := objectCalls workers reader storage
  let result := PackageObjectNative.run calls file.prefixBytes state info localObject catalog
  ⟨result.object, result.reads, Nat.le_trans (object_cursor (calls := calls) rfl _ _ _ _ _) (Nat.add_le_add_right length 1)⟩

def expression (workers : PhysicalWorkers) (file : OriginalFile) : RunExpression :=
  fun text ctx pos mark catalog =>
    let args : Workers.Inputs := ⟨text, ClosedPhysical.nativeContext ctx, ofList [], catalog, NativeInput.ordinary⟩
    let f := ActiveFlow.initial ctx.scalarNames (Predicate.initialFacts ctx.hasArguments)
    NativeBody.implementation.eval text (workers.inputCalls (CatalogOperands.fileAt file text) args f) mark
      (fixedAfter text pos "(" false)

def inputReader (workers : PhysicalWorkers) (file : OriginalFile) (text : Source) (ctx : ParseContext)
    (p : Nat) (facts : ActiveFlow) (catalog : Visibility.Catalog) (formal : FunctionBindings.Formal)
    (policy : NativeInput.Policy) (initials : ArrayBindings.Initials) : NativeInput.Result :=
  let args : Workers.Inputs := ⟨text, ClosedPhysical.nativeContext ctx, ofList (initials.map Integer.Interval.singleton), catalog, policy⟩
  NativeInput.implementation.eval (workers.inputCalls (CatalogOperands.fileAt file text) args facts) formal p

noncomputable def body (workers : PhysicalWorkers) (invocation : OriginalFile) (text : Source) (ctx : ParseContext)
    (before : ApplicationScan) (stop : BodyStop) (required : Bool) (catalog : Visibility.Catalog)
    (procedures : ProcedureBindings.Metadata) : ApplicationScan :=
  let file := CatalogOperands.fileAt invocation text
  let machine := ControlNative.PackageBody.machine file ctx catalog (fun cat => CatalogDeclarations.lookup cat ctx.arrayTypes)
  ApplicationScanReader.read workers machine ⟨.tail stop required, ⟨text, ctx, catalog, procedures⟩, before⟩

def returned (workers : PhysicalWorkers) (file : OriginalFile) : RunReturn :=
  fun text ctx scan mark catalog =>
    let args : Workers.Inputs := ⟨text, ClosedPhysical.nativeContext ctx, ofList [], catalog, NativeInput.ordinary⟩
    RoutineReturn.implementation.eval (workers.inputCalls (CatalogOperands.fileAt file text) args scan.facts) mark
      (fixedAfter text scan.position "return" true)

noncomputable def ordinary (workers : PhysicalWorkers) (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (reader : BooleanElaboration.Native.Reader) (cells : Storage) (storage : ObjectStorage)
    (base : OrdinaryCalls) : OrdinaryCalls :=
  {ordinaryCalls file length reader cells base with
    object := fun _ => object workers file length reader storage
    input := inputReader workers file
    tail := body workers file
    returned := returned workers file}

/-- All current completion callbacks use the selected physical workers. The
protected getter shares the ordinary input reader, with its own outer head. -/
noncomputable def completionCalls (workers : PhysicalWorkers) (file : OriginalFile)
    (length : file.prefixBytes.length ≤ maxSourceLength) (reader : BooleanElaboration.Native.Reader)
    (cells : Storage) (storage : ObjectStorage) (base : OrdinaryCalls) : Packages.ProtectedObjects.Completion.Calls :=
  Packages.ProtectedObjects.Completion.originalGetterCalls file
    (ordinary workers file length reader cells storage base)

/-- The public completion executes the current protected output prefix,
action context, return restriction and complete metadata installation. -/
noncomputable def completion (workers : PhysicalWorkers) (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (reader : BooleanElaboration.Native.Reader) (cells : Storage) (storage : ObjectStorage)
    (base : OrdinaryCalls) :=
  Packages.ProtectedObjects.Completion.run (expression workers file)
    (completionCalls workers file length reader cells storage base)

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageCompletion
end
