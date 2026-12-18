module

public import Silver.ScalarWorkerFunctionHeader
public import Silver.ScalarWorkerFunctionBody
public import Silver.ProtectedOrdinaryRoutineMetadata

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.FunctionSource
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageInitializers ApplicationPackageFrameLayout
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open Initializers OrdinaryRuntime

/-- A single source installation determines both the private interpreter
and its checks. The same original completion records the empty callee and
acquisition sets, with no callable scalar function in its incoming prefix. -/
structure Original (workers : ConditionNative.Reached.PhysicalWorkers) (file : OriginalFile)
    (calls : Completion.Calls) (declarationCalls : OrdinaryCalls)
    (specText : Silver.Source) (specResult : SpecificationResult) (seeds : List ConstantSeed)
    (globals : ParserState) (info : Metadata) (p : Prefix) (library : RoutineLibrary)
    (out : CompletionResult) (f : Computation) : Prop where
  read : Completion.run (MainPhysical.expression file) calls file.prefixBytes globals info = out
  block : ¬selected file.prefixBytes (packageHeader file.prefixBytes globals info)
  fourth : out.info.completed = 4
  outside : (packageHeader file.prefixBytes globals info).inAction = false
  prior : PrefixFacts info p library
  noFunctions : ∀ frame id, p.bodies frame id = none
  original :
    let h := packageHeader file.prefixBytes globals info
    let env : Statements.Environment := ⟨p, ScalarProcedures.LocalTable.empty, library⟩
    ∃ i : Installation,
      i.Original workers file calls declarationCalls globals info specText specResult seeds env out ∧
      i.checks file declarationCalls globals info specText specResult seeds env = some f.checks ∧
      i.returned.directCallees = emptyRoutineSet ∧ i.returned.acquiresProtected = false ∧
      let body := i.body file declarationCalls h seeds env out
      body.signature = .function f.signature ∧ body.effects.cells = [] ∧
      f = computation info.stateSchema body f.checks ∧ Independent info.stateSchema body f

/-- Use the accepted Current completion after the three protected
procedures. The private result agrees with source execution at every
fitting shared state and the source-derived obligations are in fragment. -/
theorem read {file : OriginalFile} {length reader cells base globals info out}
    {specText : Silver.Source} {specInfo : Metadata} {specResult : SpecificationResult}
    (specified : Specification.ActionSeeds reader specText specInfo specResult)
    (acceptedSpec : specResult.exports.position ≠ 0)
    (specValid : ValidText specText) (specTyped : specInfo.Typed)
    (physical : ConditionNative.Reached.PhysicalLibrary) (valid : file.Valid) (size : ValidText file.prefixBytes)
    (history : ActionSource.RoutineSources specText specResult.exports.scalarNames file.prefixBytes globals info)
    (schemaValid : info.stateSchema.Valid) {p : Prefix} {library : RoutineLibrary}
    (prior : PrefixFacts info p library) (noLocals : p.locals = []) (started : file.first ≤ globals.position)
    (count : info.completed = 3) (boundary : info.protectedRoutineCount = 3)
    (procedures : ∀ id, 0 < id → id ≤ 3 → (info.routineAt id).kind = .procedure)
    (sig : (info.routineAt 4).signature info = .function computeSignature)
    (ordinary : ¬selected file.prefixBytes (packageHeader file.prefixBytes globals info))
    (completed : Completion.run (MainPhysical.expression file) (PackageReaders.completionCalls file length reader cells base)
      file.prefixBytes globals info = out)
    (positive : out.globals.position ≠ 0)
    (reads : (out.info.routineAt 4).mayRead = emptyStateSet)
    (writes : (out.info.routineAt 4).mayWrite = emptyStateSet)
    (callees : (out.info.routineAt 4).directCallees = emptyRoutineSet)
    (acquires : (out.info.routineAt 4).acquiresProtected = false) :
    ∃ f : Computation, f.signature = computeSignature ∧ f.Checked ∧
      Original physical.toPhysicalWorkers file (PackageReaders.completionCalls file length reader cells base)
        (PackageBody.ordinaryCalls file length reader cells base) specText specResult specified.seeds
        globals info p library out f := by
  let calls := PackageReaders.completionCalls file length reader cells base
  let decls := PackageBody.ordinaryCalls file length reader cells base
  let h := packageHeader file.prefixBytes globals info
  let env : Statements.Environment := ⟨p, ScalarProcedures.LocalTable.empty, library⟩
  have live : (Completion.run (MainPhysical.expression file) calls file.prefixBytes globals info).globals.position ≠ 0 := by
    rw [completed]
    exact positive
  have header := OrdinarySource.header_source history.frame live
  have outside : h.inAction = false := OrdinarySource.header_outside (by omega)
  have earlier : CompletedFunctionWrites info := by
    intro id pos within kind
    rw [procedures id pos (by omega)] at kind
    contradiction
  obtain ⟨i, original, _⟩ := physical_library specified acceptedSpec specValid specTyped physical valid size
    history header outside (OrdinarySource.header_function_writes earlier) schemaValid prior noLocals started ordinary live
  rw [completed] at original
  have advance := (Completion.accepted_tables live).1
  rw [completed, count] at advance
  have slot : h.index - 1 < h.signature.info.routines.length := by
    have tables : CompletedTables info h.signature.info := readSignature_tables file.prefixBytes globals info
    rw [tables.lengths.2]
    change info.completed + 1 - 1 < _
    rw [Nat.add_one_sub_one]
    exact (Completion.accepted_arm live).1
  obtain ⟨direct, lock, _⟩ := original.metadata outside slot
  rw [advance] at direct lock
  obtain ⟨checks, inventory, fragment⟩ := original.checks_complete
  let body := i.body file decls h specified.seeds env out
  let f := computation info.stateSchema body checks
  obtain ⟨signature, kind⟩ := signed (text := file.prefixBytes) (globals := globals) count sig
  have masks : body.effects = ⟨[], []⟩ := by
    change (out.info.routineAt out.info.completed).effects out.info = _
    rw [advance, Routine.effects, reads, writes, ApplicationPackageSourceEffects.empty_cells]
  have empty : body.effects.cells = [] := by rw [masks]; rfl
  have callable : ProcedureCall.Callable env info.stateSchema :=
    ⟨ScalarProcedures.LocalTable.empty_valid, prior.typed, prior.localOn.footprints, prior.validProcedures⟩
  obtain ⟨external, silent⟩ := private_body original.source kind
  have agreement : Independent info.stateSchema body f :=
    independent checks schemaValid signature (original.source.sound prior.valid callable schemaValid)
      (original.source.writes prior.validProcedures) (original.source.localOn prior.valid callable schemaValid)
      (by rw [masks]) empty external silent
  refine ⟨f, rfl, ⟨?_, fragment⟩, completed, ordinary, advance, outside, prior,
    no_functions prior noLocals count procedures, i, original, inventory,
    direct.symm.trans callees, lock.symm.trans acquires, signature, empty, rfl, agreement⟩
  intro args typed
  obtain ⟨value, ran, fit, _⟩ := agreement args typed
  exact ⟨value, ran, fit⟩

end Silver.Packages.ProtectedObjects.ScalarWorkers.FunctionSource
