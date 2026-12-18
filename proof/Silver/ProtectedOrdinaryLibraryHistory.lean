module

public import Silver.ProtectedOrdinaryLibrary
public import Silver.ProtectedOrdinaryExpressionNative
public import Silver.ApplicationPackageRoutineHistory

@[expose] public section

namespace Silver.Packages.ProtectedObjects.OrdinaryRuntime
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageInitializers ApplicationPackageFrameLayout
open ApplicationPackageRoutineSources
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open Initializers

/-- Retain the selected expression source and its exact extension of both
callable tables. The expression-only dispatcher equation is used only after
the actual Current reader has accepted that branch. -/
private theorem expression_library {file : OriginalFile} {globals : ParserState} {info : Metadata}
    {reader : BooleanElaboration.Native.Reader} {specText : Silver.Source}
    {specInfo : Metadata} {specResult : SpecificationResult}
    (specified : Specification.ExportSource reader specText specInfo specResult)
    (acceptedSpec : specResult.exports.position ≠ 0)
    (specValid : ValidText specText) (specTyped : specInfo.Typed)
    (original : file.Valid) (valid : ValidText file.prefixBytes)
    (history : ActionSource.RoutineSources specText specResult.exports.scalarNames file.prefixBytes globals info)
    (schemaValid : info.stateSchema.Valid) {p : Prefix} {library : RoutineLibrary}
    (before : PrefixFacts info p library) (noLocals : p.locals = [])
    (calls : Completion.Calls) (started : file.first ≤ globals.position)
    (chosen : selected file.prefixBytes (packageHeader file.prefixBytes globals info))
    (present : (Completion.run (MainPhysical.expression file) calls file.prefixBytes globals info).globals.position ≠ 0) :
    let out := Completion.run (MainPhysical.expression file) calls file.prefixBytes globals info
    let h := packageHeader file.prefixBytes globals info
    let readers := h.sourceReaders file p valid (packageHeader_frame valid history.reader history.typed)
    ∃ body start close, readPackage file (fun _ _ => readers) globals info p = some body ∧
      BodyAt readers (callerAt h.context) h.frame.position body start close ∧
      out = h.finish globals body.after (h.bodyReads body) ∧
      (∀ check ∈ body.result.checks (callerAt h.context) (p.bodies (initialState h.signature.info.stateSchema))
        (initialFlow h.context) h.item.resultDomain, check.InFragment) ∧
      let f := h.function file p body (routineInputs h.signature.info h.item)
        (specified.seeds.map ConstantSeed.initializer)
      let next := f.extend info.stateSchema library
      f.signature.Valid ∧ PrefixFacts out.info (p.appendRoutine (some f)) next ∧
      ∀ frame, info.stateSchema.Fits frame → ∀ values, ArgumentsFit f.signature.formals values →
        let result := next.environment.functions (library.environment.signatures.length + 1) frame values
        f.run frame values = some result ∧ f.signature.result.Contains result := by
  have accepted := Completion.accepted_arm present
  have eligible : (packageHeader file.prefixBytes globals info).Eligible file.prefixBytes info :=
    ⟨accepted.1, accepted.2.1, accepted.2.2.1, accepted.2.2.2.1, chosen⟩
  have selectedOnly := Completion.expression_dispatch (expression := MainPhysical.expression file)
    (calls := calls) eligible (Completion.selected_outside chosen present)
  have equality := selectedOnly.trans
    ((run_dispatch (MainPhysical.expression file) calls.ordinary file.prefixBytes globals info).symm.trans
      (expression_run before noLocals valid history.reader history.typed calls.ordinary eligible))
  rw [equality] at present ⊢
  have matched := matched_of_native calls.ordinary original valid history.reader history.typed started chosen present
  exact OrdinarySource.matched_expression_library specified acceptedSpec specValid specTyped
    original valid history schemaValid before started matched

/-- The source body fixes both successor environments at one actual Current
completion. Expression rows retain their parsed result and check inventory;
block rows retain every Current stage and their full invocation semantics. -/
structure LibraryRow (workers : ConditionNative.Reached.PhysicalWorkers) (file : OriginalFile)
    (calls : Completion.Calls) (declarationCalls : OrdinaryCalls) (specText : Silver.Source)
    (specResult : SpecificationResult) (seeds : List ConstantSeed) (row : RoutineRead)
    (p : Prefix) (library : RoutineLibrary) (next : Prefix) (nextLibrary : RoutineLibrary) : Prop where
  completed : Completion.run (MainPhysical.expression file) calls file.prefixBytes
    row.before.globals row.before.info = row.result
  outside : (packageHeader file.prefixBytes row.before.globals row.before.info).inAction = false
  source :
    let globals := row.before.globals
    let info := row.before.info
    let h := packageHeader file.prefixBytes globals info
    if selected file.prefixBytes h then
      ∃ (valid : ValidText file.prefixBytes) (frame : ReaderFrame file.prefixBytes h.frame)
          (body : CheckedBody) (start close : Nat),
        let readers := h.sourceReaders file p valid frame
        readPackage file (fun _ _ => readers) globals info p = some body ∧
        BodyAt readers (callerAt h.context) h.frame.position body start close ∧
        row.result = h.finish globals body.after (h.bodyReads body) ∧
        (∀ check ∈ body.result.checks (callerAt h.context) (p.bodies (initialState h.signature.info.stateSchema))
          (initialFlow h.context) h.item.resultDomain, check.InFragment) ∧
        let f := h.function file p body (routineInputs h.signature.info h.item) (seeds.map ConstantSeed.initializer)
        f.signature.Valid ∧ next = p.appendRoutine (some f) ∧ nextLibrary = f.extend info.stateSchema library ∧
        ∀ captured, info.stateSchema.Fits captured → ∀ values, ArgumentsFit f.signature.formals values →
          let value := nextLibrary.environment.functions (library.environment.signatures.length + 1) captured values
          f.run captured values = some value ∧ f.signature.result.Contains value
    else
      let env : Statements.Environment := ⟨p, ScalarProcedures.LocalTable.empty, library⟩
      ∃ i : Installation,
        i.Original workers file calls declarationCalls globals info specText specResult seeds env row.result ∧
        let body := i.body file declarationCalls h seeds env row.result
        let successor := body.extend info.stateSchema library
        next = p.appendRoutine (ordinarySlot successor row.result.info row.result.info.completed) ∧
        nextLibrary = successor ∧
        ∀ world, world.Fits → ∀ captured, info.stateSchema.Fits captured →
          ∀ args, ArgumentsFit body.signature.inputTypes args →
          body.run world captured args = some (body.total info.stateSchema world captured args)
  prior : PrefixFacts row.before.info p library
  noLocals : p.locals = []

/-- Every later source row uses exactly the prefix and shared library
installed by its predecessor, including routines never called from Main. -/
inductive LibraryHistory (workers : ConditionNative.Reached.PhysicalWorkers) (file : OriginalFile)
    (calls : Completion.Calls) (declarationCalls : OrdinaryCalls) (specText : Silver.Source)
    (specResult : SpecificationResult) (seeds : List ConstantSeed) :
    Prefix → RoutineLibrary → List RoutineRead → Prefix → RoutineLibrary → Prop
  | nil (p library) : LibraryHistory workers file calls declarationCalls specText specResult seeds p library [] p library
  | cons {p library row rows next nextLibrary finalP finalLibrary}
      (source : LibraryRow workers file calls declarationCalls specText specResult seeds row p library next nextLibrary)
      (later : LibraryHistory workers file calls declarationCalls specText specResult seeds
        next nextLibrary rows finalP finalLibrary) :
      LibraryHistory workers file calls declarationCalls specText specResult seeds p library (row :: rows) finalP finalLibrary

/-- Fold the actual Current completion history through the expression and
block source constructors. Only the already-built incoming prefix is supplied;
every following semantic prefix and source installation is constructed here. -/
theorem completion_library {file : OriginalFile} {length reader cells base} {unitCalls : UnitCalls}
    {before rows result} {specText : Silver.Source} {specInfo : Metadata} {specResult : SpecificationResult}
    (specified : Specification.ExportSource reader specText specInfo specResult)
    (acceptedSpec : specResult.exports.position ≠ 0)
    (specValid : ValidText specText) (specTyped : specInfo.Typed)
    (physical : ConditionNative.Reached.PhysicalLibrary) (valid : file.Valid) (size : ValidText file.prefixBytes)
    (history : RoutineHistory
      {unitCalls with completionAt := Completion.run (MainPhysical.expression file) (PackageReaders.completionCalls file length reader cells base)}
      file.prefixBytes before rows result)
    (sources : ∀ row ∈ rows, ActionSource.RoutineSources specText specResult.exports.scalarNames
      file.prefixBytes row.before.globals row.before.info)
    (headers : ∀ row ∈ rows, ActionSource.HeaderSource file.prefixBytes row.before.globals row.before.info)
    (outside : ∀ row ∈ rows, (packageHeader file.prefixBytes row.before.globals row.before.info).inAction = false)
    (writes : ∀ row ∈ rows,
      CompletedFunctionWrites (packageHeader file.prefixBytes row.before.globals row.before.info).signature.info)
    (starts : ∀ row ∈ rows, file.first ≤ row.before.globals.position)
    (schemaValid : before.info.stateSchema.Valid) {p : Prefix} {library : RoutineLibrary}
    (prior : PrefixFacts before.info p library) (noLocals : p.locals = []) :
    ∃ finalP finalLibrary,
      LibraryHistory physical.toPhysicalWorkers file (PackageReaders.completionCalls file length reader cells base)
        (PackageBody.ordinaryCalls file length reader cells base) specText specResult specified.seeds
        p library rows finalP finalLibrary ∧
      PrefixFacts result.info finalP finalLibrary ∧ finalP.locals = [] := by
  induction history generalizing p library with
  | finished phase allRead footer =>
    dsimp only [unitStep] at footer
    cases footer
    exact ⟨p, library, .nil p library, prior, noLocals⟩
  | @added row later result phase pending parsed advanced rest ih =>
    let calls := PackageReaders.completionCalls file length reader cells base
    let declarationCalls := PackageBody.ordinaryCalls file length reader cells base
    let h := packageHeader file.prefixBytes row.before.globals row.before.info
    change Completion.run (MainPhysical.expression file) calls file.prefixBytes
      row.before.globals row.before.info = row.result at parsed
    have live : (Completion.run (MainPhysical.expression file) calls file.prefixBytes
        row.before.globals row.before.info).globals.position ≠ 0 := by
      rw [parsed]
      exact Nat.ne_of_gt (Nat.zero_lt_of_lt advanced)
    have states := (Completion.accepted_tables live).2.2.1
    rw [parsed] at states
    have nextSchema : row.after.info.stateSchema.Valid := by
      change row.result.info.stateSchema.Valid
      rw [state_schema_equal states]
      exact schemaValid
    by_cases chosen : selected file.prefixBytes h
    · obtain ⟨body, start, close, read, spelling, finished, fragment, signature, ready, reached⟩ :=
        expression_library specified acceptedSpec specValid specTyped valid size
          (sources row List.mem_cons_self) schemaValid prior noLocals calls (starts row List.mem_cons_self) chosen live
      rw [parsed] at finished ready
      let f := h.function file p body (routineInputs h.signature.info h.item)
        (specified.seeds.map ConstantSeed.initializer)
      have empty : (p.appendRoutine (some f)).locals = [] := noLocals
      obtain ⟨finalP, finalLibrary, tail, facts, localEnd⟩ := ih
        (fun row member => sources row (List.mem_cons_of_mem _ member))
        (fun row member => headers row (List.mem_cons_of_mem _ member))
        (fun row member => outside row (List.mem_cons_of_mem _ member))
        (fun row member => writes row (List.mem_cons_of_mem _ member))
        (fun row member => starts row (List.mem_cons_of_mem _ member)) nextSchema ready empty
      have step : LibraryRow physical.toPhysicalWorkers file calls declarationCalls specText specResult specified.seeds
          row p library (p.appendRoutine (some f)) (f.extend row.before.info.stateSchema library) := by
        refine ⟨parsed, outside row List.mem_cons_self, ?_, prior, noLocals⟩
        dsimp only
        rw [ite_eq_left chosen]
        exact ⟨size, packageHeader_frame size (sources row List.mem_cons_self).reader
          (sources row List.mem_cons_self).typed, body, start, close, read, spelling, finished,
          fragment, signature, rfl, rfl, reached⟩
      exact ⟨finalP, finalLibrary, .cons step tail, facts, localEnd⟩
    · obtain ⟨i, original, ready, _, reached⟩ := physical_library
        (.package specified) acceptedSpec specValid specTyped physical valid size
        (sources row List.mem_cons_self) (headers row List.mem_cons_self)
        (outside row List.mem_cons_self) (writes row List.mem_cons_self) schemaValid prior noLocals
        (starts row List.mem_cons_self) chosen live
      rw [parsed] at original ready reached
      let body := i.body file declarationCalls h specified.seeds
        ⟨p, ScalarProcedures.LocalTable.empty, library⟩ row.result
      let nextLibrary := body.extend row.before.info.stateSchema library
      let next := p.appendRoutine (ordinarySlot nextLibrary row.result.info row.result.info.completed)
      have empty : next.locals = [] := noLocals
      obtain ⟨finalP, finalLibrary, tail, facts, localEnd⟩ := ih
        (fun row member => sources row (List.mem_cons_of_mem _ member))
        (fun row member => headers row (List.mem_cons_of_mem _ member))
        (fun row member => outside row (List.mem_cons_of_mem _ member))
        (fun row member => writes row (List.mem_cons_of_mem _ member))
        (fun row member => starts row (List.mem_cons_of_mem _ member)) nextSchema ready empty
      have step : LibraryRow physical.toPhysicalWorkers file calls declarationCalls specText specResult specified.seeds
          row p library next nextLibrary := by
        refine ⟨parsed, outside row List.mem_cons_self, ?_, prior, noLocals⟩
        dsimp only
        rw [ite_eq_right chosen]
        exact ⟨i, original, rfl, rfl, reached⟩
      exact ⟨finalP, finalLibrary, .cons step tail, facts, localEnd⟩

end Silver.Packages.ProtectedObjects.OrdinaryRuntime
