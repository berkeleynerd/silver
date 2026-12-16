module

public import Silver.ProtectedPhysicalUnitDomains
public import Silver.ScalarWorkerPackageUnitReader

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageUnit
open Compose Compose.Expressions Predicate Occurrence Occurrence.Mixed ExpressionFunctions PackageNative
open ConditionNative.Reached
open ApplicationUnits ApplicationAdmission ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageRoutineClosedFrames ApplicationPackageObjectRows ApplicationPackageFrameLayout
open ApplicationPackageInitializers ApplicationPackageNames ApplicationPackageExportRows
open ApplicationPackageSourceBridge (WrapperStorage)
open MainPhysical.Application Packages.ProtectedObjects
open ApplicationNative ApplicationPackageProcedure

private theorem completions_equal (actual model : BodyFrame.CompletionReader) (text : Source)
    (domain : ParserState → PackageBindings.Metadata → Prop)
    (compare : ∀ globals info, domain globals info → actual text globals info = model text globals info)
    (advance : ∀ globals info, domain globals info →
      globals.position < (model text globals info).globals.position →
      domain (model text globals info).globals (model text globals info).info)
    (count : Nat) {globals info} (prior : domain globals info) :
    BodyFrame.completeWith actual text count globals info =
      BodyFrame.completeWith model text count globals info := by
  induction count generalizing globals info with
  | zero => rfl
  | succ count ih =>
    simp only [BodyFrame.completeWith]
    rw [compare _ _ prior]
    split
    · rfl
    · rename_i advances
      exact ih (advance _ _ prior (Nat.lt_of_not_ge advances))

/-- The protected pass needs the completion domain only after the private
frame is installed. A direct caller can establish this at entry without
reading either enclosing package footer. All rejected results are retained. -/
theorem protected_equal {file : OriginalFile} (workers : PhysicalWorkers) {length reader cells}
    (storage : PackageCompletion.ObjectStorage) (base : OrdinaryCalls)
    (size : ValidText file.prefixBytes) {globals info}
    (compare : ∀ globals info, PackageCompletion.Prefix file globals info →
      PackageCompletion.completion workers file length reader cells storage base file.prefixBytes globals info =
        PackageReaders.completion file length reader cells base file.prefixBytes globals info)
    (reached : ∀ saved state, BodyFrame.Entry file.prefixBytes globals info saved state →
      PackageCompletion.Prefix file state saved) :
    BodyFrame.readBodyWith
        (PackageCompletion.completion workers file length reader cells storage base)
        file.prefixBytes globals info =
      BodyFrame.readBodyWith (PackageReaders.completion file length reader cells base)
        file.prefixBytes globals info := by
  unfold BodyFrame.readBodyWith
  cases entered : BodyFrame.enter file.prefixBytes globals info with
  | mk saved state =>
    cases state with
    | none => rfl
    | some state =>
      have domain := reached saved state (BodyFrame.enter_iff.mp entered)
      dsimp only
      rw [completions_equal _ _ _ _ compare
        (fun _ _ before moved => PackageCompletion.advance base size before moved) _ domain]

private theorem completion_writes {text globals info expression calls rows result}
    (history : BodyFrame.Completions (Completion.step expression calls) text globals info rows result)
    (prior : CompletedFunctionWrites info) (live : result.globals.position ≠ 0) :
    CompletedFunctionWrites result.info := by
  induction history with
  | done => exact prior
  | rejected => exact False.elim (live rfl)
  | next _ advanced _ ih =>
    exact ih (PackageCompletion.next_writes prior
      (Nat.ne_of_gt (Nat.zero_lt_of_lt advanced))) live

/-- The protected footer restores the original public bindings. Only a
successful intermediate body call is needed to enter the ordinary suffix. -/
private theorem protected_domain {file : OriginalFile} {length reader cells}
    (base : OrdinaryCalls) (size : ValidText file.prefixBytes) {globals info}
    (prior : Outer file globals info)
    (live : (BodyFrame.readBodyWith (PackageReaders.completion file length reader cells base)
      file.prefixBytes globals info).globals.position ≠ 0) :
    let out := BodyFrame.readBodyWith (PackageReaders.completion file length reader cells base)
      file.prefixBytes globals info
    PackageCompletion.Prefix file out.globals out.info ∧ PackageNoCalls.GlobalScope file.prefixBytes out.globals := by
  let step := Completion.step (MainPhysical.expression file)
    (PackageReaders.completionCalls file length reader cells base)
  let out := BodyFrame.readBody step file.prefixBytes globals info
  have body := BodyFrame.readBody_source (step := step) rfl live
  have native := body.domain (PackageReaders.completion_domain file length reader cells base size)
    size prior.reader prior.typed
  have states := body.states
  obtain ⟨saved, state, rows, ended, entry, history, positive, _, _, _, metadata, advanced, restored⟩ := body.source
  have empty : saved.completed = 0 := by rw [entry.name]; exact entry.empty
  have savedWrites : CompletedFunctionWrites saved := by
    intro i pos within
    rw [empty] at within
    omega
  have writes := completion_writes history savedWrites positive
  change PackageCompletion.Prefix file out.globals out.info ∧ PackageNoCalls.GlobalScope file.prefixBytes out.globals
  refine ⟨⟨native.1, native.2, ?_, ?_, states ▸ prior.declarations, states ▸ prior.bounds, ?_, ?_⟩, ?_⟩
  · rw [restored]
    exact ⟨prior.tables.dynamicFirst, prior.tables.names, prior.tables.arrayNames⟩
  · rw [states, restored]
    exact ⟨reframe prior.states.order rfl rfl (Nat.le_of_lt advanced),
      fun row member => Nat.lt_trans (prior.states.statesBefore row member) advanced, prior.states.scalarFields⟩
  · rw [restored]
    exact Nat.le_trans prior.first (Nat.le_of_lt advanced)
  · rw [metadata]
    exact writes
  · rw [restored]
    exact ⟨prior.scope.rows, prior.scope.strings, prior.scope.dynamic, prior.scope.arrays, prior.scope.elaborated⟩

attribute [local irreducible] BodyFrame.readBodyWith PackageCompletion.completion PackageReaders.completion
  PackageGlobals.read objectStep tokenAfter packageWord sparkPragmaAfter PackageBindings.sameName

/-- Exact loop equality retains all locals, including the partial metadata
written by a rejecting iteration. The domain is needed only while running. -/
private theorem while_equal (test : ApplicationNative.Locals → Bool) (actual model : ApplicationNative.Locals → Outcome)
    (domain : ApplicationNative.Locals → Prop)
    (step : ∀ locals, domain locals → actual locals = model locals ∧
      ((model locals).returned = false → domain (model locals).locals))
    (fuel : Nat) (locals : ApplicationNative.Locals) (known : domain locals) :
    whileLocals test (fun state => some (actual state)) fuel locals =
      whileLocals test (fun state => some (model state)) fuel locals ∧
    ∀ result, whileLocals test (fun state => some (model state)) fuel locals = some result →
      result.returned = false → domain result.locals := by
  induction fuel generalizing locals with
  | zero => exact ⟨rfl, by simp [whileLocals]⟩
  | succ fuel ih =>
    simp only [whileLocals]
    by_cases tested : test locals = true
    · simp only [tested, ↓reduceIte, Option.bind_some]
      have current := step locals known
      rw [current.1]
      by_cases returned : (model locals).returned = true
      · simp only [Outcome.bind, returned, ↓reduceIte]
        exact ⟨True.intro, fun result same stopped => by cases same; simp [returned] at stopped⟩
      · simp only [Outcome.bind, returned]
        exact ih _ (current.2 (Bool.eq_false_iff.mpr returned))
    · simp only [Bool.eq_false_iff.mpr tested, Bool.false_eq_true, ↓reduceIte]
      exact ⟨True.intro, fun result same _ => by cases same; exact known⟩

private theorem initialized_substitution (c : UnitCalls)
    (object : Source → ParserState → PackageBindings.Metadata → Bool → ObjectResult)
    (completion : BodyFrame.CompletionReader) (locals : ApplicationNative.Locals) :
    ApplicationPackageUnit.Native.initializedLocals {c with objectAt := object, completionAt := completion} locals =
      ApplicationPackageUnit.Native.initializedLocals c locals := by
  let a := {c with objectAt := object, completionAt := completion}
  have each : ∀ declaration ∈ ApplicationPackageUnit.Native.declarations, ∀ state,
      Declaration.eval (ApplicationPackageUnit.Native.modelFunctions a) state declaration =
        Declaration.eval (ApplicationPackageUnit.Native.modelFunctions c) state declaration := by
    intro declaration member state
    simp only [ApplicationPackageUnit.Native.declarations, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have fold (declarations : List (ApplicationNative.Declaration ApplicationPackageUnit.Native.Fn))
      (same : ∀ declaration ∈ declarations, ∀ state,
        Declaration.eval (ApplicationPackageUnit.Native.modelFunctions a) state declaration =
          Declaration.eval (ApplicationPackageUnit.Native.modelFunctions c) state declaration)
      (state : ApplicationNative.Locals) :
      declarations.foldl (Declaration.eval (ApplicationPackageUnit.Native.modelFunctions a)) state =
        declarations.foldl (Declaration.eval (ApplicationPackageUnit.Native.modelFunctions c)) state := by
    induction declarations generalizing state with
    | nil => rfl
    | cons declaration rest ih =>
      simp only [List.foldl_cons]
      rw [same declaration (List.mem_cons_self) state]
      exact ih (fun item member => same item (List.mem_cons_of_mem declaration member)) _
  exact fold _ each locals

private theorem shell_primitives (c : UnitCalls)
    (object : Source → ParserState → PackageBindings.Metadata → Bool → ObjectResult)
    (completion : BodyFrame.CompletionReader) :
    let a := {c with objectAt := object, completionAt := completion}
    ApplicationPackageUnit.Native.objectTest a = ApplicationPackageUnit.Native.objectTest c ∧
    ApplicationPackageUnit.Native.footerStep a = ApplicationPackageUnit.Native.footerStep c ∧
    ∀ locals, ApplicationPackageUnit.Native.prefixStep a (ApplicationPackageUnit.Native.initializedLocals a locals) =
      ApplicationPackageUnit.Native.prefixStep c (ApplicationPackageUnit.Native.initializedLocals c locals) := by
  refine ⟨rfl, rfl, ?_⟩
  intro locals
  have initialized := initialized_substitution c object completion locals
  have headerAt (state : ApplicationNative.Locals) : ApplicationPackageUnit.Native.prefixStep
      {c with objectAt := object, completionAt := completion} state =
      ApplicationPackageUnit.Native.prefixStep c state := rfl
  exact (congrArg (ApplicationPackageUnit.Native.prefixStep
    {c with objectAt := object, completionAt := completion}) initialized).trans (headerAt _)

private theorem primitive_substitution (a c : UnitCalls)
    (same : a = {c with objectAt := a.objectAt, completionAt := a.completionAt}) :
    ApplicationPackageUnit.Native.objectTest a = ApplicationPackageUnit.Native.objectTest c ∧
      ApplicationPackageUnit.Native.footerStep a = ApplicationPackageUnit.Native.footerStep c ∧
      ∀ state, ApplicationPackageUnit.Native.prefixStep a (ApplicationPackageUnit.Native.initializedLocals a state) =
        ApplicationPackageUnit.Native.prefixStep c (ApplicationPackageUnit.Native.initializedLocals c state) := by
  have primitive := shell_primitives c a.objectAt a.completionAt
  rw [← same] at primitive
  exact primitive

private theorem object_step_equal (a c : UnitCalls) (state : ApplicationNative.Locals)
    (read : a.objectAt (state .source "text") (state .state "globals") (state .metadata "info") false =
      c.objectAt (state .source "text") (state .state "globals") (state .metadata "info") false) :
    ApplicationPackageUnit.Native.objectStep a state = ApplicationPackageUnit.Native.objectStep c state := by
  dsimp only [ApplicationPackageUnit.Native.objectStep]
  rw [read]

private theorem routine_step_equal (a c : UnitCalls) (state : ApplicationNative.Locals)
    (read : a.completionAt (state .source "text") (state .state "globals") (state .metadata "info") =
      c.completionAt (state .source "text") (state .state "globals") (state .metadata "info")) :
    ApplicationPackageUnit.Native.routineStep a state = ApplicationPackageUnit.Native.routineStep c state := by
  dsimp only [ApplicationPackageUnit.Native.routineStep]
  rw [read]

private theorem object_running (c : UnitCalls) (state : ApplicationNative.Locals)
    (running : (ApplicationPackageUnit.Native.objectStep c state).returned = false) :
    let obj := c.objectAt (state .source "text") (state .state "globals") (state .metadata "info") false
    let next := (ApplicationPackageUnit.Native.objectStep c state).locals
    (state .metadata "info").states.length ≠ PackageBindings.maxStates ∧
      (state .state "globals").position < obj.frame.position ∧ obj.constantObject = false ∧
      next .source "text" = state .source "text" ∧ next .state "globals" = obj.frame ∧
      next .metadata "info" = grownMetadata (state .metadata "info") (stateDeclaration obj) := by
  dsimp only [ApplicationPackageUnit.Native.objectStep] at running ⊢
  split at running
  · contradiction
  · rename_i room
    rw [ite_eq_right room]
    split at running
    · contradiction
    · rename_i advanced
      rw [ite_eq_right advanced]
      refine ⟨room, Nat.lt_of_not_ge (not_or.mp advanced).1,
        Bool.eq_false_iff.mpr (not_or.mp advanced).2, ?_, ?_, ?_⟩ <;>
        simp [ApplicationNative.Locals.set]

private theorem routine_fields (c : UnitCalls) (state : ApplicationNative.Locals) :
    let out := c.completionAt (state .source "text") (state .state "globals") (state .metadata "info")
    let next := (ApplicationPackageUnit.Native.routineStep c state).locals
    next .source "text" = state .source "text" ∧ next .state "globals" = out.globals ∧
      next .metadata "info" = out.info := by
  exact ⟨rfl, rfl, rfl⟩

private theorem routine_running (c : UnitCalls) (state : ApplicationNative.Locals)
    (running : (ApplicationPackageUnit.Native.routineStep c state).returned = false) :
    (state .state "globals").position <
      (c.completionAt (state .source "text") (state .state "globals") (state .metadata "info")).globals.position := by
  simpa only [ApplicationPackageUnit.Native.routineStep, decide_eq_false_iff_not, Nat.not_le] using running

private theorem suffix_congr (a c : UnitCalls)
    (tests : ApplicationPackageUnit.Native.objectTest a = ApplicationPackageUnit.Native.objectTest c)
    (footer : ApplicationPackageUnit.Native.footerStep a = ApplicationPackageUnit.Native.footerStep c)
    (objects routines : ApplicationNative.Locals → Prop)
    (objectStep : ∀ state, objects state →
      ApplicationPackageUnit.Native.objectStep a state = ApplicationPackageUnit.Native.objectStep c state ∧
      ((ApplicationPackageUnit.Native.objectStep c state).returned = false →
        objects (ApplicationPackageUnit.Native.objectStep c state).locals))
    (routineStep : ∀ state, routines state →
      ApplicationPackageUnit.Native.routineStep a state = ApplicationPackageUnit.Native.routineStep c state ∧
      ((ApplicationPackageUnit.Native.routineStep c state).returned = false →
        routines (ApplicationPackageUnit.Native.routineStep c state).locals))
    (enter : ∀ state, objects state → routines state)
    (fuel : Nat) (locals : ApplicationNative.Locals) (known : objects locals) :
    Packages.ProtectedObjects.PackageUnit.continueUnit a fuel locals =
      Packages.ProtectedObjects.PackageUnit.continueUnit c fuel locals := by
  have first := while_equal (ApplicationPackageUnit.Native.objectTest c)
    (ApplicationPackageUnit.Native.objectStep a) (ApplicationPackageUnit.Native.objectStep c)
    objects objectStep fuel locals known
  have loop : ApplicationPackageUnit.Native.objectLoop a fuel locals =
      ApplicationPackageUnit.Native.objectLoop c fuel locals := by
    dsimp only [ApplicationPackageUnit.Native.objectLoop]
    rw [tests]
    exact first.1
  dsimp only [Packages.ProtectedObjects.PackageUnit.continueUnit]
  rw [loop, footer]
  cases objectsRead : ApplicationPackageUnit.Native.objectLoop c fuel locals with
  | none => rfl
  | some afterObjects =>
    simp only [Option.bind_some]
    by_cases stopped : afterObjects.returned = true
    · simp only [Outcome.bind, stopped, ↓reduceIte]
    · simp only [Outcome.bind, Bool.eq_false_iff.mpr stopped, Bool.false_eq_true, ↓reduceIte]
      have ready := enter _ (first.2 afterObjects objectsRead (Bool.eq_false_iff.mpr stopped))
      have second := while_equal ApplicationPackageUnit.Native.routineTest
        (ApplicationPackageUnit.Native.routineStep a) (ApplicationPackageUnit.Native.routineStep c)
        routines routineStep fuel afterObjects.locals ready
      change ApplicationPackageUnit.Native.routineLoop a fuel afterObjects.locals =
        ApplicationPackageUnit.Native.routineLoop c fuel afterObjects.locals ∧ _ at second
      rw [second.1]

private theorem suffix_callbacks (a c : UnitCalls) (text : Source)
    (domain : ParserState → PackageBindings.Metadata → Prop) (scope : ParserState → Prop)
    (tests : ApplicationPackageUnit.Native.objectTest a = ApplicationPackageUnit.Native.objectTest c)
    (footer : ApplicationPackageUnit.Native.footerStep a = ApplicationPackageUnit.Native.footerStep c)
    (objectEq : ∀ globals info, domain globals info → scope globals →
      a.objectAt text globals info false = c.objectAt text globals info false)
    (objectNext : ∀ globals info, domain globals info → scope globals →
      info.states.length ≠ PackageBindings.maxStates →
      globals.position < (c.objectAt text globals info false).frame.position →
      (c.objectAt text globals info false).constantObject = false →
      domain (c.objectAt text globals info false).frame
        (grownMetadata info (stateDeclaration (c.objectAt text globals info false))) ∧
        scope (c.objectAt text globals info false).frame)
    (routineEq : ∀ globals info, domain globals info →
      a.completionAt text globals info = c.completionAt text globals info)
    (routineNext : ∀ globals info, domain globals info →
      globals.position < (c.completionAt text globals info).globals.position →
      domain (c.completionAt text globals info).globals (c.completionAt text globals info).info)
    (fuel : Nat) (locals : ApplicationNative.Locals) (textAt : locals .source "text" = text)
    (known : domain (locals .state "globals") (locals .metadata "info"))
    (scopeReady : scope (locals .state "globals")) :
    Packages.ProtectedObjects.PackageUnit.continueUnit a fuel locals =
      Packages.ProtectedObjects.PackageUnit.continueUnit c fuel locals := by
  let regular := fun state : ApplicationNative.Locals => state .source "text" = text ∧
    domain (state .state "globals") (state .metadata "info")
  let objects := fun state : ApplicationNative.Locals => regular state ∧ scope (state .state "globals")
  apply suffix_congr a c tests footer objects regular ?_ ?_ (fun _ prior => prior.1)
    fuel locals ⟨⟨textAt, known⟩, scopeReady⟩
  · intro state prior
    have read : a.objectAt (state .source "text") (state .state "globals") (state .metadata "info") false =
        c.objectAt (state .source "text") (state .state "globals") (state .metadata "info") false := by
      rw [prior.1.1]
      exact objectEq _ _ prior.1.2 prior.2
    refine ⟨object_step_equal a c state read, ?_⟩
    intro running
    have fields := object_running c state running
    dsimp only at fields
    rw [prior.1.1] at fields
    have next := objectNext _ _ prior.1.2 prior.2 fields.1 fields.2.1 fields.2.2.1
    change (_ ∧ domain _ _) ∧ scope _
    rw [fields.2.2.2.1, fields.2.2.2.2.1, fields.2.2.2.2.2]
    exact ⟨⟨rfl, next.1⟩, next.2⟩
  · intro state prior
    have read : a.completionAt (state .source "text") (state .state "globals") (state .metadata "info") =
        c.completionAt (state .source "text") (state .state "globals") (state .metadata "info") := by
      rw [prior.1]
      exact routineEq _ _ prior.2
    refine ⟨routine_step_equal a c state read, ?_⟩
    intro running
    have moved := routine_running c state running
    have fields := routine_fields c state
    dsimp only at fields
    rw [prior.1] at moved fields
    have next := routineNext _ _ prior.2 moved
    change _ ∧ domain _ _
    rw [fields.1, fields.2.1, fields.2.2]
    exact ⟨rfl, next⟩

private theorem protected_step_equal (a c : UnitCalls) (state : ApplicationNative.Locals)
    (read : BodyFrame.readBodyWith a.completionAt (state .source "text")
        (state .state "globals") (state .metadata "info") =
      BodyFrame.readBodyWith c.completionAt (state .source "text")
        (state .state "globals") (state .metadata "info")) :
    Packages.ProtectedObjects.PackageUnit.protectedStep a state =
      Packages.ProtectedObjects.PackageUnit.protectedStep c state := by
  dsimp only [Packages.ProtectedObjects.PackageUnit.protectedStep,
    Packages.ProtectedObjects.PackageUnit.protectedResult]
  rw [read]

private theorem body_congr (a c : UnitCalls) (fuel : Nat) (locals : ApplicationNative.Locals)
    (headerEq : ApplicationPackageUnit.Native.prefixStep a (ApplicationPackageUnit.Native.initializedLocals a locals) =
      ApplicationPackageUnit.Native.prefixStep c (ApplicationPackageUnit.Native.initializedLocals c locals))
    (afterHeader : let header := ApplicationPackageUnit.Native.prefixStep c (ApplicationPackageUnit.Native.initializedLocals c locals)
      header.returned = false →
        Packages.ProtectedObjects.PackageUnit.protectedStep a header.locals =
          Packages.ProtectedObjects.PackageUnit.protectedStep c header.locals ∧
        ((Packages.ProtectedObjects.PackageUnit.protectedStep c header.locals).returned = false →
          Packages.ProtectedObjects.PackageUnit.continueUnit a fuel
              (Packages.ProtectedObjects.PackageUnit.protectedStep c header.locals).locals =
            Packages.ProtectedObjects.PackageUnit.continueUnit c fuel
              (Packages.ProtectedObjects.PackageUnit.protectedStep c header.locals).locals)) :
    ApplicationPackageUnit.Native.currentBody.eval (ApplicationPackageUnit.Native.modelFunctions a)
        (ApplicationPackageUnit.Native.modelProcedures a) fuel locals =
      ApplicationPackageUnit.Native.currentBody.eval (ApplicationPackageUnit.Native.modelFunctions c)
        (ApplicationPackageUnit.Native.modelProcedures c) fuel locals := by
  rw [Packages.ProtectedObjects.PackageUnit.body_equation, Packages.ProtectedObjects.PackageUnit.body_equation, headerEq]
  let header := ApplicationPackageUnit.Native.prefixStep c (ApplicationPackageUnit.Native.initializedLocals c locals)
  change (header.bind _).map _ = (header.bind _).map _
  cases running : header.returned with
  | true => simp only [Outcome.bind, running, ↓reduceIte]
  | false =>
    simp only [Outcome.bind, running, Bool.false_eq_true, ↓reduceIte]
    have stage := afterHeader running
    rw [stage.1]
    let next := Packages.ProtectedObjects.PackageUnit.protectedStep c header.locals
    change (next.bind _).map _ = (next.bind _).map _
    cases ready : next.returned with
    | true => simp only [Outcome.bind, ready, ↓reduceIte]
    | false =>
      simp only [Outcome.bind, ready, Bool.false_eq_true, ↓reduceIte]
      rw [stage.2 ready]

private theorem reader_substitution (reader : BooleanElaboration.Native.Reader)
    (object : Source → ParserState → PackageBindings.Metadata → Bool → ObjectResult)
    (actual model : BodyFrame.CompletionReader) :
    let a := {unitReaders reader actual with objectAt := object}
    let c := unitReaders reader model
    a = {c with objectAt := a.objectAt, completionAt := a.completionAt} := by
  rfl

private theorem calls_substitution {file : OriginalFile} (workers : PhysicalWorkers) (imports : Imports)
    (reader : BooleanElaboration.Native.Reader) (length : file.prefixBytes.length ≤ maxSourceLength)
    (storage : PackageCompletion.ObjectStorage) (admit : PackageGlobals.BooleanReader) :
    let a := calls workers imports reader file length storage admit
    let c := PackageReaders.unitCalls file length reader imports.cells imports.ordinary
    a = {c with objectAt := a.objectAt, completionAt := a.completionAt} := by
  exact reader_substitution reader
    (fun text state info _ => (PackageGlobals.read workers reader storage admit text state info).object)
    (PackageCompletion.completion workers file length reader imports.cells storage imports.ordinary)
    (PackageReaders.completion file length reader imports.cells imports.ordinary)

private theorem current_primitives {file : OriginalFile} (workers : PhysicalWorkers) (imports : Imports)
    (reader : BooleanElaboration.Native.Reader) (length : file.prefixBytes.length ≤ maxSourceLength)
    (storage : PackageCompletion.ObjectStorage) (admit : PackageGlobals.BooleanReader) :
    let a := calls workers imports reader file length storage admit
    let c := PackageReaders.unitCalls file length reader imports.cells imports.ordinary
    ApplicationPackageUnit.Native.objectTest a = ApplicationPackageUnit.Native.objectTest c ∧
      ApplicationPackageUnit.Native.footerStep a = ApplicationPackageUnit.Native.footerStep c ∧
      ∀ state, ApplicationPackageUnit.Native.prefixStep a (ApplicationPackageUnit.Native.initializedLocals a state) =
        ApplicationPackageUnit.Native.prefixStep c (ApplicationPackageUnit.Native.initializedLocals c state) := by
  exact primitive_substitution (calls workers imports reader file length storage admit)
    (PackageReaders.unitCalls file length reader imports.cells imports.ordinary)
    (calls_substitution workers imports reader length storage admit)

private theorem current_object {file : OriginalFile} (workers : PhysicalWorkers) (imports : Imports)
    (reader : BooleanElaboration.Native.Reader) (length : file.prefixBytes.length ≤ maxSourceLength)
    (storage : PackageCompletion.ObjectStorage) (admit : PackageGlobals.BooleanReader)
    (object : ∀ state, ReaderFrame file.prefixBytes state → PackageNoCalls.GlobalScope file.prefixBytes state →
      file.first ≤ state.position → ∀ info,
        PackageGlobals.read workers reader storage admit file.prefixBytes state info =
          ⟨objectStep (modelObjectCalls reader) file.prefixBytes state info false, PackageBindings.emptyStateSet⟩)
    (globals : ParserState) (info : PackageBindings.Metadata)
    (prior : PackageCompletion.Prefix file globals info) (scope : PackageNoCalls.GlobalScope file.prefixBytes globals) :
    (calls workers imports reader file length storage admit).objectAt file.prefixBytes globals info false =
      (PackageReaders.unitCalls file length reader imports.cells imports.ordinary).objectAt file.prefixBytes globals info false := by
  exact congrArg PackageObjectNative.Result.object (object globals prior.reader scope prior.first info)

private theorem current_object_next {file : OriginalFile} (imports : Imports)
    (reader : BooleanElaboration.Native.Reader) (length : file.prefixBytes.length ≤ maxSourceLength)
    (size : ValidText file.prefixBytes) (globals : ParserState) (info : PackageBindings.Metadata)
    (prior : PackageCompletion.Prefix file globals info) (scope : PackageNoCalls.GlobalScope file.prefixBytes globals)
    (capacity : info.states.length ≠ PackageBindings.maxStates) :
    let obj := (PackageReaders.unitCalls file length reader imports.cells imports.ordinary).objectAt file.prefixBytes globals info false
    globals.position < obj.frame.position → obj.constantObject = false →
      PackageCompletion.Prefix file obj.frame (grownMetadata info (stateDeclaration obj)) ∧
        PackageNoCalls.GlobalScope file.prefixBytes obj.frame := by
  dsimp only
  intro moved writable
  exact ⟨PackageCompletion.object_prefix reader size prior capacity moved writable,
    scope.object (reader := reader) rfl (Nat.ne_of_gt (Nat.zero_lt_of_lt moved))⟩

private theorem current_routine_next {file : OriginalFile} (imports : Imports)
    (reader : BooleanElaboration.Native.Reader) (length : file.prefixBytes.length ≤ maxSourceLength)
    (size : ValidText file.prefixBytes) (globals : ParserState) (info : PackageBindings.Metadata)
    (prior : PackageCompletion.Prefix file globals info) :
    let out := (PackageReaders.unitCalls file length reader imports.cells imports.ordinary).completionAt file.prefixBytes globals info
    globals.position < out.globals.position → PackageCompletion.Prefix file out.globals out.info := by
  dsimp only
  intro moved
  exact PackageCompletion.advance (length := length) (reader := reader) (cells := imports.cells)
    imports.ordinary size prior moved

private theorem suffix_equal {file : OriginalFile} (workers : PhysicalWorkers) (imports : Imports)
    (reader : BooleanElaboration.Native.Reader) (length : file.prefixBytes.length ≤ maxSourceLength)
    (storage : PackageCompletion.ObjectStorage) (admit : PackageGlobals.BooleanReader)
    (size : ValidText file.prefixBytes)
    (compare : ∀ globals info, PackageCompletion.Prefix file globals info →
      PackageCompletion.completion workers file length reader imports.cells storage imports.ordinary file.prefixBytes globals info =
        PackageReaders.completion file length reader imports.cells imports.ordinary file.prefixBytes globals info)
    (object : ∀ state, ReaderFrame file.prefixBytes state → PackageNoCalls.GlobalScope file.prefixBytes state →
      file.first ≤ state.position → ∀ info,
        PackageGlobals.read workers reader storage admit file.prefixBytes state info =
          ⟨objectStep (modelObjectCalls reader) file.prefixBytes state info false, PackageBindings.emptyStateSet⟩)
    (fuel : Nat) (locals : ApplicationNative.Locals) (textAt : locals .source "text" = file.prefixBytes)
    (prior : PackageCompletion.Prefix file (locals .state "globals") (locals .metadata "info"))
    (scope : PackageNoCalls.GlobalScope file.prefixBytes (locals .state "globals")) :
    let a := calls workers imports reader file length storage admit
    let c := PackageReaders.unitCalls file length reader imports.cells imports.ordinary
    Packages.ProtectedObjects.PackageUnit.continueUnit a fuel locals =
      Packages.ProtectedObjects.PackageUnit.continueUnit c fuel locals := by
  let a := calls workers imports reader file length storage admit
  let c := PackageReaders.unitCalls file length reader imports.cells imports.ordinary
  have primitive := current_primitives workers imports reader length storage admit
  exact suffix_callbacks a c file.prefixBytes (PackageCompletion.Prefix file)
    (PackageNoCalls.GlobalScope file.prefixBytes) primitive.1 primitive.2.1
    (current_object workers imports reader length storage admit object)
    (current_object_next imports reader length size) compare
    (current_routine_next imports reader length size) fuel locals textAt prior scope

/-- Compare the actual current native procedure on its supplied backing with
the reference current unit. Both rejected metadata and accepted results agree;
only the preceding specification and its native export-state guard are assumed. -/
theorem equal_of_completions (workers : PhysicalWorkers) (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    (sources : Bundle) (valid : sources.Valid) (storage : WrapperStorage) (backing : PackageCompletion.ObjectStorage)
    {spec : ApplicationAdmission.SpecificationResult}
    (specified : Specification.readPackage reader (sources.prefix .packageSpecification) {units := sources.units} = spec)
    (accepted : spec.exports.position ≠ 0)
    (guard : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) spec.exports = true)
    (admit : PackageGlobals.BooleanReader)
    (compare : ∀ globals info, PackageCompletion.Prefix (.packed sources .packageBody) globals info →
      PackageCompletion.completion workers (.packed sources .packageBody) (bodyLength valid.1) reader
          imports.cells backing imports.ordinary (sources.prefix .packageBody) globals info =
        PackageReaders.completion (.packed sources .packageBody) (bodyLength valid.1) reader
          imports.cells imports.ordinary (sources.prefix .packageBody) globals info)
    (object : ∀ state, ReaderFrame (sources.prefix .packageBody) state →
      PackageNoCalls.GlobalScope (sources.prefix .packageBody) state →
      (sources.units .packageBody).first ≤ state.position → ∀ info,
        PackageGlobals.read workers reader backing admit (sources.prefix .packageBody) state info =
          ⟨objectStep (modelObjectCalls reader) (sources.prefix .packageBody) state info false, PackageBindings.emptyStateSet⟩) :
    read workers imports reader sources valid.1 storage backing
        (sources.prefix .packageBody) spec.exports spec.info admit =
      PackageReaders.readUnit (.packed sources .packageBody) (bodyLength valid.1) reader imports.cells
        imports.ordinary storage.unit (sources.prefix .packageBody) spec.exports spec.info := by
  let file := OriginalFile.packed sources .packageBody
  let len := bodyLength valid.1
  let a := calls workers imports reader file len backing admit
  let c := PackageReaders.unitCalls file len reader imports.cells imports.ordinary
  let locals := unitLocals storage.unit file.prefixBytes spec.exports spec.info
  let header := ApplicationPackageUnit.Native.prefixStep c (ApplicationPackageUnit.Native.initializedLocals c locals)
  have primitive := current_primitives workers imports reader len backing admit
  have same : ApplicationPackageUnit.Native.currentBody.eval (ApplicationPackageUnit.Native.modelFunctions a)
        (ApplicationPackageUnit.Native.modelProcedures a) (file.prefixBytes.length + 2) locals =
      ApplicationPackageUnit.Native.currentBody.eval (ApplicationPackageUnit.Native.modelFunctions c)
        (ApplicationPackageUnit.Native.modelProcedures c) (file.prefixBytes.length + 2) locals := by
    apply body_congr a c _ locals (primitive.2.2 locals)
    dsimp only
    intro running
    have started := ApplicationPackageUnit.Native.startUnit_simulation c locals
    change startUnit c (locals .source "text") (locals .state "exports") (locals .metadata "info") =
      (if header.returned then _ else .continued (ApplicationPackageUnit.Native.stateAt header.locals .objects)) at started
    rw [running] at started
    have entered : startUnit (unitReaders reader (PackageReaders.completion file len reader imports.cells imports.ordinary))
        (sources.prefix .packageBody) spec.exports spec.info =
        .continued (ApplicationPackageUnit.Native.stateAt header.locals .objects) := started
    have prior := initial _ valid specified accepted guard entered
    change Outer file (header.locals .state "globals") (header.locals .metadata "info") at prior
    have textAt : header.locals .source "text" = file.prefixBytes :=
      (ApplicationPackageUnit.Native.prefixStep_stable c (ApplicationPackageUnit.Native.initializedLocals c locals)).1.trans
        (ApplicationPackageUnit.Native.initializedLocals_fields c locals).1
    refine ⟨protected_step_equal a c header.locals ?_, ?_⟩
    · rw [textAt]
      exact protected_equal (file := file) workers backing imports.ordinary
        (specification_prefix_valid sources valid .packageBody) compare
        (fun _ _ entry => inner (specification_prefix_valid sources valid .packageBody) prior entry)
    · intro runningNext
      let next := Packages.ProtectedObjects.PackageUnit.protectedStep c header.locals
      have ready : next.locals .source "text" = file.prefixBytes ∧
          PackageCompletion.Prefix file (next.locals .state "globals") (next.locals .metadata "info") ∧
          PackageNoCalls.GlobalScope file.prefixBytes (next.locals .state "globals") := by
        change next.returned = false at runningNext
        dsimp only [next, Packages.ProtectedObjects.PackageUnit.protectedStep,
          Packages.ProtectedObjects.PackageUnit.protectedResult] at runningNext ⊢
        split at runningNext
        · rename_i declared
          rw [ite_eq_left declared]
          have live : (BodyFrame.readBodyWith (PackageReaders.completion file len reader imports.cells imports.ordinary)
              file.prefixBytes (header.locals .state "globals") (header.locals .metadata "info")).globals.position ≠ 0 := by
            simpa only [c, PackageReaders.unitCalls, unitReaders, textAt, decide_eq_false_iff_not] using runningNext
          have domain := protected_domain (file := file) imports.ordinary
            (specification_prefix_valid sources valid .packageBody) prior live
          simpa [Packages.ProtectedObjects.PackageUnit.afterProtected, ApplicationNative.Locals.set,
            c, PackageReaders.unitCalls, unitReaders, textAt] using And.intro textAt domain
        · rename_i absent
          rw [ite_eq_right absent]
          exact ⟨textAt, prior.toPrefix, prior.scope⟩
      exact suffix_equal workers imports reader len backing admit
        (specification_prefix_valid sources valid .packageBody) compare object _ next.locals ready.1 ready.2.1 ready.2.2
  let observe := fun result : Option ApplicationNative.Locals =>
    (result.map ApplicationPackageUnit.Native.observed).getD ⟨spec.info, false⟩
  exact congrArg observe same

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageUnit
end
