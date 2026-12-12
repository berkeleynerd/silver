module

public import Silver.ScalarWorkerStaticBounds
public import Silver.ApplicationPackageDeclarationDomains
public import Silver.ApplicationPackageProcedureStorage
public import Silver.ProtectedPackageSpecificationMeaning

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageSpecification
open Compose Occurrence Occurrence.Mixed ConditionNative.Reached ApplicationPackageDeclarations
open Compose.Expressions (ValidText)
open ApplicationPackageSourceBridge ApplicationPackageSourceBridge.InterpretedSource
open ApplicationNative ApplicationPackageDeclarations.Control ApplicationPackageDeclarations.SpecificationNative
open Packages.ProtectedObjects

set_option backward.dsimp.instances true
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

abbrev ObjectReader := Source → ParserState → PackageBindings.Metadata → ObjectResult

def calls (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader) (object : ObjectReader) : SpecificationCalls :=
  {modelSpecificationCalls reader with subtype := StaticHeaders.subtype w, object := fun text frame info _ => object text frame info}

/-- Execute the Current package tree, retaining the physical ordinary workers
and all supplied scratch/backing stores. Its protected in-out call is the
Current declaration reader, as in the package tree's procedure dictionary. -/
def read (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader) (object : ObjectReader) (storage : WrapperStorage)
    (text : Source) (info : PackageBindings.Metadata) : ApplicationAdmission.SpecificationResult :=
  returnedValue (fun result => Specification.Native.packageBody.Exec (functions (calls w reader object))
    (Specification.Native.modelProcedures reader storage.procedures) storage.specificationBacking
    (inputLocals storage.specification text info)
    (fun after => result = projectResult after)) ⟨info, invalidState⟩

private def actualStep (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader) (object : ObjectReader)
    (text : Source) (state : SpecificationState) : SpecificationStep :=
  if tokenAfter text state.exports.position (.word "end") ≠ 0 then .ready state
  else if ApplicationPackageNames.packageWord text state.exports.position "protected" ≠ 0 then
    Specification.protectedItem reader text state
  else if state.info.protectedObject ≠ {} ∧ tokenAfter text state.exports.position (.word "function") = 0 ∧
      tokenAfter text state.exports.position (.word "procedure") = 0 then .returned (rejectedSpecification state.info)
  else specificationStep (calls w reader object) text state

attribute [local irreducible] objectStep tokenAfter readSignature subtypeDeclarationAt StaticHeaders.subtype

private theorem ordinary_step (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader) (object : ObjectReader)
    (text : Source) (state : SpecificationState)
    (bounds : StaticHeaders.subtype w text state.exports false = subtypeDeclarationAt text state.exports false)
    (same : object text state.exports state.info = objectStep (modelObjectCalls reader) text state.exports state.info false) :
    specificationStep (calls w reader object) text state = specificationStep (modelSpecificationCalls reader) text state := by
  let original := modelSpecificationCalls reader
  have objectStepEq : specificationObject (calls w reader object) text state = specificationObject original text state :=
    congrArg (fun out => specificationObject {original with object := fun _ _ _ _ => out} text state) same
  have subtypeStepEq : specificationSubtype (calls w reader object) text state = specificationSubtype original text state := by
    unfold specificationSubtype
    rw [show (calls w reader object).subtype text state.exports false = original.subtype text state.exports false from bounds]
    rfl
  let selected (sub objectStep : SpecificationStep) : SpecificationStep :=
    if tokenAfter text state.exports.position (.word "end") ≠ 0 then .ready state else
    if tokenAfter text state.exports.position (.word "function") ≠ 0 ∨
        tokenAfter text state.exports.position (.word "procedure") ≠ 0 then specificationRoutine original text state
    else if state.info.exports.length = PackageBindings.maxExports then .returned (rejectedSpecification state.info)
    else if tokenAfter text state.exports.position (.word "subtype") ≠ 0 then sub
    else objectStep
  change selected (specificationSubtype (calls w reader object) text state) (specificationObject (calls w reader object) text state) =
    selected (specificationSubtype original text state) (specificationObject original text state)
  rw [subtypeStepEq, objectStepEq]

private theorem step_equal (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader) (object : ObjectReader)
    (text : Source) (state : SpecificationState)
    (bounds : StaticHeaders.subtype w text state.exports false = subtypeDeclarationAt text state.exports false)
    (same : object text state.exports state.info = objectStep (modelObjectCalls reader) text state.exports state.info false) :
    actualStep w reader object text state = Specification.packageStep reader text state := by
  unfold actualStep Specification.packageStep
  rw [ordinary_step w reader object text state bounds same]

private def entered (locals : Locals) (result : SpecificationResult) : Locals :=
  (locals.set .state "exports" result.exports).set .metadata "info" result.info

private theorem apply_protected (calls : SpecificationCalls) (procedures : ApplicationPackageProcedure.ProcedureCalls)
    (backing : Backing) (locals : Locals) (next returned exited : Locals → α) :
    Specification.Native.protectedBranch.eval (functions calls) procedures backing locals next returned exited =
    let result := procedures.protectedSpec (locals .source "text") (locals .state "exports") (locals .metadata "info")
    let store := entered locals result
    if result.exports.position = 0 then returned store else next store := by
  unfold Specification.Native.protectedBranch
  spec_values
  spec_lookups
  simp only [entered, decide_eq_true_eq]

attribute [local irreducible] Statement.eval

private theorem protected_observation (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader) (object : ObjectReader)
    (other : ApplicationPackageProcedure.ProcedureCalls) (backing : Backing) (locals : Locals)
    (next : Source → SpecificationState → α) (returned : SpecificationResult → α)
    (exited : Source → SpecificationState → α) :
    Specification.Native.protectedBranch.eval (functions (calls w reader object))
      (Specification.Native.modelProcedures reader other) backing (savedBefore locals)
      (fun store => progressCheck.eval (functions (calls w reader object))
        (Specification.Native.modelProcedures reader other) backing store
        (fun s => next (s .source "text") (projectState s))
        (fun s => returned (projectResult s)) (fun s => exited (s .source "text") (projectState s)))
      (fun s => returned (projectResult s)) (fun s => exited (s .source "text") (projectState s)) =
    observeStep (locals .source "text") next returned exited
      (Specification.protectedItem reader (locals .source "text") (projectState locals)) := by
  rw [apply_protected]
  simp only [Specification.Native.modelProcedures, savedBefore, entered, Locals.set, reduceCtorEq, ↓reduceDIte,
    Specification.protectedItem]
  dsimp only [projectState]
  by_cases bad : (Specification.read reader (locals .source "text") (locals .state "exports")
      (locals .metadata "info")).exports.position = 0
  · simp only [bad, ↓reduceIte, observeStep]
    rfl
  · simp only [bad, ↓reduceIte]
    exact (progress_observation (calls w reader object) (Specification.Native.modelProcedures reader other)
      backing _ next returned exited).trans rfl

private theorem iteration_observation (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader) (object : ObjectReader)
    (other : ApplicationPackageProcedure.ProcedureCalls) (backing : Backing) (locals : Locals)
    (next : Source → SpecificationState → α) (returned : SpecificationResult → α)
    (exited : Source → SpecificationState → α) :
    Specification.Native.packageIteration.eval (functions (calls w reader object))
      (Specification.Native.modelProcedures reader other) backing locals
      (fun s => next (s .source "text") (projectState s))
      (fun s => returned (projectResult s)) (fun s => exited (s .source "text") (projectState s)) =
    observeStep (locals .source "text") next returned exited
      (actualStep w reader object (locals .source "text") (projectState locals)) := by
  rw [Specification.Native.iteration_dispatch]
  simp only [SpecificationNative.iteration_observation, protected_observation]
  have raw : rawCalls (calls w reader object) (Specification.Native.modelProcedures reader other) = calls w reader object := rfl
  rw [raw]
  let source := locals .source "text"
  let state := projectState locals
  let pos := state.exports.position
  change (if tokenAfter source pos (.word "end") ≠ 0 then _ else _) =
    observeStep source next returned exited (actualStep w reader object source state)
  by_cases ended : tokenAfter source pos (.word "end") ≠ 0
  · have ordinary : specificationStep (calls w reader object) source state = .ready state := by
      unfold specificationStep
      exact ite_eq_left ended
    rw [ite_eq_left ended]
    change observeStep source next returned exited (specificationStep _ source state) = _
    rw [ordinary]
    dsimp only [actualStep]
    rw [ite_eq_left ended]
  · rw [ite_eq_right ended]
    dsimp only [actualStep]
    rw [ite_eq_right ended]
    by_cases protectedWord : ApplicationPackageNames.packageWord source pos "protected" ≠ 0
    · change (if ApplicationPackageNames.packageWord source pos "protected" ≠ 0 then _ else _) = _
      rw [ite_eq_left protectedWord, ite_eq_left protectedWord]
    · change (if ApplicationPackageNames.packageWord source pos "protected" ≠ 0 then _ else _) = _
      rw [ite_eq_right protectedWord, ite_eq_right protectedWord]
      by_cases closed : state.info.protectedObject ≠ {} ∧ tokenAfter source pos (.word "function") = 0 ∧
          tokenAfter source pos (.word "procedure") = 0
      · change (if state.info.protectedObject ≠ {} ∧ tokenAfter source pos (.word "function") = 0 ∧
            tokenAfter source pos (.word "procedure") = 0 then _ else _) = _
        rw [ite_eq_left closed, ite_eq_left closed]
        rfl
      · change (if state.info.protectedObject ≠ {} ∧ tokenAfter source pos (.word "function") = 0 ∧
            tokenAfter source pos (.word "procedure") = 0 then _ else _) = _
        rw [ite_eq_right closed, ite_eq_right closed]

private abbrev Context := Source × SpecificationState
private def context (store : Locals) : Context := (store .source "text", projectState store)
private def observe (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader) (object : ObjectReader)
    (current : Context) : Observation Context SpecificationResult :=
  observeStep current.1 (fun source state => .next (source, state)) .returned
    (fun source state => .exited (source, state)) (actualStep w reader object current.1 current.2)

private def terminalValue (reader : BooleanElaboration.Native.Reader) : Observation Context SpecificationResult → Option SpecificationResult
  | .next _ => none
  | .returned result => some result
  | .exited (source, state) => some (finishSpecification (modelSpecificationCalls reader) source state)

private def sourceLoop (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader) (object : ObjectReader)
    (other : ApplicationPackageProcedure.ProcedureCalls) (backing : Backing) (result : SpecificationResult) (store : Locals) : Prop :=
  let functions := functions (calls w reader object)
  let procedures := Specification.Native.modelProcedures reader other
  ∃ terminal, LoopExec (Specification.Native.packageIteration.step functions procedures backing) store terminal ∧
    match terminal with
    | .returned last => result = projectResult last
    | .exited last => SpecificationNative.finish.eval functions procedures backing last
        (fun s => result = projectResult s) (fun s => result = projectResult s) (fun _ => False)
    | .next _ => False

private def observedLoop (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader) (object : ObjectReader)
    (result : SpecificationResult) (text : Source) (state : SpecificationState) : Prop :=
  ∃ terminal, Observation.Run (observe w reader object) (text, state) terminal ∧
    terminalValue reader terminal = some result

private theorem loop_observed (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader) (object : ObjectReader)
    (other : ApplicationPackageProcedure.ProcedureCalls) (backing : Backing) (result : SpecificationResult) (store : Locals) :
    sourceLoop w reader object other backing result store ↔
      observedLoop w reader object result (store .source "text") (projectState store) := by
  let fs := functions (calls w reader object)
  let procedures := Specification.Native.modelProcedures reader other
  have agrees (locals : Locals) :
      (Specification.Native.packageIteration.step fs procedures backing locals).project context projectResult =
        observe w reader object (context locals) := by
    have mapped (transfer : Transfer) : transfer.project context projectResult =
        transfer.resume (fun s => .next (context s)) (fun s => .returned (projectResult s)) (fun s => .exited (context s)) := by
      cases transfer <;> rfl
    rw [mapped, Statement.resume_step]
    exact iteration_observation (α := Observation Context SpecificationResult) w reader object other backing locals
      (fun source state => .next (source, state)) .returned (fun source state => .exited (source, state))
  let accept := fun terminal => terminalValue reader terminal = some result
  have terminal (t : Transfer) :
      (match t with
      | .returned last => result = projectResult last
      | .exited last => SpecificationNative.finish.eval fs procedures backing last
          (fun s => result = projectResult s) (fun s => result = projectResult s) (fun _ => False)
      | .next _ => False) = accept (t.project context projectResult) := by
    cases t with
    | next last => simp [accept, Transfer.project, terminalValue]
    | returned last => simp [accept, Transfer.project, terminalValue, eq_comm]
    | exited last =>
      dsimp only
      rw [finish_meaning (calls w reader object) procedures backing last (fun value => result = value)]
      change (result = finishSpecification (modelSpecificationCalls reader) _ _) = _
      simp [accept, Transfer.project, terminalValue, context, eq_comm]
  refine Iff.trans (b := ∃ t, LoopExec (Specification.Native.packageIteration.step fs procedures backing) store t ∧
    accept (t.project context projectResult)) ?_ ?_
  · constructor
    · rintro ⟨t, run, final⟩
      exact ⟨t, run, (terminal t).mp final⟩
    · rintro ⟨t, run, final⟩
      exact ⟨t, run, (terminal t).mpr final⟩
  · exact LoopExec.observe_iff context projectResult agrees store accept

private theorem body_observed (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader) (object : ObjectReader)
    (storage : WrapperStorage) (text : Source) (info : PackageBindings.Metadata) (result : SpecificationResult) :
    Specification.Native.packageBody.Exec (functions (calls w reader object))
      (Specification.Native.modelProcedures reader storage.procedures) storage.specificationBacking
      (inputLocals storage.specification text info) (fun after => result = projectResult after) ↔
    match specificationStart (modelSpecificationCalls reader) text info with
    | .returned value => result = value
    | .loop state => observedLoop w reader object result text state := by
  change entry.eval (functions (calls w reader object)) (Specification.Native.modelProcedures reader storage.procedures)
    storage.specificationBacking
    (SpecificationNative.body.declarations.foldl (Declaration.eval (functions (calls w reader object)))
      (inputLocals storage.specification text info))
    (sourceLoop w reader object storage.procedures storage.specificationBacking result)
    (fun after => result = projectResult after) (fun _ => False) ↔ _
  have eq : sourceLoop w reader object storage.procedures storage.specificationBacking result =
      fun store => observedLoop w reader object result (store .source "text") (projectState store) :=
    funext (fun store => propext (loop_observed ..))
  rw [eq, entry_meaning]
  rw [show specificationStart (calls w reader object) text info =
    specificationStart (modelSpecificationCalls reader) text info from rfl]
  cases specificationStart (modelSpecificationCalls reader) text info <;> rfl

private theorem unique_terminal {step : σ → Observation σ ρ} {start left right}
    (a : Observation.Run step start left) (b : Observation.Run step start right) : left = right := by
  induction a with
  | returned one =>
    cases b with
    | returned two => exact one.symm.trans two
    | exited two | next two _ => cases one.symm.trans two
  | exited one =>
    cases b with
    | exited two => exact one.symm.trans two
    | returned two | next two _ => cases one.symm.trans two
  | next one _ ih =>
    cases b with
    | returned two | exited two => cases one.symm.trans two
    | next two tail =>
      cases Observation.next.inj (one.symm.trans two)
      exact ih tail

private theorem observed (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader) (object : ObjectReader)
    (text : Source) (domain : SpecificationState → Prop)
    (next : ∀ state, domain state → ∀ following,
      Specification.packageStep reader text state = .next following → domain following)
    (same : ∀ state, domain state → actualStep w reader object text state = Specification.packageStep reader text state)
    (state : SpecificationState) (known : domain state) :
    observedLoop w reader object (Specification.packageLoop reader text state) text state := by
  dsimp only [observedLoop]
  rw [Specification.packageLoop]
  split
  · rename_i result step
    exact ⟨.returned result, .returned (by simp only [observe, same state known, step, observeStep]), rfl⟩
  · rename_i final step
    exact ⟨.exited (text, final), .exited (by simp only [observe, same state known, step, observeStep]), rfl⟩
  · rename_i following step
    obtain ⟨terminal, run, value⟩ := observed w reader object text domain next same following (next state known following step)
    exact ⟨terminal, .next (by simp only [observe, same state known, step, observeStep]) run, value⟩
termination_by text.length + 1 - state.exports.position
decreasing_by
  obtain ⟨advance, bound⟩ := Specification.package_step_progress (reader := reader) (text := text) (state := state) ‹_›
  omega

/-- Replay every Current loop prefix and its final failing step. The supplied
domain is generated at entry and propagated by the actual Current steps. -/
theorem equal_of_steps (lib : PhysicalLibrary) (reader : BooleanElaboration.Native.Reader) (object : ObjectReader)
    (storage : WrapperStorage) (text : Source) (info : PackageBindings.Metadata) (domain : SpecificationState → Prop)
    (size : ValidText text) (framed : ∀ state, domain state → ReaderFrame text state.exports)
    (entry : ∀ state, specificationStart (modelSpecificationCalls reader) text info = .loop state → domain state)
    (next : ∀ state, domain state → ∀ following,
      Specification.packageStep reader text state = .next following → domain following)
    (same : ∀ state, domain state →
      object text state.exports state.info = objectStep (modelObjectCalls reader) text state.exports state.info false) :
    read lib.toPhysicalWorkers reader object storage text info = Specification.readPackage reader text info := by
  have atStep (state : SpecificationState) (known : domain state) :=
    step_equal lib.toPhysicalWorkers reader object text state (StaticHeaders.subtype_eq lib size
      (framed state known).native.base.2.2.2.2.2.1 (framed state known).native.base.arrays.1) (same state known)
  apply returnedValue_eq
  intro result
  rw [body_observed]
  unfold Specification.readPackage
  cases start : specificationStart (modelSpecificationCalls reader) text info with
  | returned value => rfl
  | loop state =>
    obtain ⟨terminal, run, value⟩ := observed lib.toPhysicalWorkers reader object text domain next atStep state (entry state start)
    constructor
    · rintro ⟨other, otherRun, otherValue⟩
      cases unique_terminal run otherRun
      exact Option.some.inj (otherValue.symm.trans value)
    · rintro rfl
      exact ⟨terminal, run, value⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageSpecification
end
