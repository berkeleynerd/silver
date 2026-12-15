module

public import Silver.ProtectedActionReturnSource
public import Silver.ProtectedCompletionEffects
public import Silver.ProtectedActionHistory
public import Silver.ScalarControlPackageRoutine

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionRuntime
open Compose Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlBlocks
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ApplicationPackageFrameLayout ApplicationPackageInitializers Initializers EffectSummaries
open ActionSource

/-- An action executes its same source-selected initializer, block and return
at the actual disabled-effect completion context. The package dispatch passes
the caller world unchanged; the action has no access to command-line input or
runtime effects, and therefore does not enter an ordinary procedure world. -/
def body (code : RoutineCode) (file : OriginalFile) (calls : Completion.Calls)
    (h : PackageHeader) (before ready : InitializationFrame) (seeds : List ConstantSeed)
    (env : Statements.Environment) (effects : Effects) : Mixed.PackageBody.Body where
  signature := h.item.signature h.signature.info
  effects := effects
  summary := ProcedureEffects.ofMetadata {}
  run _world globals args := do
    let start ← code.init.enter file h before seeds env.functions globals args
    let ctx := Completion.context calls h ready
    let finish ← code.statements.run ctx env (layout file.prefixBytes.length h.signature.info ctx) start
    let values ← resultValues file h ready env.functions finish code.result
    return (finish.shared.globals, ⟨values, finish.effects⟩)

/-- The prelude fields are obligations of its physical declaration/output
source. The block and terminal retain the current completion operands and
never assume an ordinary effect-enabled procedure reading. -/
structure Source (code : RoutineCode) (file : OriginalFile) (calls : Completion.Calls)
    (h : PackageHeader) (before ready : InitializationFrame) (seeds : List ConstantSeed)
    (env : Statements.Environment) (schema : StateSchema) (scanned : ApplicationScan)
    (arm : ArmResult) (effects : Effects) : Prop where
  block : ActionBlockAt file calls h ready (env.functions.bodies (initialState schema)) env scanned code.statements
  terminal : TerminalAt file h ready (env.functions.bodies (initialState schema)) env scanned code.statements arm code.result
  contexts : calls.ordinary.primitives.contextFor = Predicate.contextFor
  bodies : calls.ordinary.primitives.bodyFor = Predicate.bodyFor
  effectsBound : Included
    (code.statements.footprint (layout file.prefixBytes.length h.signature.info (Completion.context calls h ready)) env.functions)
    effects
  resultReads : ∀ v, code.result = some v → ∀ cell ∈ resultCells file h ready env.functions v, cell ∈ effects.cells
  empty : ready.frame.arrayNames.names = []
  layoutValid : (layout file.prefixBytes.length h.signature.info (Completion.context calls h ready)).Context
    schema (Completion.context calls h ready).analysis
  start : ∀ globals, schema.Fits globals → ∀ args, ArgumentsFit (h.item.signature h.signature.info).inputTypes args →
    ∃ state, code.init.enter file h before seeds env.functions globals args = some state ∧
      state.Fits (Completion.context calls h ready)
        (layout file.prefixBytes.length h.signature.info (Completion.context calls h ready)) schema
        ((Completion.context calls h ready).flow (Completion.input calls h ready).scan.facts)
  sameStart : ∀ {left right args first second}, schema.Fits left → schema.Fits right → EqualOn effects.cells left right →
    code.init.enter file h before seeds env.functions left args = some first →
    code.init.enter file h before seeds env.functions right args = some second → first.Agrees effects.cells second

private theorem output_events {frame count bodies layout target rows before after}
    (ran : OutputPrefix.execute frame count bodies layout target rows before = some after) :
    after.effects = before.effects := by
  induction rows generalizing before with
  | nil => cases ran; rfl
  | cons row rows ih =>
    obtain ⟨value, _, rest⟩ := Option.bind_eq_some_iff.mp ran
    exact ih (before := OutputPrefix.writeLocal before (target row) value) rest

theorem initializer_events {code file h state seeds p globals args entered}
    (ran : Initialization.enter code file h state seeds p globals args = some entered) : entered.effects = [] := by
  obtain ⟨stores, _, out⟩ := Option.bind_eq_some_iff.mp ran
  exact output_events out

theorem ran {code file calls h before ready seeds env effects world globals args out returned}
    (executed : (body code file calls h before ready seeds env effects).run world globals args = some (out, returned)) :
    ∃ start finish values,
      code.init.enter file h before seeds env.functions globals args = some start ∧
      code.statements.run (Completion.context calls h ready) env
        (layout file.prefixBytes.length h.signature.info (Completion.context calls h ready)) start = some finish ∧
      resultValues file h ready env.functions finish code.result = some values ∧
      out = finish.shared.globals ∧ returned = ⟨values, finish.effects⟩ := by
  obtain ⟨start, enter, rest⟩ := Option.bind_eq_some_iff.mp executed
  obtain ⟨finish, walked, last⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨values, returned, equal⟩ := Option.bind_eq_some_iff.mp last
  cases equal
  exact ⟨start, finish, values, enter, walked, returned, rfl, rfl⟩

theorem Source.quiet {code file calls h before ready seeds env schema scan arm effects}
    (source : Source code file calls h before ready seeds env schema scan arm effects)
    {world globals args out returned}
    (executed : (body code file calls h before ready seeds env effects).run world globals args = some (out, returned)) :
    returned.events = [] := by
  obtain ⟨start, finish, _, entered, walked, _, _, rfl⟩ := ran executed
  exact (code.statements.silent_effects source.block.silent source.block.noProcedures walked).trans
    (initializer_events entered)

/-- Every fitting private store and scalar argument list executes the same
body. The reset summary describes its empty trace for the original caller's
validity flag, including invalid worlds. -/
theorem Source.sound {code file calls h before ready seeds env schema scan arm effects}
    (source : Source code file calls h before ready seeds env schema scan arm effects)
    (prefixValid : env.functions.Valid schema) (callable : ProcedureCall.Callable env schema) (valid : schema.Valid) :
    (body code file calls h before ready seeds env effects).Sound schema := by
  intro world _ globals fitting args arguments
  obtain ⟨start, entered, fits⟩ := source.start globals fitting args arguments
  obtain ⟨finish, walked, finalFit, _⟩ := source.block.source.executedWithEffects source.block.readers
    prefixValid callable source.block.callsMatch valid source.layoutValid fits source.block.binders
    (possibleOutput := scan.scan.outputOnInvalid) (fun quiet => quiet)
  obtain ⟨values, returned, domains⟩ := ActionSource.terminal_executed source.terminal source.block
    source.contexts source.bodies prefixValid source.empty finalFit
  have quiet : finish.effects = [] :=
    (code.statements.silent_effects source.block.silent source.block.noProcedures walked).trans
      (initializer_events entered)
  refine ⟨finish.shared.globals, ⟨values, finish.effects⟩,
    Option.bind_eq_some_iff.mpr ⟨_, entered,
      Option.bind_eq_some_iff.mpr ⟨_, walked, Option.bind_eq_some_iff.mpr ⟨_, returned, rfl⟩⟩⟩,
    finalFit.globals, domains, finalFit.effects, ?_⟩
  change (ProcedureEffects.ofMetadata ({} : ProcedureBindings.EffectSummary)).Describes world.valid finish.effects
  rw [quiet]
  exact Completion.action_summary_describes world.valid

theorem Source.writes {code file calls h before ready seeds env schema scan arm effects}
    (source : Source code file calls h before ready seeds env schema scan arm effects)
    (procedures : env.library.ValidProcedures schema) :
    (body code file calls h before ready seeds env effects).WriteFrame := by
  intro world globals args out returned executed
  obtain ⟨start, finish, _, entered, walked, _, rfl, rfl⟩ := ran executed
  change ChangesOnly effects.writes globals finish.shared.globals
  rw [← Initialization.globals entered]
  exact changesOnly_mono source.effectsBound.writes
    (Block.run_changes procedures source.block.callsMatch source.block.binders walked)

theorem Source.localOn {code file calls h before ready seeds env schema scan arm effects}
    (source : Source code file calls h before ready seeds env schema scan arm effects)
    (prefixValid : env.functions.Valid schema) (callable : ProcedureCall.Callable env schema) (valid : schema.Valid) :
    (body code file calls h before ready seeds env effects).LocalOn schema := by
  intro world _ left right leftFits rightFits args arguments same a av b bv lrun rrun
  obtain ⟨l, lo, lvalues, le, lb, lv, rfl, rfl⟩ := ran lrun
  obtain ⟨r, ro, rvalues, re, rb, rv, rfl, rfl⟩ := ran rrun
  obtain ⟨_, lstart, lfits⟩ := source.start left leftFits args arguments
  obtain ⟨_, rstart, rfits⟩ := source.start right rightFits args arguments
  cases Option.some.inj (lstart.symm.trans le)
  cases Option.some.inj (rstart.symm.trans re)
  have covered : (code.statements.footprint
      (layout file.prefixBytes.length h.signature.info (Completion.context calls h ready)) env.functions).CapturedIn effects.cells :=
    fun cell hit => (Effects.mem_cells _ _).mpr (hit.imp (source.effectsBound.reads cell) (source.effectsBound.writes cell))
  obtain ⟨first, second, executed, other, ff, sf, agree⟩ := source.block.source.run_agrees source.block.readers
    prefixValid callable source.block.callsMatch valid source.layoutValid source.block.binders source.block.shape covered
    (source.sameStart leftFits rightFits same le re) lfits rfits
  cases Option.some.inj (executed.symm.trans lb)
  cases Option.some.inj (other.symm.trans rb)
  have results := source.terminal.agrees prefixValid source.empty source.resultReads ff.globals sf.globals agree
  have values := Option.some.inj (rv.symm.trans (results.trans lv))
  exact ⟨by rw [values, agree.effects], agree.shared.globals⟩

theorem Source.checked {code file calls h before ready seeds env schema scan arm effects}
    (source : Source code file calls h before ready seeds env schema scan arm effects)
    (prefixValid : env.functions.Valid schema) (callable : ProcedureCall.Callable env schema) (valid : schema.Valid)
    (covered : effects.CoveredBy schema) (readOnly : h.item.kind = .function → effects.writes = []) :
    CheckedAction schema (body code file calls h before ready seeds env effects) := by
  refine ⟨source.sound prefixValid callable valid, source.writes callable.packageProcedures,
    source.localOn prefixValid callable valid, covered, ?_, ?_⟩
  · intro world globals args out returned executed
    exact source.quiet executed
  · intro signature selected
    change effects.writes = []
    apply readOnly
    cases kind : h.item.kind with
    | function => rfl
    | procedure =>
      change h.item.signature h.signature.info = .function signature at selected
      simp only [Routine.signature, kind, reduceCtorEq] at selected

end Silver.Packages.ProtectedObjects.ActionRuntime
