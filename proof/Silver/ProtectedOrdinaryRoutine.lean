module

public import Silver.ProtectedOrdinaryTerminal
public import Silver.ProtectedControlLocality
public import Silver.ProtectedActionRoutine

@[expose] public section

namespace Silver.Packages.ProtectedObjects.OrdinarySource
open Compose Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageInitializers ApplicationPackageFrameLayout
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Occurrence.Mixed.ControlBlocks ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Initializers EffectSummaries

/-- The executable is the shared source-order routine runtime. Its source
contract follows the complete Current scanner, including protected calls. -/
structure FullRoutineSource (w : ConditionNative.Reached.PhysicalWorkers) (code : RoutineCode) (file : OriginalFile) (h : PackageHeader) (s ready : InitializationFrame)
    (seeds : List ConstantSeed) (env : Statements.Environment) (schema : StateSchema) (returnScan : ApplicationScan)
    (arm : ArmResult) (effects : Effects) : Prop where
  original : FullBlockAt w file h ready (env.functions.bodies (initialState schema)) env (scanned file h ready) code.statements
  returned : FullTerminalAt file h ready (env.functions.bodies (initialState schema)) env (scanned file h ready) arm code.result
  procedureScan : h.item.kind = .procedure → returnScan = scanned file h ready
  effectsBound : Included (code.statements.footprint (layout file.prefixBytes.length h.signature.info (bodyContext h ready)) env.functions) effects
  resultReads : ∀ v, code.result = some v → ∀ cell ∈ resultCells file h ready env.functions v, cell ∈ effects.cells
  empty : ready.frame.arrayNames.names = []
  names : ready.frame.names = []
  layoutValid : (layout file.prefixBytes.length h.signature.info (context ready)).Context schema (context ready).analysis
  start : ∀ globals, schema.Fits globals → ∀ args, ArgumentsFit (h.item.signature h.signature.info).inputTypes args →
    ∃ state, code.init.enter file h s seeds env.functions globals args = some state ∧
      state.Fits (context ready) (layout file.prefixBytes.length h.signature.info (context ready)) schema (initialFlow (context ready))
  sameStart : ∀ {left right args first second}, schema.Fits left → schema.Fits right → EqualOn effects.cells left right →
    code.init.enter file h s seeds env.functions left args = some first →
    code.init.enter file h s seeds env.functions right args = some second → first.Agrees effects.cells second

private theorem invocationState_fits {h ready start layout schema} {world : ScalarProcedures.World}
    (fits : Statements.Runtime.Fits start (context ready) layout schema (initialFlow (context ready)))
    (names : ready.frame.names = []) (permitted : world.Fits) :
    (invocationState h world start).Fits (bodyContext h ready) layout schema ((bodyContext h ready).flow (input h ready).scan.facts) := by
  cases kind : h.item.kind with
  | procedure =>
    rw [invocationState, ite_eq_left kind]
    exact enterProcedure_fits fits names kind permitted
  | function =>
    rw [invocationState, ite_eq_right (by simp only [kind, reduceCtorEq, not_false_eq_true]),
      bodyFlow_function ready kind, bodyContext_function ready kind]
    exact fits

private theorem run_source {code : RoutineCode} {file h s ready seeds env scan effects world globals args out returned}
    (run : (code.body file h s ready seeds env scan effects).run world globals args = some (out, returned)) :
    ∃ start finish values, code.init.enter file h s seeds env.functions globals args = some start ∧
      code.statements.run (bodyContext h ready) env (layout file.prefixBytes.length h.signature.info (bodyContext h ready))
        (invocationState h world start) = some finish ∧
      resultValues file h ready env.functions finish code.result = some values ∧
      out = finish.shared.globals ∧ returned = ⟨values, finish.effects⟩ := by
  obtain ⟨start, enter, rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨finish, executed, last⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨v, returned, equal⟩ := Option.bind_eq_some_iff.mp last
  cases equal
  exact ⟨start, finish, v, enter, executed, returned, rfl, rfl⟩

theorem FullRoutineSource.sound {w code file h s ready seeds env schema scan arm effects}
    (source : FullRoutineSource w code file h s ready seeds env schema scan arm effects)
    (prefixValid : env.functions.Valid schema) (callable : ProcedureCall.Callable env schema) (valid : schema.Valid) :
    (code.body file h s ready seeds env scan effects).Sound schema := by
  intro world permitted globals fit args arguments
  obtain ⟨start, entered, fits⟩ := source.start globals fit args arguments
  have bodyFits := invocationState_fits (h := h) fits source.names permitted
  obtain ⟨finish, ran, finalFit, progress⟩ := source.original.source.executedWithEffects source.original.readers
    prefixValid callable source.original.calls valid source.layoutValid bodyFits source.original.binders
    (possibleOutput := (scanned file h ready).scan.outputOnInvalid) (fun quiet => quiet)
  obtain ⟨values, result, domains⟩ := source.returned.executed source.original prefixValid source.empty finalFit
  refine ⟨finish.shared.globals, ⟨values, finish.effects⟩, Option.bind_eq_some_iff.mpr ⟨_, entered,
    Option.bind_eq_some_iff.mpr ⟨_, ran, Option.bind_eq_some_iff.mpr ⟨_, result, rfl⟩⟩⟩, finalFit.globals,
    domains, finalFit.effects, ?_⟩
  change (invocationSummary h scan).Describes world.valid finish.effects
  cases kind : h.item.kind with
  | procedure =>
    have entered : invocationState h world start = start.enterProcedure world := ite_eq_left kind
    rw [entered] at progress
    rw [invocationSummary, ite_eq_left kind, source.procedureScan kind]
    apply ProcedureEffects.Summary.ofExit_describes (valid := world.valid)
      (length := world.input.length) progress.extension
    have input : finish.input = world.input := progress.input
    have validity : finish.inputValid = world.valid := progress.inputValid
    rw [← validity, ← input]
    exact finalFit.allowed.1
  | function =>
    have silent := code.statements.silent_effects (source.original.silent kind) (source.original.noProcedures kind) ran
    have empty : finish.effects = [] := by
      simpa only [invocationState, kind, reduceCtorEq, ↓reduceIte, ActionRuntime.initializer_events entered] using silent
    rw [empty]
    simp only [invocationSummary, kind, reduceCtorEq, ↓reduceIte]
    constructor
    · intro _ _ _ member
      cases member
    · intro _ impossible
      cases impossible

theorem FullRoutineSource.writes {w code file h s ready seeds env schema scan arm effects}
    (source : FullRoutineSource w code file h s ready seeds env schema scan arm effects)
    (procedures : env.library.ValidProcedures schema) :
    (code.body file h s ready seeds env scan effects).WriteFrame := by
  intro world globals args out returned ran
  obtain ⟨start, finish, _, entered, body, _, rfl, rfl⟩ := run_source ran
  change ChangesOnly effects.writes globals finish.shared.globals
  rw [← Initialization.globals entered]
  have changed := Block.run_changes procedures source.original.calls source.original.binders body
  have initial : (invocationState h world start).shared.globals = start.shared.globals := by
    unfold invocationState
    split <;> rfl
  rw [initial] at changed
  exact changesOnly_mono source.effectsBound.writes changed

theorem FullRoutineSource.localOn {w code file h s ready seeds env schema scan arm effects}
    (source : FullRoutineSource w code file h s ready seeds env schema scan arm effects)
    (prefixValid : env.functions.Valid schema) (callable : ProcedureCall.Callable env schema) (valid : schema.Valid) :
    (code.body file h s ready seeds env scan effects).LocalOn schema := by
  intro world permitted left right leftFits rightFits args arguments same a av b bv lrun rrun
  obtain ⟨l, lo, lvalues, le, lb, lv, rfl, rfl⟩ := run_source lrun
  obtain ⟨r, ro, rvalues, re, rb, rv, rfl, rfl⟩ := run_source rrun
  obtain ⟨_, lstart, lfits⟩ := source.start left leftFits args arguments
  obtain ⟨_, rstart, rfits⟩ := source.start right rightFits args arguments
  cases Option.some.inj (lstart.symm.trans le)
  cases Option.some.inj (rstart.symm.trans re)
  have covered : (code.statements.footprint (layout file.prefixBytes.length h.signature.info (bodyContext h ready)) env.functions).CapturedIn
      effects.cells := fun cell hit => (Effects.mem_cells _ _).mpr (hit.imp (source.effectsBound.reads cell) (source.effectsBound.writes cell))
  have both := source.sameStart leftFits rightFits same le re
  have initial : (invocationState h world l).Agrees effects.cells (invocationState h world r) := by
    unfold invocationState
    split
    · exact both.enterProcedure world
    · exact both
  obtain ⟨first, second, executed, other, ff, sf, agree⟩ := source.original.source.run_agrees source.original.readers
    prefixValid callable source.original.calls valid source.layoutValid source.original.binders source.original.shape covered
    initial (invocationState_fits lfits source.names permitted) (invocationState_fits rfits source.names permitted)
  cases Option.some.inj (executed.symm.trans lb)
  cases Option.some.inj (other.symm.trans rb)
  have results := source.returned.agrees prefixValid source.empty source.resultReads ff.globals sf.globals agree
  have values := Option.some.inj (rv.symm.trans (results.trans lv))
  exact ⟨by rw [values, agree.effects], agree.shared.globals⟩

end Silver.Packages.ProtectedObjects.OrdinarySource
