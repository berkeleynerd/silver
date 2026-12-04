module

public import Silver.ScalarControlPackageStartLocality
public import Silver.ScalarControlPackageTerminalLocality
public import Silver.ScalarCallPackageLibrary

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Compose Predicate Packages PackageBindings ApplicationPackages ApplicationPackageFrameLayout ApplicationPackageBodies
open ApplicationPackageInitializers ExpressionFunctions ExpressionFunctions.PackageNative Initializers ControlBlocks EffectSummaries

structure RoutineCode where
  init : Initialization
  statements : Block
  result : Option (ParsedInput ReadExpression)

def RoutineCode.body (code : RoutineCode) (file : OriginalFile) (h : PackageHeader) (s ready : InitializationFrame)
    (seeds : List ConstantSeed) (env : Statements.Environment) (effects : Effects) : Mixed.PackageBody.Body where
  signature := h.item.signature h.signature.info
  effects := effects
  run globals args := do
    let start ← code.init.enter file h s seeds env.functions globals args
    let finish ← code.statements.run (context ready) env (layout file.prefixBytes.length h.signature.info (context ready)) start
    let values ← resultValues file h ready env.functions finish code.result
    return (finish.shared.globals, values)

structure RoutineCode.Source (code : RoutineCode) (file : OriginalFile) (h : PackageHeader) (s ready : InitializationFrame)
    (seeds : List ConstantSeed) (env : Statements.Environment) (schema : StateSchema) (arm : ArmResult) (effects : Effects) : Prop where
  original : BlockAt file h ready (env.functions.bodies (initialState schema)) env (scanned file h ready) code.statements
  returned : TerminalAt file h ready (env.functions.bodies (initialState schema)) env (scanned file h ready) code.statements arm code.result
  effectsBound : Included (code.statements.footprint (layout file.prefixBytes.length h.signature.info (context ready)) env.functions) effects
  resultReads : ∀ v, code.result = some v → ∀ cell ∈ resultCells file h ready env.functions v, cell ∈ effects.cells
  empty : ready.frame.arrayNames.names = []
  layoutValid : (layout file.prefixBytes.length h.signature.info (context ready)).Context schema (context ready).analysis
  start : ∀ globals, schema.Fits globals → ∀ args, ArgumentsFit (h.item.signature h.signature.info).inputTypes args →
    ∃ state, code.init.enter file h s seeds env.functions globals args = some state ∧
      state.Fits (context ready) (layout file.prefixBytes.length h.signature.info (context ready)) schema (initialFlow (context ready))
  sameStart : ∀ {left right args first second}, schema.Fits left → schema.Fits right → EqualOn effects.cells left right →
    code.init.enter file h s seeds env.functions left args = some first →
    code.init.enter file h s seeds env.functions right args = some second → first.Agrees effects.cells second

private theorem RoutineCode.ran {code : RoutineCode} {file h s ready seeds env effects globals args out values}
    (run : (code.body file h s ready seeds env effects).run globals args = some (out, values)) :
    ∃ start finish, code.init.enter file h s seeds env.functions globals args = some start ∧
      code.statements.run (context ready) env (layout file.prefixBytes.length h.signature.info (context ready)) start = some finish ∧
      resultValues file h ready env.functions finish code.result = some values ∧ out = finish.shared.globals := by
  obtain ⟨start, enter, rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨finish, executed, last⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨v, returned, equal⟩ := Option.bind_eq_some_iff.mp last
  cases equal
  exact ⟨start, finish, enter, executed, returned, rfl⟩

theorem RoutineCode.Source.sound {code file h s ready seeds env schema arm effects}
    (source : RoutineCode.Source code file h s ready seeds env schema arm effects)
    (prefixValid : env.functions.Valid schema) (callable : ProcedureCall.Callable env schema) (valid : schema.Valid) :
    (code.body file h s ready seeds env effects).Sound schema := by
  intro globals fit args arguments
  obtain ⟨start, entered, fits⟩ := source.start globals fit args arguments
  obtain ⟨finish, ran, finalFit⟩ := source.original.source.executed source.original.readers prefixValid callable
    source.original.calls valid source.layoutValid fits source.original.binders
  obtain ⟨values, result, domains⟩ := source.returned.executed source.original prefixValid source.empty finalFit
  exact ⟨finish.shared.globals, values, Option.bind_eq_some_iff.mpr ⟨_, entered,
    Option.bind_eq_some_iff.mpr ⟨_, ran, Option.bind_eq_some_iff.mpr ⟨_, result, rfl⟩⟩⟩, finalFit.globals, domains⟩

theorem RoutineCode.Source.writes {code file h s ready seeds env schema arm effects}
    (source : RoutineCode.Source code file h s ready seeds env schema arm effects)
    (library : env.library.environment.RespectsEffects env.library.effects) :
    (code.body file h s ready seeds env effects).WriteFrame := by
  intro globals args out values ran
  obtain ⟨start, finish, entered, body, _, rfl⟩ := RoutineCode.ran ran
  change ChangesOnly effects.writes globals finish.shared.globals
  rw [← Initialization.globals entered]
  exact changesOnly_mono source.effectsBound.writes
    (Block.run_changes library source.original.calls source.original.binders body)

theorem RoutineCode.Source.localOn {code file h s ready seeds env schema arm effects}
    (source : RoutineCode.Source code file h s ready seeds env schema arm effects)
    (prefixValid : env.functions.Valid schema) (callable : ProcedureCall.Callable env schema) (valid : schema.Valid)
    (library : env.library.environment.LocalOn env.library.effects) :
    (code.body file h s ready seeds env effects).LocalOn schema := by
  intro left right leftFits rightFits args arguments same a av b bv lrun rrun
  obtain ⟨l, lo, le, lb, lv, rfl⟩ := RoutineCode.ran lrun
  obtain ⟨r, ro, re, rb, rv, rfl⟩ := RoutineCode.ran rrun
  obtain ⟨_, lstart, lfits⟩ := source.start left leftFits args arguments
  obtain ⟨_, rstart, rfits⟩ := source.start right rightFits args arguments
  cases Option.some.inj (lstart.symm.trans le)
  cases Option.some.inj (rstart.symm.trans re)
  have covered : (code.statements.footprint (layout file.prefixBytes.length h.signature.info (context ready)) env.functions).CapturedIn
      effects.cells := fun cell hit => (Effects.mem_cells _ _).mpr (hit.imp (source.effectsBound.reads cell) (source.effectsBound.writes cell))
  obtain ⟨first, second, executed, other, ff, sf, agree⟩ := source.original.source.run_agrees source.original.readers
    prefixValid callable library source.original.calls valid source.layoutValid source.original.binders source.original.shape covered
    (source.sameStart leftFits rightFits same le re) lfits rfits
  cases Option.some.inj (executed.symm.trans lb)
  cases Option.some.inj (other.symm.trans rb)
  have results := source.returned.agrees prefixValid source.empty source.resultReads ff.globals sf.globals agree
  exact ⟨Option.some.inj (rv.symm.trans (results.trans lv)), agree.shared.globals⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
