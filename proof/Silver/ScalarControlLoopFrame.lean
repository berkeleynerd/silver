module

public import Silver.ScalarControlLoopChecks

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Loop
open Predicate ApplicationPackages

def Site.row {file} (s : Site file) (bounds : Integer.Interval) : ScalarExpression.Binding :=
  {first := s.binder.first, after := s.binder.after, bounds, isStatic := false,
    declaredBounds := bounds, mutable := false}

def Site.inner {file} (s : Site file) (r : Result) : ParseContext :=
  {s.ctx with scalarNames := s.ctx.scalarNames ++ [s.row r.bounds]}

def Site.enter {file} (s : Site file) (r : Result) : ApplicationScan :=
  let widened := r.input.scan.facts.widen s.ctx.scalarNames
  let copied := (List.range s.before.scan.count).map fun i => widened.values.getD i .empty
  let facts : ActiveFlow := ⟨loopContext widened.path r.bounds, copied ++ [r.bounds]⟩
  {r.input with scan := {r.input.scan with facts}}

def exitFacts (ctx : ParseContext) (before inside : ActiveFlow) (bounds : Integer.Interval)
    (definite : Bool) : ActiveFlow :=
  if bounds.isEmpty then before
  else {before.widen ctx.scalarNames with path := if definite then inside.path else before.path.join inside.path}

/-- The outer scan receives the inner cursor, assignment/output flags,
read observations and write mask, even when the interval is empty. Its scalar values
come from the outer entry or widened outer flow. -/
def Site.afterBody {file} (s : Site file) (r : Result) (inside : ApplicationScan) : ApplicationScan :=
  {inside with
    scan := {inside.scan with facts := exitFacts s.ctx s.before.scan.facts inside.scan.facts r.bounds r.definite}
    allowProcedureCalls := r.input.allowProcedureCalls}

theorem inner_analysis {file} (s : Site file) (r : Result)
    (declarations : s.ctx.declarationCount ≤ s.ctx.scalarNames.length)
    (space : s.ctx.scalarNames.length + 1 ≤ ArrayBindings.scalarLimit) :
    (s.inner r).analysis = s.ctx.analysis.withIndex (s.ctx.scalarNames.length + 1) r.bounds := by
  change ArrayViews.analysis s.ctx.arrayNames (ScalarMetadata.analysis _ _) = _
  dsimp only [Site.inner]
  rw [analysis_append_index _ _ _ declarations rfl rfl]
  exact ArrayViews.analysis_withIndex _ _ _ _ space

private theorem copyValues (values : List Integer.Interval) :
    (List.range values.length).map (fun i => values.getD i .empty) = values := by
  apply List.ext_getElem (by simp)
  intro i _ bound
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem bound, Option.getD_some]

theorem Checks.entered_readEffect {file} {s : Site file} {h r} (checked : Checks s h r) :
    (s.enter r).readEffect = readEffect s h :=
  (congrArg ApplicationScan.readEffect checked.input).trans (ApplicationScan.readEffect_withReadEffect ..)

theorem Checks.entered {file} {s : Site file} {h r} (checked : Checks s h r)
    (count : s.before.scan.facts.count = s.ctx.scalarNames.length) :
    (s.enter r).scan.facts =
      {(s.before.scan.facts.widen s.ctx.scalarNames).append r.bounds with
        path := loopContext s.before.scan.facts.path r.bounds} ∧
    (s.enter r).allowProcedureCalls = s.before.allowProcedureCalls ∧
    (s.enter r).reads = reads s h ∧ (s.enter r).writes = s.before.writes := by
  have original := congrArg (fun a : ApplicationScan => a.scan.facts) checked.input
  change r.input.scan.facts = s.before.scan.facts at original
  have extent : s.before.scan.count = (s.before.scan.facts.widen s.ctx.scalarNames).values.length :=
    (ActiveFlow.widen_count _ _ count).symm
  constructor
  · simp only [Site.enter, original, extent, copyValues, ActiveFlow.widen_path, ActiveFlow.append]
  · have permitted := congrArg ApplicationScan.allowProcedureCalls checked.input
    have readMask := congrArg ScalarReadEffects.ReadEffect.stateReads checked.entered_readEffect
    rw [readEffect_stateReads] at readMask
    have writeMask := congrArg ApplicationScan.writes checked.input
    exact ⟨permitted, readMask, writeMask⟩

private theorem arrayLive {analysis flow index descriptor}
    (ready : arrayLoopReady analysis flow index descriptor = true) : descriptor.componentBounds.isEmpty = false := by
  have valid := ((arrayLoopReady_iff ..).mp ready).2.2.2.2.2
  exact decide_eq_false_iff_not.mpr (Int.not_lt_of_ge valid.2)

private theorem headerEntry {ctx : ParseContext} {bodies flow index header}
    (checked : Loops.Header.check ctx bodies flow index header = true) :
    loopEntry ctx.analysis flow index header.bounds = header.entry ctx flow index := by
  cases header with
  | counted | range => rfl
  | array _ descriptor =>
    simp only [Loops.Header.bounds, Loops.Header.entry, loopEntry, loopContext, arrayLive checked,
      Bool.false_eq_true, ↓reduceIte, arrayLoopEntry]

theorem Checks.entry_flow {file} {s : Site file} {h r} (checked : Checks s h r)
    (body : s.ctx.elaborating = false) (ready : ScalarExpression.BodyReady s.ctx.scalarNames)
    (count : s.before.scan.facts.count = s.ctx.scalarNames.length)
    (space : s.ctx.scalarNames.length + 1 ≤ ArrayBindings.scalarLimit) :
    (s.inner r).flow (s.enter r).scan.facts = h.entry s.ctx (s.ctx.flow s.before.scan.facts) (s.ctx.scalarNames.length + 1) := by
  change s.ctx.flow (s.enter r).scan.facts = _
  rw [(checked.entered count).1, ← headerEntry checked.checked, ← checked.bounds, ParseContext.flow_withPath]
  simp only [ParseContext.flow, body]
  change {ArrayViews.flow s.ctx.arrayNames ((s.before.scan.facts.widen s.ctx.scalarNames).append r.bounds) with
    path := loopContext s.before.scan.facts.path r.bounds} = _
  rw [ArrayViews.flow_append _ _ _ (by rw [ActiveFlow.widen_count _ _ count, count]; exact space),
    ArrayViews.flow_widen _ _ _ _ count ready, ActiveFlow.widen_count _ _ count, count]
  rfl

private theorem countedExit (ctx : ParseContext) (before after : ActiveFlow) (low high : Integer.Interval) :
    exitFacts ctx before after (Integer.loopBounds low high) (Integer.loopDefinite low high) =
      loopAfterFlow ctx before after low high := by
  cases empty : (Integer.loopBounds low high).isEmpty <;>
    simp only [exitFacts, loopAfterFlow, loopAfter, empty, Bool.false_eq_true, ↓reduceIte]

theorem Checks.exit_flow {file} {s : Site file} {h r} (checked : Checks s h r) (inside : ApplicationScan)
    (body : s.ctx.elaborating = false) (ready : ScalarExpression.BodyReady s.ctx.scalarNames)
    (count : s.before.scan.facts.count = s.ctx.scalarNames.length) :
    s.ctx.flow (s.afterBody r inside).scan.facts =
      h.exit s.ctx (s.ctx.flow s.before.scan.facts) ((s.inner r).flow inside.scan.facts) := by
  change s.ctx.flow (exitFacts s.ctx s.before.scan.facts inside.scan.facts r.bounds r.definite) =
    h.exit s.ctx (s.ctx.flow s.before.scan.facts) (s.ctx.flow inside.scan.facts)
  rw [checked.bounds, checked.definiteEq]
  cases h with
  | counted _ lower upper | range _ =>
    exact (congrArg (fun facts => s.ctx.flow facts) (countedExit _ _ _ _ _)).trans
      (loopAfterFlow_model body ready count _ _)
  | array _ descriptor =>
    have available := arrayLive checked.checked
    simp only [Loops.Header.bounds, definite, exitFacts, available, Bool.false_eq_true, ↓reduceIte,
      Loops.Header.exit, arrayLoopExit, ParseContext.flow_withPath]
    have widened := congrArg Flow.scalars (ArrayViews.flow_widen s.ctx.arrayNames s.ctx.scalarNames
      s.ctx.declarationCount s.before.scan.facts count ready)
    simpa only [ParseContext.flow, body, ArrayViews.flow, ArrayFlow.flow, ArrayFlow.ranges,
      ArrayBindings.viewRanges, ArrayBindings.viewElaborating, Bool.false_and, ActiveFlow.model,
      ParseContext.analysis, ArrayViews.analysis] using congrArg (fun ranges => Flow.mk inside.scan.facts.path ranges) widened

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Loop
