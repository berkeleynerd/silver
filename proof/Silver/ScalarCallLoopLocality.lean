module

public import Silver.ScalarCallLoopHeader
public import Silver.ScalarCallReadEffectCalls

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Loops
open Predicate Packages Statements

def boundReads (operand : CheckedInteger) (layout : FrameLayout) (prior : ExpressionFunctions.Prefix) : List Cell :=
  ReadEffects.Footprint.complete layout prior.reads (.integer operand.original.value.term) operand.original.value.entries

def BoundShape (operand : CheckedInteger) : Prop :=
  ReadEffects.Locality.integerScalar operand.original.value.term ∧
    ∀ entry ∈ operand.original.value.entries, ∀ arg ∈ entry.written, ReadEffects.Locality.actualScalar arg.2.value

def componentCells (descriptor : Integer.ArrayDescriptor) (reverse : Bool) : List Cell :=
  (Integer.iterationValues reverse descriptor.bounds.lower descriptor.bounds.upper).map
    fun index => .integer (descriptor.address index)

def Header.reads (layout : FrameLayout) (prior : ExpressionFunctions.Prefix) : Header → List Cell
  | .counted _ lower upper => boundReads lower layout prior ++ boundReads upper layout prior
  | .range _ _ => []
  | .array reverse descriptor => globalCells layout (componentCells descriptor reverse)

def Header.PackageShape : Header → Prop
  | .counted _ lower upper => BoundShape lower ∧ BoundShape upper
  | .range _ _ | .array _ _ => True

theorem bound_agrees {operand : CheckedInteger} {cells : List Cell} {left right : Runtime}
    {schema : StateSchema} {prior : ExpressionFunctions.Prefix}
    (ctx : ParseContext) (layout : FrameLayout) (same : Runtime.Agrees cells left right)
    (valid : prior.Valid schema) (lf : schema.Fits left.shared.globals) (rf : schema.Fits right.shared.globals)
    (shape : BoundShape operand) (covered : ∀ c ∈ boundReads operand layout prior, c ∈ cells) :
    operand.evaluate (callerAt ctx) (prior.bodies right.shared.globals) (right.state layout) =
      operand.evaluate (callerAt ctx) (prior.bodies left.shared.globals) (left.state layout) := by
  have eqn := ReadEffects.Locality.complete_agrees (left.state layout) layout (callerAt ctx)
    operand.original.value.entries (.integer operand.original.value.term) valid lf rf shape.1 shape.2
    (same.shared.mono covered)
  have rightView : ReadEffects.Locality.state (left.state layout) layout right.shared = right.state layout := by
    simp only [ReadEffects.Locality.state, Runtime.state, same.values, same.input, same.inputValid]
  rw [rightView] at eqn
  change (operand.evaluate (callerAt ctx) (prior.bodies right.shared.globals) (right.state layout)).map ScalarFunctions.Value.integer =
    (operand.evaluate (callerAt ctx) (prior.bodies left.shared.globals) (left.state layout)).map ScalarFunctions.Value.integer at eqn
  cases a : operand.evaluate (callerAt ctx) (prior.bodies left.shared.globals) (left.state layout) <;>
    cases b : operand.evaluate (callerAt ctx) (prior.bodies right.shared.globals) (right.state layout) <;>
    simp_all only [Option.map_none, Option.map_some, Option.some.injEq, ScalarFunctions.Value.integer.injEq, reduceCtorEq]

theorem component_agrees {cells layout left right} (same : Runtime.Agrees cells left right)
    (descriptor : Integer.ArrayDescriptor) (reverse : Bool) {component : Int}
    (member : component ∈ Integer.iterationValues reverse descriptor.bounds.lower descriptor.bounds.upper)
    (covered : ∀ c ∈ globalCells layout (componentCells descriptor reverse), c ∈ cells) :
    descriptor.project (right.shared.view layout).integers component =
      descriptor.project (left.shared.view layout).integers component := by
  have slot : (.integer (descriptor.address component) : Cell) ∈ componentCells descriptor reverse :=
    List.mem_map.mpr ⟨component, member, rfl⟩
  have agrees := same.shared.view layout (componentCells descriptor reverse) covered (.integer (descriptor.address component)) slot
  simpa only [Renaming.identity_cell, readCell, ScalarFunctions.Value.integer.injEq, Integer.ArrayDescriptor.project] using agrees

theorem enter_agrees {cells left right} (same : Runtime.Agrees cells left right)
    (layout : FrameLayout) (index : Nat) (value : Int) :
    (enter layout index value left).Agrees cells (enter layout index value right) :=
  ⟨same.shared.write _ _, same.values, same.input, same.inputValid, same.effects⟩

theorem restore_agrees {cells layout index identity left right first second}
    (loc : layout.integers index = Address.local identity)
    (initial : Runtime.Agrees cells left right) (finished : Runtime.Agrees cells first second) :
    (restore layout index left first).Agrees cells (restore layout index right second) := by
  have previous : right.shared.read (layout.place (.integer index)) = left.shared.read (layout.place (.integer index)) := by
    simp only [FrameLayout.place, loc, SharedState.read, initial.shared.locals]
  refine ⟨?_, finished.values, finished.input, finished.inputValid, finished.effects⟩
  change SharedAgreement cells (first.shared.write _ _) (second.shared.write _ _)
  rw [previous]
  exact finished.shared.write _ _

theorem iteration_changes {writes layout index identity body state value result}
    (loc : layout.integers index = Address.local identity)
    (changes : ∀ a b, body a = some b → ChangesOnly writes a.shared.globals b.shared.globals)
    (ran : iteration layout index body state value = some result) :
    ChangesOnly writes state.shared.globals result.shared.globals := by
  obtain ⟨finished, bodyRan, rfl⟩ := Option.map_eq_some_iff.mp ran
  simpa only [enter, restore, SharedState.local_integer_globals _ loc] using changes _ _ bodyRan

theorem run_changes {writes step state result values}
    (changes : ∀ a v b, step a v = some b → ChangesOnly writes a.shared.globals b.shared.globals)
    (ran : run step state values = some result) : ChangesOnly writes state.shared.globals result.shared.globals := by
  induction values generalizing state with
  | nil => cases ran; exact changesOnly_refl _ _
  | cons v rest ih =>
    obtain ⟨next, first, tail⟩ := Option.bind_eq_some_iff.mp ran
    intro cell absent
    exact (ih tail cell absent).trans (changes _ _ _ first cell absent)

theorem Header.changes {ctx env layout index identity header body state result writes}
    (loc : layout.integers index = Address.local identity)
    (changes : ∀ a b, body a = some b → ChangesOnly writes a.shared.globals b.shared.globals)
    (ran : Header.run ctx env layout index body state header = some result) :
    ChangesOnly writes state.shared.globals result.shared.globals := by
  cases header with
  | counted =>
    obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp tail
    exact run_changes (fun _ _ _ found => iteration_changes loc changes found) rest
  | range => exact run_changes (fun _ _ _ found => iteration_changes loc changes found) ran
  | array => exact run_changes (fun _ _ _ found => iteration_changes loc changes found) ran

/-- A pair of successful executions advances through the same finite list.
The invariant is needed at every reached state, including after prior writes. -/
private theorem fold_agrees {cells : List Cell} {invariant : Runtime → Prop}
    {step : Runtime → Int → Option Runtime} {values : List Int}
    (advance : ∀ v ∈ values, ∀ a b, invariant a → step a v = some b → invariant b)
    (paired : ∀ v ∈ values, ∀ a b x y, invariant a → invariant b → Runtime.Agrees cells a b →
      step a v = some x → step b v = some y → x.Agrees cells y)
    {left right first second} (lf : invariant left) (rf : invariant right) (same : Runtime.Agrees cells left right)
    (lrun : run step left values = some first) (rrun : run step right values = some second) : first.Agrees cells second := by
  induction values generalizing left right with
  | nil => cases lrun; cases rrun; exact same
  | cons value vs ih =>
    obtain ⟨a, ha, la⟩ := Option.bind_eq_some_iff.mp lrun
    obtain ⟨b, hb, rb⟩ := Option.bind_eq_some_iff.mp rrun
    exact ih (fun v hv => advance v (List.mem_cons_of_mem _ hv)) (fun v hv => paired v (List.mem_cons_of_mem _ hv))
      (advance _ List.mem_cons_self _ _ lf ha) (advance _ List.mem_cons_self _ _ rf hb)
      (paired _ List.mem_cons_self _ _ _ _ lf rf same ha hb) la rb

private theorem Header.entered {ctx : ParseContext} {before index value} (header : Header)
    (within : header.bounds.Contains value) :
    loopEntry ctx.analysis before index header.bounds = header.entry ctx before index := by
  cases header with
  | counted | range => rfl
  | array reverse descriptor =>
    have nonempty : descriptor.componentBounds.isEmpty = false := Integer.Interval.contains_nonempty within
    simp only [Header.bounds, Header.entry, loopEntry, loopContext, arrayLoopEntry, nonempty, Bool.false_eq_true, ↓reduceIte]

/-- Run the two bodies with the same reached value and restore their common
local binder. Every next invocation starts in a fitting widened outer state. -/
private theorem Header.fold_agrees {ctx inner : ParseContext} {schema : StateSchema} {layout : FrameLayout}
    {before after : Flow} {cells : List Cell} {index identity : Nat} {header : Header}
    {body : Runtime → Option Runtime} {values : List Int} (selectValue : Runtime → Int → Int)
    (frame : layout.Context schema ctx.analysis) (localIndex : layout.integers index = .local identity)
    (analysis : inner.analysis = ctx.analysis.withIndex index header.bounds) (names : inner.names.shape = ctx.names.shape)
    (bodySound : ∀ st : Runtime, st.Fits inner layout schema (header.entry ctx before index) →
      ∃ out, body st = some out ∧ out.Fits inner layout schema after ∧ Progress inner.analysis layout st out)
    (bodyAgree : ∀ a b x y, Runtime.Agrees cells a b → a.Fits inner layout schema (header.entry ctx before index) →
      b.Fits inner layout schema (header.entry ctx before index) → body a = some x → body b = some y → x.Agrees cells y)
    (within : ∀ v ∈ values, ∀ st : Runtime, st.Fits ctx layout schema ⟨before.path, ctx.analysis.widen before.scalars⟩ →
      header.bounds.Contains (selectValue st v))
    (selected : ∀ v ∈ values, ∀ a b, Runtime.Agrees cells a b → selectValue b v = selectValue a v)
    {left right first second} (same : Runtime.Agrees cells left right)
    (lf : left.Fits ctx layout schema before) (rf : right.Fits ctx layout schema before)
    (lrun : Loops.run (fun st v => iteration layout index body st (selectValue st v)) left values = some first)
    (rrun : Loops.run (fun st v => iteration layout index body st (selectValue st v)) right values = some second) :
    first.Agrees cells second := by
  let invariant := fun st : Runtime => st.Fits ctx layout schema ⟨before.path, ctx.analysis.widen before.scalars⟩
  have initial (st : Runtime) (fit : st.Fits ctx layout schema before) : invariant st :=
    ⟨fit.globals, fit.declared, fit.strings, ⟨fit.allowed.1, Integer.Analysis.widen_fits fit.allowed.2 fit.declared⟩, fit.effects⟩
  apply Loops.fold_agrees (invariant := invariant) (step := fun st v => iteration layout index body st (selectValue st v))
    ?_ ?_ (initial _ lf) (initial _ rf) same lrun rrun
  · intro v mem st out fit ran
    have contains := within v mem st fit
    obtain ⟨result, exec, resultFit, progress⟩ := iteration_sound frame localIndex analysis names
      (fun current currentFit => bodySound current ((header.entered contains) ▸ currentFit)) fit contains
    have eqn := Option.some.inj (exec.symm.trans ran)
    subst out
    exact ⟨resultFit.globals, resultFit.declared, resultFit.strings, ⟨progress.path fit.allowed.1, resultFit.allowed.2⟩,
      resultFit.effects⟩
  · intro v mem a b x y af bf ab ar br
    obtain ⟨ax, arun, rfl⟩ := Option.map_eq_some_iff.mp ar
    obtain ⟨by', brun, rfl⟩ := Option.map_eq_some_iff.mp br
    have ae := enter_fits frame localIndex analysis names af (within v mem a af)
    have be := enter_fits frame localIndex analysis names bf (within v mem b bf)
    rw [header.entered (within v mem a af)] at ae
    rw [header.entered (within v mem b bf)] at be
    have boundEq := selected v mem a b ab
    rw [boundEq] at be brun
    exact restore_agrees localIndex ab (bodyAgree _ _ _ _ (enter_agrees ab _ _ _) ae be arun brun)

theorem Header.run_agrees {file : OriginalFile} {ctx inner : ParseContext} {schema : StateSchema} {layout : FrameLayout}
    {env : Statements.Environment} {reference : Frame} {before after : Flow} {cells : List Cell}
    {index identity : Nat} {header : Header} {body : Runtime → Option Runtime}
    (operands : header.Operands file ctx) (checked : header.check ctx (env.functions.bodies reference) before index = true)
    (valid : env.functions.Valid schema)
    (frame : layout.Context schema ctx.analysis) (localIndex : layout.integers index = .local identity)
    (analysis : inner.analysis = ctx.analysis.withIndex index header.bounds) (names : inner.names.shape = ctx.names.shape)
    (shape : header.PackageShape) (covered : ∀ c ∈ header.reads layout env.functions, c ∈ cells)
    (bodySound : ∀ st : Runtime, st.Fits inner layout schema (header.entry ctx before index) →
      ∃ out, body st = some out ∧ out.Fits inner layout schema after ∧ Progress inner.analysis layout st out)
    (bodyAgree : ∀ a b x y, Runtime.Agrees cells a b → a.Fits inner layout schema (header.entry ctx before index) →
      b.Fits inner layout schema (header.entry ctx before index) → body a = some x → body b = some y → x.Agrees cells y)
    {left right first second} (same : Runtime.Agrees cells left right)
    (lf : left.Fits ctx layout schema before) (rf : right.Fits ctx layout schema before)
    (lrun : header.run ctx env layout index body left = some first)
    (rrun : header.run ctx env layout index body right = some second) : first.Agrees cells second := by
  cases header with
  | counted reverse lower upper =>
    have both := Bool.and_eq_true_iff.mp checked
    have permission : (callerAt ctx).Allows before (left.state layout) :=
      ⟨trivial, lf.strings, left.effects.contains .reject, lf.allowed⟩
    have sound := fun id b (hit : env.functions.bodies left.shared.globals id = some b) (f : Flow) =>
      (ExpressionFunctions.Prefix.ready valid).sound lf.globals hit ((callerAt ctx).Allows f)
    have decl := env.functions.bodies_declarations reference left.shared.globals
    obtain ⟨a, lowRead, low⟩ := boundValue operands.1 (of_decide_eq_true both.1) decl sound permission
    obtain ⟨b, highRead, high⟩ := boundValue operands.2 (of_decide_eq_true both.2) decl sound permission
    have lowEq := bound_agrees (operand := lower) ctx layout same valid lf.globals rf.globals shape.1
      (fun c h => covered c (List.mem_append_left _ h))
    have highEq := bound_agrees (operand := upper) ctx layout same valid lf.globals rf.globals shape.2
      (fun c h => covered c (List.mem_append_right _ h))
    simp only [Header.run, lowEq, highEq, lowRead, highRead] at lrun rrun
    exact Header.fold_agrees (header := .counted reverse lower upper) (fun _ v => v) frame localIndex analysis names bodySound bodyAgree
      (fun _ mem _ _ => Integer.loopBounds_contains low high (Integer.iterationValues_contains mem))
      (fun _ _ _ _ _ => rfl) same lf rf lrun rrun
  | range reverse bounds =>
    exact Header.fold_agrees (header := .range reverse bounds) (fun _ v => v) frame localIndex analysis names bodySound bodyAgree
      (fun _ mem _ _ => Integer.loopBounds_contains ((Integer.Interval.singleton_contains _ _).mpr rfl)
        ((Integer.Interval.singleton_contains _ _).mpr rfl) (Integer.iterationValues_contains mem))
      (fun _ _ _ _ _ => rfl) same lf rf lrun rrun
  | array reverse descriptor =>
    have properties := (arrayLoopReady_iff ctx.analysis before index descriptor).mp checked
    exact Header.fold_agrees (header := .array reverse descriptor)
      (fun st v => descriptor.project (st.shared.view layout).integers v) frame localIndex analysis names bodySound bodyAgree
      (fun v mem _ fit => fit.declared _ _ (properties.2.2.2.1 v (Integer.iterationValues_contains mem)))
      (fun _ mem _ _ ab => component_agrees ab descriptor reverse mem covered) same lf rf lrun rrun

end Silver.ScalarFunctions.Occurrence.Mixed.Loops
