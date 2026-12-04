module

public import Silver.ScalarCallMixedStatements
public import Silver.ScalarCallReadEffectCalls
public import Silver.ScalarTextAssignmentEffects
public import Silver.ScalarCallArrayWriteEffects

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Statements
open Packages Predicate ExpressionFunctions

def Statement.footprint (layout : FrameLayout) (prior : Prefix) : Statement → Effects
  | .null | .reject => {}
  | .assignment target rhs =>
    ⟨ReadEffects.Footprint.complete layout prior.reads rhs.expression.term rhs.expression.nested,
      globalCells layout [ScalarProcedures.targetCell target]⟩
  | .arrayAssignment value => value.footprint layout prior
  | .textAssignment value => ⟨value.footprint layout prior, []⟩
  | .output value => ⟨value.footprint layout prior, []⟩

def Block.footprint (layout : FrameLayout) (prior : Prefix) : Block → Effects
  | [] => {}
  | head :: tail => (head.footprint layout prior).merge (Block.footprint layout prior tail)

def Statement.PackageShape : Statement → Prop
  | .null | .reject => True
  | .assignment _ rhs => ReadEffects.Locality.actualScalar rhs.expression.term ∧
    ∀ entry ∈ rhs.expression.nested, ∀ arg ∈ entry.written, ReadEffects.Locality.actualScalar arg.2.value
  -- Array assignments are excluded by the package routine's scalar grammar.
  | .arrayAssignment _ => False
  | .textAssignment value => value.PackageShape
  | .output value => value.PackageShape

private theorem assigned {ctx env layout before target rhs after}
    (ran : (Statement.assignment target rhs).run ctx env layout before = some after) :
    ∃ value, rhs.evaluate ctx (env.functions.bodies before.shared.globals) (before.state layout) = some value ∧
      after = before.write layout target value := by
  obtain ⟨value, read, next⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, wrote⟩ := Option.bind_eq_some_iff.mp next
  exact ⟨value, read, (Option.some.inj wrote).symm⟩

theorem Statement.run_changes {ctx env layout before after item} (ran : Statement.run ctx env layout before item = some after) :
    ChangesOnly (item.footprint layout env.functions).writes before.shared.globals after.shared.globals := by
  cases item with
  | null => cases ran; exact changesOnly_refl _ _
  | reject => cases ran; exact changesOnly_refl _ _
  | assignment target rhs =>
    obtain ⟨value, _, rfl⟩ := assigned ran
    exact before.shared.write_globals layout (ScalarProcedures.targetCell target) value
  | arrayAssignment payload =>
    obtain ⟨pair, evaluated, tail⟩ := Option.bind_eq_some_iff.mp ran
    rcases pair with ⟨target, value⟩
    obtain ⟨_, _, done⟩ := Option.bind_eq_some_iff.mp tail
    cases done
    apply changesOnly_mono _ (before.shared.write_globals layout (ScalarProcedures.targetCell target) value)
    intro cell found
    obtain ⟨written, member, placed⟩ := globalCells_mem.mp found
    have same : written = ScalarProcedures.targetCell target := List.mem_singleton.mp member
    apply globalCells_mem.mpr
    exact ⟨written, same ▸ payload.evaluation_target evaluated, placed⟩
  | textAssignment payload =>
    obtain ⟨_, _, done⟩ := Option.map_eq_some_iff.mp ran
    cases done
    exact changesOnly_refl _ _
  | output payload =>
    obtain ⟨effect, _, done⟩ := Option.map_eq_some_iff.mp ran
    cases done
    exact changesOnly_refl _ _

theorem Block.run_changes {ctx env layout block before after} (ran : Block.run ctx env layout before block = some after) :
    ChangesOnly (Block.footprint layout env.functions block).writes before.shared.globals after.shared.globals := by
  induction block generalizing before with
  | nil => cases ran; exact changesOnly_refl _ _
  | cons head tail ih =>
    obtain ⟨middle, first, rest⟩ := Option.bind_eq_some_iff.mp ran
    exact changesOnly_sequence (Statement.run_changes first) (ih rest)

theorem Statement.run_agrees {ctx env layout item cells left right first second schema}
    (same : Runtime.Agrees cells left right) (prefixValid : env.functions.Valid schema)
    (leftFits : schema.Fits left.shared.globals) (rightFits : schema.Fits right.shared.globals)
    (shape : Statement.PackageShape item) (covered : (item.footprint layout env.functions).CapturedIn cells)
    (lrun : item.run ctx env layout left = some first) (rrun : item.run ctx env layout right = some second) :
    first.Agrees cells second := by
  cases item with
  | null => cases lrun; cases rrun; exact same
  | reject => cases lrun; cases rrun; exact same.emit .reject
  | assignment target rhs =>
    obtain ⟨a, firstRead, rfl⟩ := assigned lrun
    obtain ⟨b, secondRead, rfl⟩ := assigned rrun
    have agree := ReadEffects.Locality.complete_agrees (left.state layout) layout (callerAt ctx)
      rhs.expression.nested rhs.expression.term prefixValid leftFits rightFits shape.1 shape.2
      (same.shared.mono (fun c member => covered c (Or.inl member)))
    have rightView : ReadEffects.Locality.state (left.state layout) layout right.shared = right.state layout := by
      simp only [ReadEffects.Locality.state, Runtime.state, same.values, same.input, same.inputValid]
    rw [rightView] at agree
    change rhs.evaluate ctx (env.functions.bodies right.shared.globals) (right.state layout) =
      rhs.evaluate ctx (env.functions.bodies left.shared.globals) (left.state layout) at agree
    rw [firstRead, secondRead] at agree
    cases Option.some.inj agree
    exact same.write layout target a
  | arrayAssignment => cases shape
  | textAssignment payload =>
    obtain ⟨a, firstRead, firstEq⟩ := Option.map_eq_some_iff.mp lrun
    obtain ⟨b, secondRead, secondEq⟩ := Option.map_eq_some_iff.mp rrun
    have agree := payload.evaluate_agrees ctx (left.state layout) layout prefixValid leftFits rightFits shape
      (same.shared.mono (fun c member => covered c (Or.inl member)))
    have rightView : ReadEffects.Locality.state (left.state layout) layout right.shared = right.state layout := by
      simp only [ReadEffects.Locality.state, Runtime.state, same.values, same.input, same.inputValid]
    rw [rightView] at agree
    change payload.evaluate ctx (env.functions.bodies right.shared.globals) (right.state layout) =
      payload.evaluate ctx (env.functions.bodies left.shared.globals) (left.state layout) at agree
    rw [firstRead, secondRead] at agree
    cases Option.some.inj agree
    cases firstEq
    cases secondEq
    exact ⟨same.shared, congrArg (fun values => Bindings.put values payload.target _) same.values,
      same.input, same.inputValid, same.effects⟩
  | output payload =>
    obtain ⟨a, firstRead, firstEq⟩ := Option.map_eq_some_iff.mp lrun
    obtain ⟨b, secondRead, secondEq⟩ := Option.map_eq_some_iff.mp rrun
    have agree := payload.emit_agrees ctx (left.state layout) layout prefixValid leftFits rightFits shape
      (same.shared.mono (fun c member => covered c (Or.inl member)))
    have rightView : ReadEffects.Locality.state (left.state layout) layout right.shared = right.state layout := by
      simp only [ReadEffects.Locality.state, Runtime.state, same.values, same.input, same.inputValid]
    rw [rightView] at agree
    change payload.emit ctx (env.functions.bodies right.shared.globals) (right.state layout) =
      payload.emit ctx (env.functions.bodies left.shared.globals) (left.state layout) at agree
    rw [firstRead, secondRead] at agree
    cases Option.some.inj agree
    cases firstEq
    cases secondEq
    exact same.emit a

/-- Within the package declaration's scalar grammar, every new nested call
is evaluated with its earlier routine's declared footprint in the reached
private frame. The source execution theorem supplies fit at every step. -/
theorem SourceAt.run_agrees {file ctx catalog lengths before block after cells}
    {env : Environment} {reference : Frame} {layout : FrameLayout} {schema : StateSchema}
    (source : SourceAt file ctx catalog (env.functions.bodies reference) lengths before block after)
    (readers : ReaderFacts file ctx catalog (env.functions.bodies reference) lengths)
    (prefixValid : env.functions.Valid schema) (valid : schema.Valid) (frame : layout.Context schema ctx.analysis)
    (shapes : ∀ item ∈ block, Statement.PackageShape item)
    (covered : (Block.footprint layout env.functions block).CapturedIn cells)
    {left right : Runtime} (same : Runtime.Agrees cells left right)
    (leftFits : left.Fits ctx layout schema (ctx.flow before.scan.facts))
    (rightFits : right.Fits ctx layout schema (ctx.flow before.scan.facts)) :
    ∃ first second, Block.run ctx env layout left block = some first ∧
      Block.run ctx env layout right block = some second ∧ first.Agrees cells second := by
  induction source generalizing left right with
  | nil => exact ⟨left, right, rfl, rfl, same⟩
  | cons step _ ih =>
    obtain ⟨_, l, _, _, lrun, lf⟩ := step.checked_run readers prefixValid valid frame leftFits
    obtain ⟨_, r, _, _, rrun, rf⟩ := step.checked_run readers prefixValid valid frame rightFits
    have next := Statement.run_agrees same prefixValid leftFits.globals rightFits.globals
      (shapes _ List.mem_cons_self) covered.left lrun rrun
    obtain ⟨a, b, arun, brun, final⟩ := ih (fun i hit => shapes i (List.mem_cons_of_mem _ hit)) covered.right next lf rf
    exact ⟨a, b, by simp [Block.run, lrun, arun], by simp [Block.run, rrun, brun], final⟩

end Silver.ScalarFunctions.Occurrence.Mixed.Statements
