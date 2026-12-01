module

public import Silver.ScalarCallConditionalComposition
public import Silver.ScalarCallMixedStatementLocality

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlBlocks
open Predicate Packages ApplicationPackages Statements

def guardFootprint (arm : Control.Arm) (layout : FrameLayout) (prior : ExpressionFunctions.Prefix) : Effects :=
  ⟨ReadEffects.Footprint.complete layout prior.reads (.boolean arm.condition.original.value.term)
    arm.condition.original.value.entries, []⟩

def Block.footprint (layout : FrameLayout) (prior : ExpressionFunctions.Prefix) : Block → Effects
  | .empty => {}
  | .basic head rest => (head.footprint layout prior).merge (rest.footprint layout prior)
  | .conditional arm yes no rest => (guardFootprint arm layout prior).merge
      (((yes.footprint layout prior).merge (no.footprint layout prior)).merge (rest.footprint layout prior))

def GuardShape (arm : Control.Arm) : Prop :=
  ReadEffects.Locality.booleanScalar arm.condition.original.value.term ∧
    ∀ entry ∈ arm.condition.original.value.entries, ∀ value ∈ entry.written,
      ReadEffects.Locality.actualScalar value.2.value

def Block.PackageShape : Block → Prop
  | .empty => True
  | .basic head rest => head.PackageShape ∧ rest.PackageShape
  | .conditional arm yes no rest => GuardShape arm ∧ yes.PackageShape ∧ no.PackageShape ∧ rest.PackageShape

theorem guard_agrees {arm : Control.Arm} {cells : List Cell} {left right : Runtime}
    {schema : StateSchema} {prior : ExpressionFunctions.Prefix}
    (same : Runtime.Agrees cells left right) (ctx : ParseContext) (layout : FrameLayout)
    (valid : prior.Valid schema) (leftFits : schema.Fits left.shared.globals) (rightFits : schema.Fits right.shared.globals)
    (shape : GuardShape arm) (covered : (guardFootprint arm layout prior).CapturedIn cells) :
    arm.choose ctx (prior.bodies right.shared.globals) (right.state layout) =
      arm.choose ctx (prior.bodies left.shared.globals) (left.state layout) := by
  have agree := ReadEffects.Locality.complete_agrees (left.state layout) layout (callerAt ctx)
    arm.condition.original.value.entries (.boolean arm.condition.original.value.term)
    valid leftFits rightFits shape.1 shape.2 (same.shared.mono (fun c member => covered c (Or.inl member)))
  have rightView : ReadEffects.Locality.state (left.state layout) layout right.shared = right.state layout := by
    simp only [ReadEffects.Locality.state, Runtime.state, same.values, same.input, same.inputValid]
  rw [rightView] at agree
  change (arm.choose ctx (prior.bodies right.shared.globals) (right.state layout)).map ScalarFunctions.Value.boolean =
    (arm.choose ctx (prior.bodies left.shared.globals) (left.state layout)).map ScalarFunctions.Value.boolean at agree
  cases a : arm.choose ctx (prior.bodies left.shared.globals) (left.state layout) <;>
    cases b : arm.choose ctx (prior.bodies right.shared.globals) (right.state layout) <;>
    simp_all only [Option.map_none, Option.map_some, Option.some.injEq, ScalarFunctions.Value.boolean.injEq, reduceCtorEq]

theorem Block.run_changes {ctx env layout before after code}
    (ran : Block.run ctx env layout before code = some after) :
    ChangesOnly (code.footprint layout env.functions).writes before.shared.globals after.shared.globals := by
  induction code generalizing before after with
  | empty => cases ran; exact changesOnly_refl _ _
  | basic head rest ih =>
    obtain ⟨next, headRun, tailRun⟩ := Option.bind_eq_some_iff.mp ran
    exact changesOnly_sequence (Statements.Statement.run_changes headRun) (ih tailRun)
  | conditional arm yes no rest ihYes ihNo ihTail =>
    change ChangesOnly
      (((yes.footprint layout env.functions).writes ++ (no.footprint layout env.functions).writes) ++
        (rest.footprint layout env.functions).writes) before.shared.globals after.shared.globals
    obtain ⟨truth, _, tail⟩ := Option.bind_eq_some_iff.mp ran
    cases truth with
    | false =>
      obtain ⟨next, branchRun, restRun⟩ := Option.bind_eq_some_iff.mp tail
      exact changesOnly_sequence
        (changesOnly_mono (fun _ hit => List.mem_append_right _ hit) (ihNo branchRun)) (ihTail restRun)
    | true =>
      obtain ⟨next, branchRun, restRun⟩ := Option.bind_eq_some_iff.mp tail
      exact changesOnly_sequence
        (changesOnly_mono (fun _ hit => List.mem_append_left _ hit) (ihYes branchRun)) (ihTail restRun)

private theorem selectedFits {file ctx catalog scan arm}
    {env : Statements.Environment} {reference : Frame} {layout : FrameLayout} {schema : StateSchema}
    (source : Control.Original file ctx catalog (fun f => ctx.flow f) (env.functions.bodies reference) scan arm)
    (prefixValid : env.functions.Valid schema) {state : Runtime}
    (fits : state.Fits ctx layout schema (ctx.flow scan.scan.facts)) :
    ∃ truth, arm.choose ctx (env.functions.bodies state.shared.globals) (state.state layout) = some truth ∧
      state.Fits ctx layout schema (ctx.flow (outcome arm.condition.result truth)) := by
  have permission : (callerAt ctx).Allows (ctx.flow scan.scan.facts) (state.state layout) :=
    ⟨trivial, fits.strings, state.effects.contains .reject, fits.allowed⟩
  obtain ⟨truth, evaluated, selected⟩ := source.selectedFlow
    (env.functions.bodies_declarations reference state.shared.globals)
    (fun _ _ hit _ => (ExpressionFunctions.Prefix.ready prefixValid).sound fits.globals hit _) permission fits.allowed
  exact ⟨truth, evaluated, fits.globals, fits.declared, fits.strings, selected, fits.effects⟩

/-- Equal captured inputs select the same branches, including nested calls in
the guard. Each selected child preserves the package frame relation, and the
joined continuation receives the actually reached runtime state. -/
theorem Composition.run_agrees {file ctx catalog lengths before code after cells}
    {env : Statements.Environment} {reference : Frame} {layout : FrameLayout} {schema : StateSchema}
    (source : Composition file ctx catalog (env.functions.bodies reference) lengths before code after)
    (readers : Statements.ReaderFacts file ctx catalog (env.functions.bodies reference) lengths)
    (prefixValid : env.functions.Valid schema) (valid : schema.Valid) (frame : layout.Context schema ctx.analysis)
    (shape : code.PackageShape) (covered : (code.footprint layout env.functions).CapturedIn cells)
    {left right : Runtime} (same : Runtime.Agrees cells left right)
    (leftFits : left.Fits ctx layout schema (ctx.flow before.scan.facts))
    (rightFits : right.Fits ctx layout schema (ctx.flow before.scan.facts)) :
    ∃ first second, code.run ctx env layout left = some first ∧ code.run ctx env layout right = some second ∧
      first.Fits ctx layout schema (ctx.flow after.scan.facts) ∧
      second.Fits ctx layout schema (ctx.flow after.scan.facts) ∧ first.Agrees cells second := by
  induction source generalizing left right with
  | empty => exact ⟨left, right, rfl, rfl, leftFits, rightFits, same⟩
  | basic head _ ih =>
    obtain ⟨_, a, _, _, arun, afit⟩ := head.checked_run readers prefixValid valid frame leftFits
    obtain ⟨_, b, _, _, brun, bfit⟩ := head.checked_run readers prefixValid valid frame rightFits
    have next := Statements.Statement.run_agrees same prefixValid leftFits.globals rightFits.globals
      shape.1 covered.left arun brun
    obtain ⟨first, second, lrun, rrun, lf, rf, final⟩ := ih shape.2 covered.right next afit bfit
    exact ⟨first, second, by simp [Block.run, arun, lrun], by simp [Block.run, brun, rrun], lf, rf, final⟩
  | @conditional before testInput yesAfter noInput noAfter joined after arm yes no rest
      guard incoming positive negative falseInput join tail ihYes ihNo ihTail =>
    have firstFit : left.Fits ctx layout schema (ctx.flow testInput.scan.facts) := incoming.symm ▸ leftFits
    have secondFit : right.Fits ctx layout schema (ctx.flow testInput.scan.facts) := incoming.symm ▸ rightFits
    obtain ⟨a, arun, afit⟩ := selectedFits guard prefixValid firstFit
    obtain ⟨b, brun, bfit⟩ := selectedFits guard prefixValid secondFit
    have agrees := guard_agrees same ctx layout prefixValid leftFits.globals rightFits.globals shape.1 covered.left
    rw [arun, brun] at agrees
    have equal : b = a := Option.some.inj agrees
    subst b
    cases a with
    | false =>
      have af : left.Fits ctx layout schema (ctx.flow noInput.scan.facts) := by rw [falseInput]; exact afit
      have bf : right.Fits ctx layout schema (ctx.flow noInput.scan.facts) := by rw [falseInput]; exact bfit
      obtain ⟨x, y, xrun, yrun, xf, yf, xy⟩ := ihNo shape.2.2.1 covered.right.left.right same af bf
      have xJoined : x.Fits ctx layout schema (ctx.flow joined.scan.facts) := by
        rw [join]; exact ⟨xf.globals, xf.declared, xf.strings, Flow.join_right xf.allowed, xf.effects⟩
      have yJoined : y.Fits ctx layout schema (ctx.flow joined.scan.facts) := by
        rw [join]; exact ⟨yf.globals, yf.declared, yf.strings, Flow.join_right yf.allowed, yf.effects⟩
      obtain ⟨first, second, lrun, rrun, lf, rf, final⟩ := ihTail shape.2.2.2 covered.right.right xy xJoined yJoined
      exact ⟨first, second, by simp [Block.run, arun, xrun, lrun], by simp [Block.run, brun, yrun, rrun], lf, rf, final⟩
    | true =>
      have af : left.Fits ctx layout schema (ctx.flow arm.thenInput.scan.facts) := by rw [guard.checked.2.1]; exact afit
      have bf : right.Fits ctx layout schema (ctx.flow arm.thenInput.scan.facts) := by rw [guard.checked.2.1]; exact bfit
      obtain ⟨x, y, xrun, yrun, xf, yf, xy⟩ := ihYes shape.2.1 covered.right.left.left same af bf
      have xJoined : x.Fits ctx layout schema (ctx.flow joined.scan.facts) := by
        rw [join]; exact ⟨xf.globals, xf.declared, xf.strings, Flow.join_left xf.allowed, xf.effects⟩
      have yJoined : y.Fits ctx layout schema (ctx.flow joined.scan.facts) := by
        rw [join]; exact ⟨yf.globals, yf.declared, yf.strings, Flow.join_left yf.allowed, yf.effects⟩
      obtain ⟨first, second, lrun, rrun, lf, rf, final⟩ := ihTail shape.2.2.2 covered.right.right xy xJoined yJoined
      exact ⟨first, second, by simp [Block.run, arun, xrun, lrun], by simp [Block.run, brun, yrun, rrun], lf, rf, final⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlBlocks
