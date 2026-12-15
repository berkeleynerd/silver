module

public import Silver.ScalarControlOrdinarySourceTrace
public import Silver.ScalarControlApplicationSourceReading

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Compose Predicate Packages ApplicationPackages ControlBlocks

/-- Alternative_Body can begin its semantic block after ELSE. The trace
always begins on the actual ELSE/ELSIF/END dispatcher input. -/
def SourceResult {file} (p : OriginalBody file) (site : Invocation) (after : ApplicationScan) : Prop :=
  ∃ code, SourceTree.Trace (sourceStep p) site code ∧
    match site.routine with
    | .alternative => ∃ start, branchState start = branchState site.before ∧
        SourceBlock p site.scope site.before.allowProcedureCalls start after code
    | _ => SourceBlock p site.scope site.before.allowProcedureCalls site.before after code

def SourceCalls {file} (p : OriginalBody file) (run : BodyReader) : Prop :=
  ∀ routine scope before, p.Local scope → p.Entry scope before → routine.Selected scope before →
    (run routine scope before).scan.position ≠ 0 → SourceResult p ⟨routine, scope, before⟩ (run routine scope before)

private theorem chosen_guard {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    (place : p.Local scope) (run : BodyReader) {word : String} (nonempty : word.toList ≠ [])
    (found : fixedAfter scope.text before.scan.position word true ≠ 0)
    (opened : before.scan.position < (arm (p.recursive run) scope before word).positive.scan.position) :
    let calls := p.recursive run
    let a := arm calls scope before word
    ∃ guard, guardNode p calls scope before word =
        some (.conditional guard ⟨.read .arm, scope, a.positive⟩ ⟨.alternative, scope, a.negative⟩) ∧
      Control.Original file scope.ctx scope.catalog scope.ctx.flow (p.sources.bodies scope.catalog) a.tested guard ∧
      guard.thenInput = a.positive ∧ a.negative.scan.facts = guard.condition.whenFalse := by
  let calls := p.recursive run
  let a := arm calls scope before word
  let g := (reachedSource file scope.ctx scope.catalog ⟨0,0⟩ scope.ctx.flow (p.sources.bodies scope.catalog)
    (p.sources.lengths [] scope.ctx)).condition .allElements
  have tested : p.Entry scope a.tested := entry.token place.role nonempty found
  have raw : a.condition = Guard.projected scope.ctx scope.catalog g a.tested := Guard.native_projection ..
  have input : a.positive = Guard.branch file.prefixBytes a.tested a.condition := by rw [← entry.text]; rfl
  have present : (Guard.branch file.prefixBytes a.tested a.condition).scan.position ≠ 0 :=
    input ▸ Nat.ne_of_gt (Nat.zero_lt_of_lt opened)
  cases read : g.read a.tested.scan.facts a.tested.scan.position with
  | none =>
    simp only [Guard.projected, read] at raw
    rw [raw] at present
    exact False.elim (present rfl)
  | some r =>
    simp only [Guard.projected, read] at raw
    have typed := entry.readers.readers.condition .allElements tested.started tested.bounded tested.compatible tested.path
      ((g.recognizes tested.bounded).mp read)
    let armValue : Control.Arm := ⟨r, Control.thenInput file.prefixBytes scope.ctx scope.catalog a.tested r⟩
    have matchInput : armValue.thenInput = a.positive := by rw [input, raw]; rfl
    have progressed := Expressions.model_fixed_advances file.prefixBytes r.original.after "then" true
      typed.bounded (by decide) (show armValue.thenInput.scan.position ≠ 0 from matchInput.symm ▸ Nat.ne_of_gt (Nat.zero_lt_of_lt opened))
    have advances : a.tested.scan.position < armValue.thenInput.scan.position := Nat.lt_trans typed.progress progressed
    have picked : Control.reached file scope.ctx scope.catalog scope.ctx.flow (p.sources.bodies scope.catalog)
        (p.sources.lengths [] scope.ctx) a.tested = some armValue := by
      change Control.readArm _ _ _ g _ = _
      simp only [Control.readArm, read, bind, Option.bind_some, ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_of_lt typed.progress))]
      exact ite_eq_right (Nat.not_le_of_gt advances)
    refine ⟨armValue, ?_, ⟨typed, rfl, advances⟩, matchInput, (congrArg ConditionResult.whenFalse (congrArg Prod.fst raw))⟩
    change (Control.reached file scope.ctx scope.catalog scope.ctx.flow (p.sources.bodies scope.catalog)
      (p.sources.lengths [] scope.ctx) a.tested).bind _ = _
    rw [picked]; rfl

/-- Both the predicate and its children are chosen at the post-keyword,
post-THEN and false-branch cursors of this invocation. -/
theorem source_arm {file p run scope before} (sound : OriginalBody.SoundCalls (file := file) p run)
    (prior : SourceCalls p run) (place : p.Local scope) (entry : p.Entry scope before)
    (word : String) (nonempty : word.toList ≠ []) (found : fixedAfter scope.text before.scan.position word true ≠ 0)
    (opening : before.scan.position < (arm (p.recursive run) scope before word).positive.scan.position)
    (advanced : before.scan.position < (arm (p.recursive run) scope before word).yes.scan.position)
    (positive : (arm (p.recursive run) scope before word).no.scan.position ≠ 0) :
    let calls := p.recursive run
    let a := arm calls scope before word
    ∃ guard yes no, guardNode p calls scope before word =
        some (.conditional guard ⟨.read .arm, scope, a.positive⟩ ⟨.alternative, scope, a.negative⟩) ∧
      SourceTree.Trace (sourceStep p) ⟨.read .arm, scope, a.positive⟩ yes ∧
      SourceTree.Trace (sourceStep p) ⟨.alternative, scope, a.negative⟩ no ∧
      ∀ final : ApplicationScan, branchState final = branchState a.joined →
        SourceBlock p scope before.allowProcedureCalls before final (.conditional guard yes no .empty) := by
  let calls := p.recursive run
  let a := arm calls scope before word
  obtain ⟨g, node, original, thenInput, falsePath⟩ := chosen_guard entry place run nonempty found opening
  have facts : p.Effects scope before a := entry.guard place.role calls nonempty found opening
  have live := Nat.ne_of_gt (Nat.zero_lt_of_lt advanced)
  have yes := sound (.read .arm) scope a.positive place facts.2.1 trivial live
  have entered := facts.2.2 (Nat.le_of_lt advanced) yes.returned.bounded
  obtain ⟨y, left, good⟩ := prior (.read .arm) scope a.positive place facts.2.1 trivial live
  obtain ⟨n, right, start, eqn, other⟩ := prior .alternative scope a.negative place entered trivial positive
  have onYes : SourceBlock p scope before.allowProcedureCalls a.positive a.yes y := good
  have onNo : SourceBlock p scope before.allowProcedureCalls start a.no n := by
    have flag : a.negative.allowProcedureCalls = before.allowProcedureCalls := yes.returned.flag
    rw [← flag]; exact other
  refine ⟨g, y, n, node, left, right, ?_⟩
  intro final equal
  have armSource := onYes.source
  rw [← thenInput] at armSource
  have joined := (congrArg (fun f : ActiveFlow => scope.ctx.flow f) (congrArg Prod.fst equal)).trans (a.join_flow scope.ctx)
  have guardOutput := congrArg (fun s : ApplicationScan => s.scan.outputOnInvalid) original.input
  exact ⟨.conditional original rfl armSource onNo.source ((congrArg Prod.fst eqn).trans falsePath) joined
    (.ofBranches guardOutput rfl (congrArg Prod.snd eqn) (congrArg Prod.snd equal)) .empty,
    p.choice_traits g onYes.traits onNo.traits⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
