module

public import Silver.ScalarArrayAssignmentOperands
public import Silver.ScalarCallMixedStatements

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Assignments.Native
open Compose Predicate ApplicationPackages PackageBindings ScalarExpression.Native ScalarReadEffects

def Kind.basic : Kind → BasicKind | .integer => .scalarAssignment | .boolean => .booleanAssignment

noncomputable def scalarReaders {file : OriginalFile} (s : ArrayWriteNative.Sources file) : Readers file.prefixBytes :=
  originalReaders file ParseContext.flow s.bodies (s.lengths [])

private theorem value_progress {text : Source} (k : Kind) (read : Readers text)
    (ctx : ParseContext) (catalog : Visibility.Catalog) (before : ApplicationScan)
    (ok : ((implementation k).execute read ctx catalog before).scan.position ≠ 0) :
    before.scan.position < (k.value read ctx catalog before.scan).after := by
  let t := k.target text ctx before.scan.position
  let v := k.value read ctx catalog before.scan
  have kind : (implementation k).kind = k := by cases k <;> rfl
  have pass : (implementation k).tests.any (Guard.eval k ctx before.scan t v) = false := by
    apply Bool.eq_false_iff.mpr
    intro denied
    apply ok
    unfold Body.execute Body.apply
    simp only [kind]
    rw [ite_eq_left denied]
    rfl
  have checked : Guard.noProgress ∈ (implementation k).tests := by
    cases k <;> exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have valid := Bool.eq_false_iff.mpr (List.any_eq_false.mp pass .noProgress checked)
  exact Nat.lt_of_not_ge (of_decide_eq_false valid)

private theorem assignment_range {file : OriginalFile} {scan : BodyScan}
    (start : file.first ≤ scan.position) (bound : scan.position ≤ file.prefixBytes.length + 1)
    (present : scalarAssignmentStart file.prefixBytes scan ≠ 0) :
    file.first ≤ scalarAssignmentStart file.prefixBytes scan ∧ scalarAssignmentStart file.prefixBytes scan ≤ file.prefixBytes.length + 1 := by
  let first := skipAt file.prefixBytes scan.position
  let after := nameAfter file.prefixBytes first
  change fixedAfter file.prefixBytes after ":=" false ≠ 0 at present
  have name := Expressions.model_name_advances file.prefixBytes first (fixedAfter_nonzero present)
  have skip := skipAt_advances file.prefixBytes scan.position bound (Nat.ne_of_gt name.1)
  have step := Expressions.model_fixed_advances file.prefixBytes after ":=" false
    (Expressions.model_name_valid file.prefixBytes first) (by decide) present
  exact ⟨Nat.le_trans start (Nat.le_trans skip (Nat.le_of_lt (Nat.lt_trans name.2 step))), fixedAfter_result_bound _ _ _ _ (by decide)⟩

private theorem integer_kind {text ctx scan} (selected : Basic.kind text ctx scan = .scalarAssignment) :
    scalarTarget text ctx scan.position ≠ 0 := by
  dsimp only [Basic.kind] at selected
  cases arrayKind : Basic.Guard.eval text ctx scan .booleanArray <;>
    simp [arrayKind] at selected <;> repeat' (first | contradiction | split at selected)
  all_goals exact of_decide_eq_true (by assumption : Basic.Guard.eval text ctx scan .scalar = true)

private theorem boolean_kind {text ctx scan} (selected : Basic.kind text ctx scan = .booleanAssignment) :
    scalarTarget text ctx scan.position = 0 ∧ ¬(ctx.pure = false ∧ arrayTarget text ctx scan.position ≠ 0) ∧
      booleanTarget text ctx scan.position ≠ 0 := by
  dsimp only [Basic.kind] at selected
  cases arrayKind : Basic.Guard.eval text ctx scan .booleanArray <;>
    simp [arrayKind] at selected <;> repeat' (first | contradiction | split at selected)
  all_goals
    have noScalar : ¬Basic.Guard.eval text ctx scan .scalar = true := by assumption
    have noArray : ¬Basic.Guard.eval text ctx scan .array = true := by assumption
    have yes : Basic.Guard.eval text ctx scan .boolean = true := by assumption
    refine ⟨Classical.not_not.mp (fun present => noScalar (decide_eq_true present)), ?_, of_decide_eq_true yes⟩
    rintro ⟨impure, array⟩
    apply noArray
    change (!ctx.pure && decide (arrayTarget text ctx scan.position ≠ 0)) = true
    simp [impure, array]

attribute [local irreducible] reachedSource checkAt

private theorem source_rhs {file : OriginalFile} (s : ArrayWriteNative.Sources file) (ctx : ParseContext)
    (catalog : Visibility.Catalog) (before : ApplicationScan) (k : Kind)
    (start : file.first ≤ before.scan.position) (bound : before.scan.position ≤ file.prefixBytes.length + 1)
    (selected : Basic.kind file.prefixBytes ctx before.scan = k.basic)
    (positive : (k.value (scalarReaders s) ctx catalog before.scan).after ≠ 0) :
    let p := scalarAssignmentStart file.prefixBytes before.scan
    let r := reachedSource file ctx catalog ⟨0,0⟩ ctx.flow (s.bodies catalog) (s.lengths [] ctx)
    ∃ rhs, RhsSourceKind rhs = k ∧ k.basic = Basic.assignmentKind rhs ∧
      file.first ≤ p ∧ p ≤ file.prefixBytes.length + 1 ∧ At file ctx r ctx.flow (s.bodies catalog) before.scan rhs := by
  let p := scalarAssignmentStart file.prefixBytes before.scan
  let r := reachedSource file ctx catalog ⟨0,0⟩ ctx.flow (s.bodies catalog) (s.lengths [] ctx)
  let facts := before.scan.facts
  let origin : ReadEffects.Context := ⟨ctx, catalog, none⟩
  let b := s.bodies catalog
  let g := r.integer .allElements facts
  cases k with
  | integer =>
    change (integerResult origin b (ctx.flow facts) (g.read p)).after ≠ 0 at positive
    have live : p ≠ 0 := by
      intro zero
      rw [zero] at positive
      have fail := ArrayWriteNative.integer_zero (file := file) ctx catalog NativeInput.ordinary facts ctx.flow b (s.lengths [] ctx)
      exact positive (congrArg (fun v : FullResult => v.after) fail)
    have range := assignment_range start bound live
    obtain ⟨v, written⟩ := OutputStatement.integer_at g origin b (ctx.flow facts) range.2 positive
    exact ⟨.integer ⟨v,_⟩, rfl, rfl, range.1, range.2, .integer (integer_kind selected) written.source written.inferred⟩
  | boolean =>
    let raw := fun n => (scalarReaders s).boolean ctx n facts catalog
    change (raw p).1.after ≠ 0 at positive
    have live : p ≠ 0 := by
      intro zero
      rw [zero] at positive
      exact positive (ArrayWriteNative.condition_zero (file := file) ctx catalog NativeInput.ordinary facts ctx.flow b (s.lengths [] ctx))
    have range := assignment_range start bound live
    have priority := boolean_kind selected
    cases value : (r.condition .allElements).read facts p with
    | none =>
      apply False.elim (positive ?_)
      change (match (r.condition .allElements).read facts p with
        | none => (invalidCondition facts, noReads)
        | some v => (v.result, ReadEffects.complete origin (.boolean v.original.value.term) v.original.value.entries)).1.after = 0
      rw [value]
      rfl
    | some v =>
      exact ⟨.boolean v, rfl, rfl, range.1, range.2, .boolean priority.1 priority.2.1 priority.2.2
        (((r.condition .allElements).recognizes range.2).mp value)⟩

/-- Recover the original scalar assignment and its exact statement successor,
including a call-rooted RHS, from the native arm's successful execution. -/
theorem step_of_dispatch {file : OriginalFile} (s : ArrayWriteNative.Sources file)
    (ctx : Predicate.Native.Context) (catalog : Visibility.Catalog) (before : ApplicationScan) (k : Kind)
    (other : BasicKind → Basic.Outcome)
    (start : file.first ≤ before.scan.position) (bound : before.scan.position ≤ file.prefixBytes.length + 1)
    (compatible : ScalarMetadata.OverlayCompatible ctx.model.scalarNames ctx.model.declarationCount before.scan.facts)
    (path : before.scan.facts.path.Bounded) (present : before.scan.position ≠ 0)
    (selected : Basic.kind file.prefixBytes ctx.model before.scan = k.basic)
    (accepted : (Basic.dispatchBody ctx catalog (scalarReaders s) before other).scan.position ≠ 0) :
    ∃ rhs, Statements.StepAt file ctx.model catalog (s.bodies catalog) (s.lengths [] ctx.model) before
      (.assignment (functionAssignmentTarget file.prefixBytes ctx.model before.scan) rhs)
      (Basic.dispatchBody ctx catalog (scalarReaders s) before other) := by
  let raw := (implementation k).execute (scalarReaders s) ctx.model catalog before
  have equation : Basic.dispatchBody ctx catalog (scalarReaders s) before other = Basic.finish file.prefixBytes before raw := by
    cases k <;> simp only [Basic.dispatchBody, present, ↓reduceIte, Basic.selected_kind, selected, Kind.basic, raw]
  rw [equation] at accepted ⊢
  unfold Basic.finish at accepted
  dsimp only at accepted
  split at accepted
  · exact False.elim (accepted rfl)
  rename_i later
  have advanced : before.scan.position < (bodyToken file.prefixBytes raw.scan (.symbol ";")).position := Nat.lt_of_not_ge later
  have parsed : raw.scan.position ≠ 0 := fixedAfter_nonzero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advanced))
  have value := value_progress k (scalarReaders s) ctx.model catalog before parsed
  obtain ⟨rhs, originalKind, sourceKind, started, bounded, read⟩ := source_rhs s ctx.model catalog before k start bound selected
    (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) value))
  have source := original_assignment (model := ParseContext.flow) (bodies := s.bodies) (lengths := s.lengths [])
    (input := before) bounded read
  rw [originalKind] at source
  change raw = rhs.finish file.prefixBytes ctx.model catalog before at source
  rw [source] at parsed advanced ⊢
  have scan : (rhs.finish file.prefixBytes ctx.model catalog before).scan = rhs.scan file.prefixBytes ctx.model before.scan := by
    unfold Rhs.finish
    dsimp only
    split <;> rfl
  rw [scan] at parsed advanced
  exact ⟨rhs, .assignment present (selected.trans sourceKind) read started bounded compatible path parsed advanced⟩

end Silver.ScalarFunctions.Occurrence.Mixed.Assignments.Native
