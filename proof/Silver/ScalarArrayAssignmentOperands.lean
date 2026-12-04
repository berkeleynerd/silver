module

public import Silver.ScalarBooleanArrayAssignmentNative
public import Silver.ScalarCallArrayWriteReading

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ArrayWriteNative
open Compose Predicate ApplicationPackages PackageBindings ScalarReadEffects ScalarExpression.Native

/-- The same physical initializer snapshot selects the expression flow and
length grammar. Every read made by the two assignment bodies uses the empty
snapshot and the incoming executable flow. -/
structure Sources (file : OriginalFile) where
  bodies : Visibility.Catalog → Bodies
  model : ArrayBindings.Initials → ParseContext → ActiveFlow → Flow
  lengths : ArrayBindings.Initials → ParseContext → ConditionGrammar file.prefixBytes

noncomputable def Sources.readers {file} (s : Sources file) : Readers file.prefixBytes where
  integer ctx p facts catalog policy initials :=
    (NativeInput.callsAt file ctx catalog policy facts (s.model initials ctx) (s.bodies catalog) (s.lengths initials ctx)).integer p
  condition ctx p facts catalog :=
    (NativeInput.callsAt file ctx catalog NativeInput.ordinary facts (s.model [] ctx) (s.bodies catalog) (s.lengths [] ctx)).boolean p

def inputAt (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog) (before : ApplicationScan) : Input :=
  ⟨file.prefixBytes, ctx, catalog, before⟩

def resultOf (e : ReadEffects.Context) (v : CheckedInteger) : FullResult :=
  ⟨⟨v.original.after, v.bounds, v.original.value.term.readCount, v.original.value.term.sourceStatic e.names.scalarNames⟩,
    ReadEffects.complete e (.integer v.original.value.term) v.original.value.entries⟩

/-- Invert the original full Integer projection at a successful call. The
operand, interval, budget and complete read mask all come from that one call. -/
theorem original_integer {text : Source} (g : Grammar text IntegerOperand) (e : ReadEffects.Context) (static : Bodies)
    (flow : Flow) (p : Nat) (positive : (integerResult e static flow (g.read p)).after ≠ 0) :
    ∃ v : CheckedInteger, checkInteger g (callerAt e.names) static p flow = some v ∧
      g.read p = some v.original ∧ v.original.value.term.readCount ≤ ScalarExpression.maxOperands ∧
      integerResult e static flow (g.read p) = resultOf e v := by
  cases found : g.read p with
  | none => exact False.elim (positive (by rw [found]; rfl))
  | some original =>
    by_cases rejected : original.after = 0 ∨ original.value.term.readCount > ScalarExpression.maxOperands
    · exact False.elim (positive (by simp [found, integerResult, rejected, fullInvalid, ScalarExpression.invalid]))
    · have accepted := not_or.mp rejected
      cases inferred : original.value.term.infer
          (checkAt (expressionActualOps (callerAt e.names)) original.value.entries static) flow with
      | none => exact False.elim (positive (by simp [found, integerResult, rejected, inferred, fullInvalid, ScalarExpression.invalid]))
      | some bounds =>
        refine ⟨⟨original, bounds⟩, ?_, rfl, Nat.le_of_not_gt accepted.2, ?_⟩
        · simp [checkInteger, found, inferred]
        · exact integerResult_read e static flow original bounds accepted.1 (Nat.le_of_not_gt accepted.2) inferred

theorem integer_zero {file : OriginalFile} (ctx catalog policy facts model static lengths) :
    (NativeInput.callsAt file ctx catalog policy facts model static lengths).integer 0 = fullInvalid := by
  rfl

theorem condition_zero {file : OriginalFile} (ctx catalog policy facts model static lengths) :
    ((NativeInput.callsAt file ctx catalog policy facts model static lengths).boolean 0).1.after = 0 := by
  rfl

theorem index_range {file : OriginalFile} {before : BodyScan}
    (started : file.first ≤ before.position) (bounded : before.position ≤ file.prefixBytes.length + 1)
    (opened : arrayIndexStart file.prefixBytes before ≠ 0) :
    file.first ≤ arrayIndexStart file.prefixBytes before ∧
      arrayIndexStart file.prefixBytes before ≤ file.prefixBytes.length + 1 := by
  let text := file.prefixBytes
  let first := skipAt text before.position
  let after := nameAfter text first
  change fixedAfter text after "(" false ≠ 0 at opened
  have name := Expressions.model_name_advances text first (fixedAfter_nonzero opened)
  have skipped := skipAt_advances text before.position bounded (Nat.ne_of_gt name.1)
  have next := Expressions.model_fixed_advances text after "(" false (Expressions.model_name_valid text first) (by decide) opened
  exact ⟨Nat.le_trans started (Nat.le_trans skipped (Nat.le_of_lt (Nat.lt_trans name.2 next))),
    fixedAfter_result_bound text _ "(" false (by decide)⟩

theorem value_range {file : OriginalFile} {index : FullResult}
    (started : file.first ≤ index.after) (bounded : index.after ≤ file.prefixBytes.length + 1)
    (assigned : valueStart file.prefixBytes index ≠ 0) :
    file.first ≤ valueStart file.prefixBytes index ∧ valueStart file.prefixBytes index ≤ file.prefixBytes.length + 1 := by
  let text := file.prefixBytes
  have close := Expressions.model_fixed_advances text index.after ")" false bounded (by decide) (fixedAfter_nonzero assigned)
  have next := Expressions.model_fixed_advances text (fixedAfter text index.after ")" false) ":=" false
    (fixedAfter_result_bound text _ ")" false (by decide)) (by decide) assigned
  exact ⟨Nat.le_trans started (Nat.le_of_lt (Nat.lt_trans close next)), fixedAfter_result_bound text _ ":=" false (by decide)⟩

attribute [local irreducible] NativeInput.readAt reachedSource ReadEffects.complete

theorem original_input {file : OriginalFile} {ctx catalog facts model static lengths formal p after reads}
    (bounded : p ≤ file.prefixBytes.length + 1) (positive : after ≠ 0)
    (result : NativeInput.implementation.eval
      (NativeInput.callsAt file ctx catalog NativeInput.ordinary facts model static lengths) formal p = ⟨after, reads⟩) :
    ∃ v, NativeInput.readAt file ctx catalog NativeInput.ordinary facts model static lengths formal p = some v ∧
      v.after = after ∧ ReadEffects.complete ⟨ctx, catalog, none⟩ v.value.term v.value.nested = reads := by
  rw [NativeInput.reached_projection bounded] at result
  cases parsed : NativeInput.readAt file ctx catalog NativeInput.ordinary facts model static lengths formal p with
  | none =>
    rw [parsed] at result
    exact False.elim (positive (congrArg NativeInput.Result.after result).symm)
  | some v =>
    rw [parsed] at result
    change (⟨v.after, ReadEffects.complete ⟨ctx, catalog, none⟩ v.value.term v.value.nested⟩ : NativeInput.Result) =
      ⟨after, reads⟩ at result
    exact ⟨v, rfl, NativeInput.Result.mk.inj result⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ArrayWriteNative
