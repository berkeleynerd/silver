module

public import Silver.ParameterState
public import Silver.ProcedureDeclarationParameterLibraries

@[expose] public section

namespace Silver.Compose.ProcedureDeclarationNative.Relative

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

abbrev ValidText := ProcedureBindings.Native.Relative.ValidText
abbrev Input := FunctionDeclarationNative.Relative.StateInput

/-- Only the six other direct callees. Equal_Name and Append_Formal below
    use the checked expression equations of the same #716 metadata library. -/
structure Lower (limit : Nat) (calls : Calls) : Prop where
  skip : ∀ text, ValidText limit text → ∀ position, position ≤ text.length + 1 →
    calls .skip text position = skipAt text position
  nameAfter : ∀ text, ValidText limit text → ∀ position, position ≤ text.length + 1 →
    calls .nameAfter text position = Compose.nameAfter text position
  take : ∀ text, ValidText limit text → ∀ position word flag, position ≤ text.length + 1 →
    Expressions.ValidToken (.fixed word flag) →
    calls .take text position (.fixed word flag) = fixedAfter text position word flag
  formalType : ∀ text, ValidText limit text → ∀ state position,
    Input limit text state → position ≤ text.length + 1 →
    calls .formalType text state position = formalTypeAt text state position
  newName : ∀ text, ValidText limit text → ∀ state first after arguments,
    Input limit text state → first ≤ text.length + 1 → after ≤ text.length + 1 →
    calls .newName text state first after arguments = newNameAllowed text state first after arguments
  hide : ∀ text, ValidText limit text → ∀ flags first after,
    ProcedureBindings.NameSpan text first after →
    calls .hideName text flags first after = hideName text flags first after

structure Library (limit : Nat) (calls : Calls) (metadata : ProcedureBindings.Native.Calls)
    (names : Named.Expressions.Calls) : Prop extends Lower limit calls where
  interpretation : ProcedureBindings.Native.Relative.Interpreted limit metadata names
  append : calls .appendProcedureFormal = metadata.appendFormal
  equal : calls .equal = metadata.equalName

theorem model_library (limit : Nat) :
    Library limit modelCalls ProcedureBindings.Native.modelCalls Named.Expressions.modelCalls :=
  ⟨⟨by intros; rfl, by intros; rfl, by intros; rfl, by intros; rfl,
    by intros; rfl, by intros; rfl⟩,
    ProcedureBindings.Native.Relative.model _ _, rfl, rfl⟩

/-- The prefix includes the full-table guard. It does not require space
    beforehand, a nonzero initial cursor, or a partially built header. -/
theorem admitted {limit text state arguments}
    (valid : Input limit text state)
    (accepted : stepPrefix modelCalls text state arguments (stepParts modelCalls text state) = false) :
    StepAdmitted text state arguments := by
  have capacity := valid.1.procedures.2.1
  simp only [stepPrefix, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not] at accepted
  refine ⟨accepted.1.1.1.1, ?_, ?_⟩ <;> omega

theorem imports {limit calls metadata names text state} (library : Library limit calls metadata names)
    (tv : ValidText limit text) (valid : Input limit text state) (arguments : Bool) :
    StepImports calls text state arguments := by
  have bounds := step_bounds text state valid.2.base.1
  have metadataOk := ProcedureBindings.Native.Relative.complete library.interpretation
  have primitive := (ProcedureBindings.Native.Relative.bodies_iff _ _ _).mp library.interpretation.bodies
  refine {
    skip := library.skip text tv _ valid.2.base.1,
    nameAfter := library.nameAfter text tv _ bounds.first,
    colon := library.take text tv _ _ _ bounds.after (native_token_valid .colon),
    inKeyword := library.take text tv _ _ _ bounds.colon (native_token_valid .inKeyword),
    outKeyword := library.take text tv _ _ _ bounds.outStart (native_token_valid .outKeyword),
    formalType := library.formalType text tv _ _ valid bounds.start,
    newName := library.newName text tv _ _ _ arguments valid bounds.first bounds.after,
    skipType := fun _ => library.skip text tv _ bounds.start,
    equal := ?_, append := ?_, hide := ?_, separator := ?_, close := ?_}
  all_goals dsimp only
  · intro accepted
    have ok := admitted valid accepted
    rw [library.equal]
    exact primitive.equalName text tv _ _ _ _
      (Expressions.model_new_name_valid text state _ _ arguments bounds.after ok.allowed)
      ((formalTypeAt_span text state _ bounds.start).resolve_left ok.value)
  · intro accepted _
    have ok := admitted valid accepted
    have bounded := ((formalTypeAt_good text state _ valid.2.base.2.2.2.2.2.2.2.1
      valid.2.base.arrayTypes).resolve_left ok.value).1
    rw [library.append]
    exact metadataOk.appendFormal state.procedures valid.1.procedures _
      ⟨Nat.le_trans bounds.first (Nat.add_le_add_right tv.2 1),
        Nat.le_trans bounds.after (Nat.add_le_add_right tv.2 1), bounded,
        Nat.le_trans (formalTypeAt_typeId_bound text state _) valid.2.base.arrayTypes.1⟩ ok.space
  · intro accepted _
    exact library.hide text tv _ _ _
      (Expressions.model_new_name_valid text state _ _ arguments bounds.after (admitted valid accepted).allowed)
  · intro _ _
    exact library.take text tv _ _ _ bounds.value (native_token_valid .semicolon)
  · intro _ _
    exact library.take text tv _ _ _ bounds.value (native_token_valid .rightParenthesis)

end Silver.Compose.ProcedureDeclarationNative.Relative
