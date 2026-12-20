module

public import Silver.ParameterImports
public import Silver.ParameterShape
public import Silver.ProcedureDeclarationHelperModel

@[expose] public section

namespace Silver.Compose.ProcedureDeclarationNative.Relative

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

/-- Fields are computed by the parsed step. These are the defining
    identifier coordinates, before skipping to the formal type. -/
def formal (parts : StepParts) : ProcedureBindings.Formal :=
  ⟨parts.first, parts.after, parts.value.kind, parts.value.bounds, parts.mode, parts.value.typeId⟩

def inserted (text : Source) (state : ParserState) (parts : StepParts)
    (cursor : Nat) (closed : Bool) : ProcedureParameterStepResult :=
  ⟨{state with
      position := cursor,
      procedures := {state.procedures with parameters := state.procedures.parameters ++ [formal parts]},
      «hiding» := hideName text state.hiding parts.first parts.after}, closed⟩

/-- Same decision order, with expansion of append and the two state updates. -/
def result (text : Source) (state : ParserState) (arguments : Bool)
    (parts : StepParts) : ProcedureParameterStepResult :=
  if stepPrefix modelCalls text state arguments parts ||
      Named.equalName text parts.first parts.after (skipAt text parts.start) parts.value.after then
    ⟨invalidState, false⟩
  else
    let close := fixedAfter text parts.value.after ")" false
    let separator := fixedAfter text parts.value.after ";" false
    if close ≠ 0 then inserted text state parts close true
    else if separator > state.position then inserted text state parts separator false
    else ⟨invalidState, false⟩

theorem model_result (text : Source) (state : ParserState) (arguments : Bool) :
    procedureParameterStep text state arguments =
      result text state arguments (stepParts modelCalls text state) := by
  rw [step_model_equation]
  rfl

/-- Include all observable postcondition fields, the exact rejection
    result and a typed, valid extension of the earlier parameter list. -/
structure Installed (limit : Nat) (text : Source) (state : ParserState) (parts : StepParts)
    (out : ProcedureParameterStepResult) : Prop where
  progress : state.position < out.state.position
  count : out.state.procedures.items.length = state.procedures.items.length
  functions : out.state.functions = state.functions
  grows : out.state.procedures.parameters.length = state.procedures.parameters.length + 1
  first : out.state.firstProcedureParameter = state.firstProcedureParameter
  pure : out.state.pure = state.pure
  suffix : out.state.procedures.parameters = state.procedures.parameters ++ [formal parts]
  typed : ProcedureBindings.Native.Relative.FormalType limit (formal parts)
  valid : ProcedureBindings.ValidFormal text (formal parts)
  continuation :
    (fixedAfter text parts.value.after ")" false ≠ 0 ∧ out.closed = true ∧
      out.state.position = fixedAfter text parts.value.after ")" false) ∨
    (fixedAfter text parts.value.after ")" false = 0 ∧ out.closed = false ∧
      out.state.position = fixedAfter text parts.value.after ";" false)

structure Contract (limit : Nat) (text : Source) (state : ParserState) (arguments : Bool)
    (out : ProcedureParameterStepResult) : Prop where
  meaning : out = procedureParameterStep text state arguments
  decision : out = result text state arguments (stepParts modelCalls text state)
  valid : Input limit text out.state
  outcome : out = ⟨invalidState, false⟩ ∨
    Installed limit text state (stepParts modelCalls text state) out

private theorem insertion {limit text state parts cursor closed}
    (ok : Input limit text (inserted text state parts cursor closed).state)
    (progress : cursor = 0 ∨ state.position < cursor)
    (nz : cursor ≠ 0)
    (branch : (fixedAfter text parts.value.after ")" false ≠ 0 ∧ closed = true ∧
         cursor = fixedAfter text parts.value.after ")" false) ∨
      (fixedAfter text parts.value.after ")" false = 0 ∧ closed = false ∧
         cursor = fixedAfter text parts.value.after ";" false)) :
    Installed limit text state parts (inserted text state parts cursor closed) := by
  have mem : formal parts ∈ (inserted text state parts cursor closed).state.procedures.parameters :=
    List.mem_append_right _ (List.mem_singleton_self _)
  exact ⟨progress.resolve_left nz, rfl, rfl, by simp [inserted], rfl, rfl, rfl,
    ok.1.procedures.2.2.1 _ mem, ok.2.base.procedures.2.2.1 _ mem, branch⟩

theorem model_contract {limit text state} (tv : ValidText limit text)
    (valid : Input limit text state) (arguments : Bool) :
    Contract limit text state arguments (procedureParameterStep text state arguments) := by
  have next := parameterStep_native (arguments := arguments) valid.2
  have ok : Input limit text (procedureParameterStep text state arguments).state :=
    ⟨FunctionDeclarationNative.Relative.native_state_record text tv _ next, next⟩
  have progress := (parameterStep_position text state arguments).2
  refine ⟨rfl, model_result .., ok, ?_⟩
  rw [model_result] at ok progress ⊢
  generalize stepParts modelCalls text state = p at ok progress ⊢
  dsimp only [result] at ok progress ⊢
  revert ok progress
  split
  · exact fun _ _ => .inl rfl
  · split at *
    · rename_i close
      intro ok progress
      exact .inr (insertion ok progress close (.inl ⟨close, rfl, rfl⟩))
    · rename_i noClose
      split
      · rename_i sep
        intro ok progress
        exact .inr (insertion ok progress (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) sep))
          (.inr ⟨Classical.not_not.mp noClose, rfl, rfl⟩))
      · exact fun _ _ => .inl rfl

/-- The actual expression tree is evaluated with arbitrary callees. No
    equation for the caller or assumption about its result is needed. -/
theorem body_contract {limit calls metadata names text state}
    (library : Library limit calls metadata names)
    (tv : ValidText limit text) (valid : Input limit text state) (arguments : Bool) :
    Contract limit text state arguments
      (procedureParameterStepBody.eval calls ({text, state, arguments} : Frame).locals) := by
  rw [procedureParameterStep_imports calls text state arguments (imports library tv valid arguments)]
  exact model_contract tv valid arguments

/-- Only the link from the named implementation to its expression body
    is added for the caller itself. -/
def Equation (limit : Nat) (calls : Calls) : Prop :=
  ∀ text, ValidText limit text → ∀ state arguments, Input limit text state →
    calls .procedureParameterStep text state arguments =
      procedureParameterStepBody.eval calls ({text, state, arguments} : Frame).locals

theorem interpreted {limit calls metadata names text state}
    (library : Library limit calls metadata names) (eqn : Equation limit calls)
    (tv : ValidText limit text) (valid : Input limit text state) (arguments : Bool) :
    Contract limit text state arguments (calls .procedureParameterStep text state arguments) := by
  rw [eqn text tv state arguments valid]
  exact body_contract library tv valid arguments

theorem checked_private {calls metadata names}
    (library : Library 4265 calls metadata names) (eqn : Equation 4265 calls) :
    (Source.lex Source.stepFragment = some Source.stepFragmentTokens ∧ Shape Source.stepFragmentTokens) ∧
    ∀ text, ValidText 4265 text → ∀ state, Input 4265 text state → ∀ arguments,
      Contract 4265 text state arguments (calls .procedureParameterStep text state arguments) :=
  ⟨shape, fun _ tv _ valid => interpreted library eqn tv valid⟩

theorem model_equation (limit : Nat) : Equation limit modelCalls :=
  fun _ _ _ _ _ => (procedureParameterStep_model ..).symm

end Silver.Compose.ProcedureDeclarationNative.Relative
