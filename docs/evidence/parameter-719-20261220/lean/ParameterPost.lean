module

public import Silver.ParameterContract
public import Silver.ParameterCallees

@[expose] public section

namespace Silver.Compose.ProcedureDeclarationNative.Relative

/-- Clause order of the private postcondition. -/
def Post (text : Source) (before : ParserState) (after : ParserState) : Prop :=
  FunctionDeclarationNative.NativeValidState text after ∧
    (after.position = 0 ∨
     (after.position > before.position ∧
       after.procedures.items.length = before.procedures.items.length ∧
       after.functions = before.functions ∧
       after.procedures.parameters.length = before.procedures.parameters.length + 1 ∧
       after.firstProcedureParameter = before.firstProcedureParameter ∧
       after.pure = before.pure))

theorem Contract.post {limit text state arguments out} (h : Contract limit text state arguments out) :
    Post text state out.state := by
  refine ⟨h.valid.2, ?_⟩
  rcases h.outcome with rfl | extension
  · exact .inl rfl
  · exact .inr ⟨extension.progress, extension.count, extension.functions, extension.grows,
      extension.first, extension.pure⟩

/-- Enter just with the clauses of Valid_State and native component types.
    Over these domains the checked body gives the full post and the exact
    decision. The implementation link and callee premises stay explicit. -/
theorem caller {limit calls c ordinary metadata names}
    (bodies : Bodies limit calls c ordinary metadata names) (eqn : Equation limit calls)
    {text : Source} (tv : ValidText limit text) {state : ParserState}
    (types : FunctionDeclarationNative.StateTypeBounds state)
    (clauses : FunctionDeclarationNative.StateClauses text state) (arguments : Bool) :
    let out := calls .procedureParameterStep text state arguments
    Post text state out.state ∧ Contract limit text state arguments out := by
  have input := (FunctionDeclarationNative.Relative.input_iff tv).mpr ⟨types, clauses⟩
  have h := interpreted bodies.library eqn tv input arguments
  exact ⟨h.post, h⟩

theorem zero {limit calls c ordinary metadata names}
    (bodies : Bodies limit calls c ordinary metadata names) (eqn : Equation limit calls)
    {text : Source} (tv : ValidText limit text) (arguments : Bool) :
    calls .procedureParameterStep text invalidState arguments = ⟨invalidState, false⟩ := by
  obtain ⟨types, clauses⟩ := (FunctionDeclarationNative.nativeValidState_iff ..).mp (invalid_native text)
  rw [(caller bodies eqn tv types clauses arguments).2.meaning]
  rfl

end Silver.Compose.ProcedureDeclarationNative.Relative
