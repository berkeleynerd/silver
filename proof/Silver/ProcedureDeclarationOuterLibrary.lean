module

public import Silver.ProcedureDeclarationBodyLibrary
public import Silver.ProcedureDeclarationOuterDomains

@[expose] public section

namespace Silver.Compose.ProcedureDeclarationNative

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

structure OuterLinks (calls : Calls) (source : InterpretedHelpers calls) : Prop
    extends BodyLinks calls source where
  hiddenOuter : calls .hiddenOuter = source.ordinarySource.visibility.hiddenOuter

theorem declaration_library_imports {calls : Calls} (source : InterpretedHelpers calls)
    (links : OuterLinks calls source) (equations : HighEquations calls)
    (text : Source) (tv : FunctionBindings.Native.ValidText text) (state : ParserState)
    (arguments : Bool) (valid : StateInput text state) : DeclarationImports calls text state arguments := by
  have lexical := header_lexical source.ordinarySource.inheritedSource.toRawHelperEquations source.links
  have bounds := declaration_bounds text state
  refine {
    start := lexical.take text tv _ _ _ valid.2.base.1 (native_token_valid .procedureKeyword),
    first := lexical.skip text tv _ bounds.start,
    after := lexical.nameAfter text tv _ bounds.first,
    opening := lexical.take text tv _ _ _ bounds.after (native_token_valid .leftParenthesis),
    newName := ?_, tail := ?_}
  · rw [source.links.newName]
    exact Expressions.interpreted_newName source.ordinarySource.inherited
      source.ordinarySource.inheritedSource.toRawHelperEquations text tv state _ _ arguments
      (valid.2.inherited source.ordinarySource.exactDomain) bounds.first bounds.after
  · dsimp only
    intro accepted
    have admitted := declaration_admitted text state arguments valid accepted
    have initialValid := declaration_initial_input text tv state valid admitted
    have initialSame : declarationInitial calls text state (declarationParts modelCalls text state) =
        declarationInitial modelCalls text state (declarationParts modelCalls text state) := by
      unfold declarationInitial
      rw [links.hiddenOuter, FunctionVisibilityNative.hiddenOuter_meaning source.ordinarySource.visibility
        source.ordinarySource.visibilityPrimitives source.ordinarySource.visibilityEquations text tv state valid.2,
        source.links.hideName, FunctionVisibilityNative.hideName_meaning source.ordinarySource.visibility
          source.ordinarySource.visibilityPrimitives source.ordinarySource.visibilityEquations text tv _ _ _ admitted.name]
      rfl
    let p := declarationParts modelCalls text state
    let initial := declarationInitial modelCalls text state p
    let header := if p.opening = 0 then initial else procedureParametersAt text initial arguments
    have parameters (_ : p.opening ≠ 0) := source_parameters source text tv initial arguments initialValid
    have headerValid : StateInput text header := by
      by_cases bare : p.opening = 0
      · simpa only [header, ite_eq_left bare] using initialValid
      · have info := source.traversal.parameters text tv initial arguments initialValid
        rw [parameters bare] at info
        simpa only [header, ite_eq_right bare] using info.1
    have bodyBound := fixedAfter_result_bound text header.position "is" true (by decide)
    refine ⟨initialSame, parameters, ?_, ?_⟩
    · dsimp only
      intro _
      exact lexical.take text tv _ _ _ headerValid.2.base.1 (native_token_valid .isKeyword)
    · dsimp only
      intro headerGood _
      have accepted : (procedureHeaderParameters text state arguments).position ≠ 0 := headerGood
      have pool := procedureHeader_pool valid.2.base.procedures valid.2.base.2.2.2.2.2.2.2.1 valid.2.base.arrayTypes accepted
      obtain ⟨more, ext, _⟩ := pool.extension
      have input : BodyDomain text state {header with position := fixedAfter text header.position "is" true}
          p.first p.after := by
        refine ⟨valid, FunctionDeclarationNative.StateInput.withPosition tv headerValid _ bodyBound,
          ?_, pool.bound, ?_, admitted.name⟩
        · change state.procedures.parameters.length ≤ (procedureHeaderParameters text state arguments).procedures.parameters.length
          rw [ext, List.length_append]; omega
        · change (procedureHeaderParameters text state arguments).procedures.items.length < ProcedureBindings.maxProcedures
          rw [pool.items]; exact admitted.itemSpace
      exact interpreted_body calls equations text tv state _ _ _ arguments input
        (body_library_imports source links.toBodyLinks text tv state _ _ _ arguments input)

end Silver.Compose.ProcedureDeclarationNative
