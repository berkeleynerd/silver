module

public import Silver.ScalarInitializerSingleBodyReaders
public import Silver.ScalarCallRoutineCatalogRepresentation

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Compose Predicate Occurrence Occurrence.Mixed MainWalk ConditionNative ConditionNative.Reached ExpressionFunctions

/-- The same physically installed formals determine the body context and
initial interval store used for the expression-function result. -/
def expressionContext (text : Source) (state : ParserState) (arguments : Bool) : Predicate.Native.Context :=
  let h := functionHeaderFrame text state arguments
  FunctionDeclarationNative.bodyContext (parameterFrame text h) h.scalarNames.length

def ExpressionWorkers (w : PhysicalWorkers) (file : OriginalFile) (state : ParserState) (arguments : Bool)
    (body : CheckedBody) : Prop :=
  let text := file.prefixBytes
  let h := functionHeaderFrame text state arguments
  let bound := parameterFrame text h
  let ctx := expressionContext text state arguments
  let catalog := localCatalog h
  let facts := ActiveFlow.initial ctx.scalarNames (Predicate.initialFacts ctx.model.hasArguments)
  let inputs : Workers.Inputs := ⟨text, ctx, ArrayBindings.InitializerCells.ofList [], catalog, NativeInput.ordinary⟩
  BodyReaders w file ctx catalog facts ∧
    NativeBody.implementation.eval text (w.inputCalls file inputs facts) (functionHeaderResult text state arguments)
      (fixedAfter text bound.position "(" false) =
      ⟨body.after, (NativeInput.parsedResult ⟨ctx.model, catalog, none⟩ body.result.originalInput).reads⟩

private theorem expressionInput {text : Source} {left right : NativeInput.Calls} {mark : FunctionTypeResult} {pos : Nat}
    (input : NativeInput.implementation.eval left (RoutineReturn.formal mark) pos =
      NativeInput.implementation.eval right (RoutineReturn.formal mark) pos) :
    NativeBody.implementation.eval text left mark pos = NativeBody.implementation.eval text right mark pos := by
  simp only [NativeBody.implementation, NativeBody.Tree.eval]
  by_cases missing : pos = 0
  · rw [ite_eq_left missing, ite_eq_left missing]
  · rw [ite_eq_right missing, ite_eq_right missing, input]

attribute [local irreducible] NativeInput.callsAt reachedSource expression functionHeaderFrame localReaders

theorem expressionWorkers (physical : PhysicalLibrary) {p : MainWalk.Program} {s body}
    (source : MainWalk.ExpressionAt p s body) (original : p.file.Valid) (legal : Expressions.ValidText p.file.prefixBytes)
    (first : p.file.first ≤ s.parser.position) (matched : s.functions.Matches s.parser) :
    ExpressionWorkers physical.toPhysicalWorkers p.file s.parser p.arguments body := by
  let text := p.file.prefixBytes
  let h := functionHeaderFrame text s.parser p.arguments
  let bound := parameterFrame text h
  let c := expressionContext text s.parser p.arguments
  let catalog := localCatalog h
  let facts := ActiveFlow.initial c.scalarNames (Predicate.initialFacts c.model.hasArguments)
  have accepted := source.read
  unfold readLocal at accepted
  split at accepted
  next passed =>
    obtain ⟨result, resultRead, rest⟩ := Option.bind_eq_some_iff.mp accepted
    split at rest
    next _ =>
      cases Option.some.inj rest
      have header := functionHeader_ready_of_parts source.valid passed.1 passed.2.1 passed.2.2.1
      have params : ParameterFramesAt h h.firstParameter bound := parameterFrames_reading passed.2.2.2.2
      have intReady : ScalarMetadata.HeaderReady h.scalarNames := header.emptyIntegers ▸ ScalarMetadata.headerReady_empty
      have parser : Expressions.ValidState text bound := parameterFrameModel_valid _ header.valid header.firstPositive
      have ready : ScalarMetadata.HeaderReady bound.scalarNames :=
        parameterFrameModel_headerReady _ header.valid header.firstPositive intReady
      have names : bound.names = [] := (congrArg ParserState.names params.fields).trans header.closed.noNames
      have nameBounds : NamesBoundsValid bound.names := by rw [names]; exact namesBoundsValid_empty
      have native : FunctionDeclarationNative.NativeValidState text bound := ⟨parser, ready, nameBounds⟩
      have valid : Predicate.Native.ValidContext text c :=
        FunctionDeclarationNative.body_context_valid text bound h.scalarNames.length native (parameterFrameModel_scalar_count passed.2.2.2.2)
      have flow : Predicate.Native.ValidFlow c facts := ⟨Adapter.initialFacts_bounded _,
        functionFrame_flowReady h.scalarNames.length parser ready _⟩
      have sizes : ∀ name ∈ c.names, name.staticLength ≤ maxSourceLength := by
        change ∀ name ∈ bound.names, _
        rw [names]; intro _ absent; cases absent
      have calls := emptyLibraryBody physical c catalog rfl original legal valid rfl sizes header.valid.functions
        header.valid.2.2.2.2.2.2.2.1 (RoutineCatalogNative.function_formals_typed legal header.valid) facts flow
      refine ⟨calls, ?_⟩
      have hFirst : p.file.first ≤ h.position := Nat.le_trans first (Nat.le_of_lt (localHeader_advances source.valid passed))
      have position : bound.position = h.position := by rw [params.fields]
      let pos := fixedAfter text bound.position "(" false
      have opened : pos ≠ 0 := by
        change fixedAfter text bound.position "(" false ≠ 0
        rw [position]
        exact source.opened
      have window := ApplicationPackageObjectRows.fixed_window (by decide : 0 < "(".toList.length) opened
      have input := (calls NativeInput.ordinary (Or.inl ⟨rfl, rfl⟩) True.intro pos
        (Nat.le_trans (position ▸ hFirst) (Nat.le_of_lt window.1)) window.2).2.2 (RoutineReturn.formal (functionHeaderResult text s.parser p.arguments))
      have returned := expressionResult original s.functions header matched passed.2.2.2.2 hFirst
      change expression p.file text c.model bound.position (functionHeaderResult text s.parser p.arguments) catalog = _ at returned
      unfold expression at returned
      rw [show CatalogOperands.fileAt p.file text = p.file from ite_eq_left rfl] at returned
      have mark : (localSignature text s.parser p.arguments).result =
          RoutineReturn.domain (functionHeaderResult text s.parser p.arguments) := rfl
      rw [show (localSignature p.file.prefixBytes s.parser p.arguments).result = _ from mark] at resultRead
      rw [resultRead] at returned
      exact (expressionInput (text := text) input).trans returned
    next _ => contradiction
  next _ => contradiction

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
