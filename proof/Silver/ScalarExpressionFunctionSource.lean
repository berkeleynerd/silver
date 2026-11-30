module

public import Silver.ScalarExpressionFunctionBody
public import Silver.FunctionHeaderSource
public import Silver.ProcedureNameTerminals

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions
open Occurrence Packages Compose Predicate

/-- The cursor after the complete declaration belongs to the enclosing
declaration scan. The operand retains its own end and original call sites. -/
structure CheckedBody where
  result : Result
  after : Nat

def readBody (readers : Readers text) (caller : Caller) (bodies : Bodies)
    (position : Nat) (flow : Predicate.Flow) (domain : ScalarType) : Option CheckedBody := do
  let start := fixedAfter text position "(" false
  if start = 0 then none else
    let result ← readResult readers caller bodies start flow domain
    let following := fixedAfter text (fixedAfter text result.after ")" false) ";" false
    if following = 0 then none else some ⟨result, following⟩

theorem readResult_original {file : OriginalFile} {readers : Readers file.prefixBytes}
    {caller bodies position flow domain result} (started : file.first ≤ position)
    (bounded : position ≤ file.prefixBytes.length + 1) (original : readers.Original caller)
    (accepted : readResult readers caller bodies position flow domain = some result) :
    result.OriginalAt readers caller position ∧ position < result.after ∧
      result.after ≤ file.prefixBytes.length + 1 := by
  unfold readResult at accepted
  split at accepted
  · contradiction
  · cases domain with
    | array _ => contradiction
    | integer target =>
      obtain ⟨checked, parsed, rest⟩ := Option.bind_eq_some_iff.mp accepted
      split at rest
      · cases rest
        obtain ⟨value, reading, checkedBounds⟩ := Option.bind_eq_some_iff.mp parsed
        obtain ⟨_, _, done⟩ := Option.bind_eq_some_iff.mp checkedBounds
        cases done
        have atSource := (readers.integer.recognizes bounded).mp reading
        exact ⟨⟨atSource, original.integer started bounded atSource⟩, readers.integer.bounds bounded atSource⟩
      · contradiction
    | boolean =>
      obtain ⟨checked, parsed, rfl⟩ := Option.map_eq_some_iff.mp accepted
      obtain ⟨value, reading, checkedFlows⟩ := Option.bind_eq_some_iff.mp parsed
      obtain ⟨_, _, done⟩ := Option.bind_eq_some_iff.mp checkedFlows
      cases done
      have atSource := (readers.boolean.recognizes bounded).mp reading
      exact ⟨⟨atSource, original.boolean started bounded atSource⟩, readers.boolean.bounds bounded atSource⟩

/-- The three punctuation bytes and the operand come from one original
unit. A package body retains its offset in the original author file. -/
structure BodyAt {file : OriginalFile} (readers : Readers file.prefixBytes) (caller : Caller)
    (position : Nat) (body : CheckedBody) (start close : Nat) : Prop where
  opening : ScalarExpression.SymbolAt file.prefixBytes position 40 start
  operand : body.result.OriginalAt readers caller start
  closing : ScalarExpression.SymbolAt file.prefixBytes body.result.after 41 close
  semicolon : ScalarExpression.SymbolAt file.prefixBytes close 59 body.after
  extent : file.Contains ⟨position, body.after⟩

theorem readBody_source {file : OriginalFile} {readers : Readers file.prefixBytes}
    {caller bodies position flow domain body} (started : file.first ≤ position)
    (bounded : position ≤ file.prefixBytes.length + 1) (original : readers.Original caller)
    (accepted : readBody readers caller bodies position flow domain = some body) :
    ∃ start close, BodyAt readers caller position body start close ∧
      file.first ≤ start ∧ start ≤ file.prefixBytes.length + 1 ∧
      readResult readers caller bodies start flow domain = some body.result := by
  dsimp only [readBody] at accepted
  split at accepted
  · contradiction
  · rename_i opened
    obtain ⟨result, parsed, rest⟩ := Option.bind_eq_some_iff.mp accepted
    split at rest
    · contradiction
    · rename_i ended
      cases rest
      have opening := Predicate.fixedSymbol_source (byte := '(') bounded (by unfold OrdinarySymbol; decide) opened
      have advance := Expressions.model_fixed_advances _ _ "(" false bounded (by decide) opened
      have afterOpen := fixedAfter_result_bound file.prefixBytes position "(" false (by decide)
      have inside := Nat.le_trans started (Nat.le_of_lt advance)
      obtain ⟨source, grows, endBound⟩ := readResult_original inside afterOpen original parsed
      have closed := fixedAfter_nonzero ended
      have closing := Predicate.fixedSymbol_source (byte := ')') endBound (by unfold OrdinarySymbol; decide) closed
      have afterClose := fixedAfter_result_bound file.prefixBytes result.after ")" false (by decide)
      have semicolon := Predicate.fixedSymbol_source (byte := ';') afterClose (by unfold OrdinarySymbol; decide) ended
      have closeGrows := Expressions.model_fixed_advances _ _ ")" false endBound (by decide) closed
      have ends := Expressions.model_fixed_advances _ _ ";" false afterClose (by decide) ended
      exact ⟨_, _, ⟨opening, source, closing, semicolon, started,
        Nat.lt_trans advance (Nat.lt_trans grows (Nat.lt_trans closeGrows ends)),
        fixedAfter_result_bound _ _ ";" false (by decide)⟩, inside, afterOpen, parsed⟩

def localSignature (text : Source) (outer : ParserState) (arguments : Bool) : Signature :=
  let frame := functionHeaderFrame text outer arguments
  Predicate.signatureModel frame.functions (functionSourceEntry frame (functionNameFirst text outer)
    (functionNameAfter text outer) (functionHeaderResult text outer arguments)) frame.arrayNames.types

def boundContext (frame bound : ParserState) : Predicate.ParseContext :=
  {Predicate.contextOf ⟨bound, false, false⟩ with declarationCount := frame.scalarNames.length}

def initialFlow (ctx : Predicate.ParseContext) : Predicate.Flow :=
  ctx.flow (Predicate.ActiveFlow.initial ctx.scalarNames (Predicate.initialFacts ctx.hasArguments))

/-- The closed catalogue masks all current formal spellings and exposes
only the already completed Main-local signatures at the original header. -/
def localCatalog (frame : ParserState) : Visibility.Catalog :=
  let first := frame.firstParameter
  let last := frame.functions.parameters.length
  let count := if 0 < first ∧ first ≤ last then last - first + 1 else 0
  ⟨.closedLocal, frame.functions, {}, frame.subtypeNames,
    (List.range' first count).map fun i =>
      let formal := FunctionBindings.parameter frame.functions i
      ⟨formal.first, formal.after⟩⟩

theorem localHeader_layout {text : Source} {outer : ParserState} {arguments : Bool}
    (ready : FunctionHeaderReady text outer arguments)
    (bound : (parameterFrame text (functionHeaderFrame text outer arguments)).position ≠ 0) :
    let frame := functionHeaderFrame text outer arguments
    let ctx := boundContext frame (parameterFrame text frame)
    let signature := localSignature text outer arguments
    callerAt ctx = localCaller signature.formals ∧ initialFlow ctx = localFlow signature.formals := by
  let frame := functionHeaderFrame text outer arguments
  let installed := parameterFrame text frame
  let ctx := boundContext frame installed
  let signature := localSignature text outer arguments
  change callerAt ctx = localCaller signature.formals ∧ initialFlow ctx = localFlow signature.formals
  have parameters : ParameterFramesAt frame frame.firstParameter installed := parameterFrames_reading bound
  have kept := parameters.fields
  have noArguments : ctx.hasArguments = false := by
    change decide (installed.dynamicFirst ≠ 0) = false
    rw [kept, ready.closed.noArguments]
    decide
  have shape : ctx.names.shape = Bindings.emptyShape := by
    change installed.names.shape = Bindings.emptyShape
    rw [kept, ready.closed.noNames, empty_names_shape]
  have firstBound : frame.firstParameter ≤ frame.functions.parameters.length := ready.signature.2.2.2.1
  have window : frame.functions.parameters.length + 1 - frame.firstParameter =
      frame.functions.parameters.length - frame.firstParameter + 1 := by omega
  have emptyIntegers : frame.scalarNames = [] := ready.emptyIntegers
  have emptyBooleans : frame.booleanNames = [] := ready.emptyBooleans
  have noArrays : frame.arrayNames.names = [] := ready.closed.noArrays
  have scalars : functionScalarAnalysis frame 0 = Integer.Analysis.empty := by
    simp only [functionScalarAnalysis, emptyIntegers, ScalarExpression.bodyEnvironment, List.map_nil]
    unfold Predicate.ScalarMetadata.analysis Integer.Analysis.empty
    congr 1 <;> funext i <;>
      simp [ScalarExpression.ranges, ScalarExpression.mutability, Predicate.ScalarMetadata.staticness,
        Predicate.ScalarMetadata.refinable, Integer.emptyRanges, Integer.immutable] <;> omega
  have booleans : BooleanBindings.analysis frame.booleanNames = ({} : Boolean.Analysis) := by
    rw [emptyBooleans]
    unfold BooleanBindings.analysis
    congr 1 <;> funext i <;> simp <;> omega
  have arrayAnalysis := parameters.arrayAnalysis ready.valid ready.firstPositive 0 (Nat.zero_le _)
  rw [window, emptyIntegers, noArrays] at arrayAnalysis
  simp only [List.length_nil, Nat.zero_add, ArrayViews.analysis_nil, scalars] at arrayAnalysis
  have integerLayout : ctx.analysis = (localCaller signature.formals).analysis := by
    change ArrayViews.analysis installed.arrayNames.names (functionScalarAnalysis installed frame.scalarNames.length) = _
    rw [emptyIntegers]
    exact arrayAnalysis
  have scalarBooleans := (parameters.analyses 0 (Nat.zero_le _)).2
  rw [window, booleans, emptyBooleans, List.length_nil] at scalarBooleans
  have kinds := parameters.arrayViewKinds (by
    rw [noArrays]
    simp)
  have noBooleanArrays : ArrayBindings.booleanNames installed.arrayNames.names = [] := by
    apply List.filter_eq_nil_iff.mpr
    exact fun item member => Bool.eq_false_iff.mp (kinds item member).1
  have booleanLayout : ArrayBindings.booleanAnalysis ctx.arrayNames
      (BooleanBindings.analysis ctx.booleanNames) = (localCaller signature.formals).booleans := by
    change ArrayBindings.booleanAnalysis installed.arrayNames.names (BooleanBindings.analysis installed.booleanNames) =
      parameterBooleans 0 (formalTypes frame.functions frame.firstParameter
        (frame.functions.parameters.length - frame.firstParameter + 1) frame.arrayNames.types) {}
    simpa only [ArrayBindings.booleanAnalysis, noBooleanArrays, List.any_nil, List.find?_nil, Bool.false_or]
      using scalarBooleans
  have sameCaller : callerAt ctx = localCaller signature.formals := by
    unfold callerAt
    rw [noArguments, shape, integerLayout, booleanLayout]
    rfl
  refine ⟨sameCaller, ?_⟩
  have path : Predicate.initialFacts ctx.hasArguments = entryContext := by rw [noArguments]; rfl
  have entry : initialFlow ctx = ⟨entryContext, ctx.analysis.declared⟩ := by
    simp only [initialFlow, Predicate.ParseContext.flow, Predicate.ParseContext.analysis, ArrayViews.analysis,
      ArrayFlow.analysis, ArrayFlow.ranges, ArrayBindings.viewRanges, ArrayBindings.viewElaborating,
      Predicate.ScalarMetadata.analysis]
    change (⟨Predicate.initialFacts ctx.hasArguments, ArrayBindings.integerRanges _ [] false
      (Predicate.ActiveFlow.initial ctx.scalarNames _).model.scalars⟩ : Predicate.Flow) = _
    rw [Predicate.ActiveFlow.initial_model, path]
  rw [entry, integerLayout]
  rfl

end Silver.ScalarFunctions.ExpressionFunctions
