module

public import Silver.ScalarExpressionFunctionBody
public import Silver.FunctionHeaderSource
public import Silver.FunctionDeclarationTypeSpan
public import Silver.ProcedureNameTerminals

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions
open Occurrence Packages Compose Predicate

/-- The cursor after the complete declaration belongs to the enclosing
declaration scan. The operand retains its own end and original call sites. -/
structure CheckedBody where
  result : Result
  after : Nat

/-- One original typed operand and its complete nested-call table, in the
same representation used by executable call actuals. -/
def Result.originalInput : Result → ParsedInput ReadExpression
  | .integer checked => checked.original.input ExpressionActual.integer
  | .boolean checked => checked.original.input ExpressionActual.boolean

theorem Result.payloadFacts {file : OriginalFile} {readers caller position} {result : Result}
    (source : result.OriginalAt (file := file) readers caller position) :
    PayloadFacts file caller position result.originalInput := by
  cases result with
  | integer checked => exact source.2
  | boolean checked => exact source.2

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

theorem initialFlow_declared (ctx : Predicate.ParseContext) (closed : ctx.hasArguments = false)
    (body : ctx.elaborating = false) :
    initialFlow ctx = ⟨entryContext, ctx.analysis.declared⟩ := by
  have path : Predicate.initialFacts ctx.hasArguments = entryContext := by rw [closed]; rfl
  simp only [initialFlow, Predicate.ParseContext.flow, Predicate.ParseContext.analysis, ArrayViews.analysis,
    ArrayFlow.analysis, ArrayFlow.ranges, ArrayBindings.viewRanges, ArrayBindings.viewElaborating,
    Predicate.ScalarMetadata.analysis, body, Bool.false_and]
  change (⟨Predicate.initialFacts ctx.hasArguments, ArrayBindings.integerRanges _ [] false
    (Predicate.ActiveFlow.initial ctx.scalarNames _).model.scalars⟩ : Predicate.Flow) = _
  rw [Predicate.ActiveFlow.initial_model, path]

/-- The closed catalogue masks all current formal spellings and exposes
only the already completed Main-local signatures at the original header. -/
def localCatalog (frame : ParserState) : Visibility.Catalog :=
  let first := frame.firstParameter
  let last := frame.functions.parameters.length
  let count := if 0 < first ∧ first ≤ last then last - first + 1 else 0
  {role := .closedLocal, locals := frame.functions, library := {}, subtypes := frame.subtypeNames,
    formals := (List.range' first count).map fun i =>
      let formal := FunctionBindings.parameter frame.functions i
      ⟨formal.first, formal.after⟩}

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
    have noValidity : ctx.argumentEffectsAllowed = false := by
      change (ctx.hasArguments || false) = false
      simp only [noArguments, Bool.false_or]
    unfold callerAt
    rw [noArguments, shape, integerLayout, booleanLayout, noValidity]
    rfl
  refine ⟨sameCaller, ?_⟩
  rw [initialFlow_declared ctx noArguments rfl, integerLayout]
  rfl

/-- The native declaration reader completes the existing formal and result
header before it chooses the parenthesized function-body alternative. -/
def localHeaderChecks (text : Source) (outer : ParserState) (arguments : Bool) : Prop :=
  ¬functionHeaderRejected text outer arguments ∧
    (functionHeaderParameters text outer arguments).position ≠ 0 ∧
    (functionHeaderResult text outer arguments).after ≠ 0 ∧
    (functionHeaderFrame text outer arguments).position ≠ 0 ∧
    (parameterFrame text (functionHeaderFrame text outer arguments)).position ≠ 0

instance (text : Source) (outer : ParserState) (arguments : Bool) :
    Decidable (localHeaderChecks text outer arguments) := inferInstanceAs (Decidable (_ ∧ _))

/-- The header remains in the enclosing unit, even when the package reader
addresses a pooled prefix whose first byte in this file exceeds one. -/
theorem localHeader_advances_of_parts {text : Source} {outer : ParserState} {arguments : Bool}
    (valid : Expressions.ValidState text outer) (allowed : ¬functionHeaderRejected text outer arguments)
    (parameters : (functionHeaderParameters text outer arguments).position ≠ 0)
    (resultRead : (functionHeaderResult text outer arguments).after ≠ 0)
    (bodyStart : (functionHeaderFrame text outer arguments).position ≠ 0) :
    outer.position < (functionHeaderFrame text outer arguments).position := by
  let start := fixedAfter text outer.position "function" true
  let first := functionNameFirst text outer
  let last := functionNameAfter text outer
  let initial := functionHeaderInitial text outer
  let header := functionHeaderParameters text outer arguments
  let resultStart := fixedAfter text header.position "return" true
  let result := functionHeaderResult text outer arguments
  simp only [functionHeaderRejected, not_or, Bool.not_eq_true'] at allowed
  have entered : outer.position < start :=
    Expressions.model_fixed_advances text _ "function" true valid.1 (by decide) allowed.1
  have startBound := fixedAfter_result_bound text outer.position "function" true (by decide)
  have nameStarts : start ≤ first := (ScalarExpression.skip_bounds text start startBound).1
  have nameBounds := newNameAllowed_span text outer first last arguments (Bool.eq_true_of_ne_false allowed.2.2.2.1)
  have marked : last < initial.position := Expressions.model_fixed_advances text last "(" false
    (function_nameAfter_bound text first) (by decide) allowed.2.1
  have formals : initial.position < header.position :=
    (parametersModel_position text initial arguments).2.resolve_left parameters
  have returnBound : resultStart ≤ text.length + 1 := fixedAfter_result_bound text _ "return" true (by decide)
  have resultSpan := (functionTypeAt_span text header resultStart returnBound).resolve_left resultRead
  have returnToken : resultStart ≠ 0 := by
    intro zero
    have positive := resultSpan.1
    simp [zero, skipAt] at positive
  have headerEnd : header.position ≤ text.length + 1 := (parametersModel_position text initial arguments).1
  have ret := Expressions.model_fixed_advances text header.position "return" true headerEnd (by decide) returnToken
  have resultStarts : resultStart ≤ skipAt text resultStart :=
    (ScalarExpression.skip_bounds text resultStart returnBound).1
  have typeEnds : skipAt text resultStart < result.after := resultSpan.2.1
  have body := Expressions.model_fixed_advances text result.after "is" true resultSpan.2.2 (by decide) bodyStart
  change outer.position < fixedAfter text result.after "is" true
  omega

theorem localHeader_advances {text : Source} {outer : ParserState} {arguments : Bool}
    (valid : Expressions.ValidState text outer) (checked : localHeaderChecks text outer arguments) :
    outer.position < (functionHeaderFrame text outer arguments).position :=
  localHeader_advances_of_parts valid checked.1 checked.2.1 checked.2.2.1 checked.2.2.2.1

def readLocal (file : OriginalFile) (grammars : Predicate.ParseContext → Visibility.Catalog → Readers file.prefixBytes)
    (outer : ParserState) (arguments : Bool) (earlier : Bodies) : Option CheckedBody := do
  if localHeaderChecks file.prefixBytes outer arguments then
    let frame := functionHeaderFrame file.prefixBytes outer arguments
    let bound := parameterFrame file.prefixBytes frame
    let ctx := boundContext frame bound
    let sig := localSignature file.prefixBytes outer arguments
    let body ← readBody (grammars ctx (localCatalog frame)) (callerAt ctx) earlier bound.position (initialFlow ctx) sig.result
    if outer.position < body.after then some body else none
  else none

/-- The result signature, first physical formal, local bindings and visibility
catalogue are all projections of the original header at this declaration.
The same parsed body runs on every fitting invocation of the source function. -/
theorem readLocal_sound {file : OriginalFile}
    {grammars : Predicate.ParseContext → Visibility.Catalog → Readers file.prefixBytes}
    {outer : ParserState} {arguments : Bool} {static reached : Bodies} {body : CheckedBody}
    (valid : Expressions.ValidState file.prefixBytes outer)
    (started : file.first ≤ outer.position)
    (grammatical : let frame := functionHeaderFrame file.prefixBytes outer arguments
      let ctx := boundContext frame (parameterFrame file.prefixBytes frame)
      (grammars ctx (localCatalog frame)).Original (callerAt ctx))
    (same : SameDeclarations static reached)
    (safe : ∀ id prev, reached id = some prev → ∀ entry, prev.Sound entry)
    (accepted : readLocal file grammars outer arguments static = some body) :
    let text := file.prefixBytes
    let frame := functionHeaderFrame text outer arguments
    let bound := parameterFrame text frame
    let ctx := boundContext frame bound
    let sig := localSignature text outer arguments
    FunctionHeaderReady text outer arguments ∧ ParameterFramesAt frame frame.firstParameter bound ∧
      sig.Valid ∧ outer.position < body.after ∧ (∃ start close, BodyAt (grammars ctx (localCatalog frame)) (callerAt ctx)
        bound.position body start close) ∧
      ∀ entry, (localBody frame.firstParameter sig body.result reached).Sound entry := by
  dsimp only [readLocal] at accepted
  split at accepted
  · rename_i passed
    obtain ⟨read, source, rest⟩ := Option.bind_eq_some_iff.mp accepted
    split at rest
    · rename_i progress
      have bodyId : read = body := Option.some.inj rest
      subst body
      let frame := functionHeaderFrame file.prefixBytes outer arguments
      let bound := parameterFrame file.prefixBytes frame
      let ctx := boundContext frame bound
      let sig := localSignature file.prefixBytes outer arguments
      have header := functionHeader_ready_of_parts valid passed.1 passed.2.1 passed.2.2.1
      have installed : ParameterFramesAt frame frame.firstParameter bound := parameterFrames_reading passed.2.2.2.2
      have frameFields := installed.fields
      have samePosition : bound.position = frame.position := by rw [frameFields]
      have begins : file.first ≤ bound.position := by
        rw [samePosition]
        exact Nat.le_trans started (Nat.le_of_lt (localHeader_advances valid passed))
      have endBound : bound.position ≤ file.prefixBytes.length + 1 := by rw [samePosition]; exact header.valid.1
      have original : (grammars ctx (localCatalog frame)).Original (callerAt ctx) := grammatical
      obtain ⟨start, close, spelling, atStart, startBound, returned⟩ := readBody_source begins endBound original source
      have signatureValid : sig.Valid := by
        apply signatureModel_valid header.valid.functions header.signature header.valid.arrayTypes
        intro index lower upper
        apply installed.typeIds_known index lower
        have firstWithin : frame.firstParameter ≤ frame.functions.parameters.length := header.signature.2.2.2.1
        change index < frame.firstParameter + (frame.functions.parameters.length - frame.firstParameter + 1) at upper
        omega
      refine ⟨header, installed, signatureValid, progress, ⟨start, close, spelling⟩, ?_⟩
      have layout := localHeader_layout header passed.2.2.2.2
      change callerAt ctx = localCaller sig.formals ∧ initialFlow ctx = localFlow sig.formals at layout
      change readResult (grammars ctx (localCatalog frame)) (callerAt ctx) static start (initialFlow ctx)
        sig.result = some read.result at returned
      rw [layout.1] at original returned
      rw [layout.2] at returned
      exact localBody_sound frame.firstParameter atStart startBound original same safe returned
    · contradiction
  · contradiction

/-- The physical first slots and all value domains of the callable prefix
agree with the compiler's completed metadata at this declaration cursor. -/
structure Prefix.Matches (p : Prefix) (state : ParserState) : Prop where
  firsts : p.locals.map Body.firstFormal = state.functions.items.map FunctionBindings.Signature.formalFirst
  signatures : p.locals.map Body.signature = catalogSignatures state.functions state.arrayNames.types

def finishLocal (text : Source) (outer : ParserState) (arguments : Bool) (following : Nat) : ParserState :=
  let frame := functionHeaderFrame text outer arguments
  let first := functionNameFirst text outer
  let after := functionNameAfter text outer
  let entry := functionSourceEntry frame first after (functionHeaderResult text outer arguments)
  {outer with
    position := following
    functions := FunctionBindings.append frame.functions entry
    «hiding» := hideName text outer.hiding first after
    subtypeNames := {outer.subtypeNames with hiddenCalls := outer.subtypeNames.hiddenCalls.add text first after}}

def readLocalDeclaration (file : OriginalFile) (grammars : ParseContext → Visibility.Catalog → Readers file.prefixBytes)
    (outer : ParserState) (arguments : Bool) (p : Prefix) : Option (ParserState × Prefix) := do
  let body ← readLocal file grammars outer arguments p.closed
  let frame := functionHeaderFrame file.prefixBytes outer arguments
  let signature := localSignature file.prefixBytes outer arguments
  return (finishLocal file.prefixBytes outer arguments body.after,
    p.appendLocal (localBody frame.firstParameter signature body.result p.closed))

theorem finishLocal_valid {text outer arguments following} (valid : Expressions.ValidState text outer)
    (header : FunctionHeaderReady text outer arguments) (bound : following ≤ text.length + 1) :
    Expressions.ValidState text (finishLocal text outer arguments following) := by
  have appended := FunctionBindings.append_valid header.valid.functions header.room header.signature
  obtain ⟨_, names, dynamic, target, capacity, scalars, arrays, subtypes, booleans, _, first, rest⟩ := valid
  refine ⟨bound, names, dynamic, target, capacity, scalars, arrays, subtypes, booleans, appended, ?_, rest⟩
  exact Nat.le_trans first (Nat.succ_le_succ (Nat.le_of_lt header.grows))

theorem Prefix.matches_append_local {text : Source} {outer : ParserState} {arguments : Bool}
    {p : Prefix} (matched : p.Matches outer) (header : FunctionHeaderReady text outer arguments)
    (body : CheckedBody) :
    (p.appendLocal (localBody (functionHeaderFrame text outer arguments).firstParameter
      (localSignature text outer arguments) body.result p.closed)).Matches (finishLocal text outer arguments body.after) := by
  let frame := functionHeaderFrame text outer arguments
  let entry := functionSourceEntry frame (functionNameFirst text outer) (functionNameAfter text outer)
    (functionHeaderResult text outer arguments)
  have items : frame.functions.items = outer.functions.items := header.items
  have types : frame.arrayNames.types = outer.arrayNames.types := header.arrayTypes
  have before : catalogSignatures frame.functions outer.arrayNames.types =
      catalogSignatures outer.functions outer.arrayNames.types :=
    (congrArg (catalogSignatures frame.functions ·) types.symm).trans header.catalogPrefix
  constructor
  · change (p.locals ++ [_]).map Body.firstFormal =
      (frame.functions.items ++ [entry]).map FunctionBindings.Signature.formalFirst
    simp only [List.map_append, List.map_cons, List.map_nil, matched.firsts, items] <;> rfl
  · change (p.locals ++ [_]).map Body.signature =
      catalogSignatures (FunctionBindings.append frame.functions entry) outer.arrayNames.types
    simp only [List.map_append, List.map_cons, List.map_nil, matched.signatures, catalogSignatures_append, before]
    exact congrArg (fun sig => catalogSignatures outer.functions outer.arrayNames.types ++ [sig])
      (congrArg (fun actualTypes => signatureModel frame.functions entry actualTypes) types)

/-- A successful expression declaration installs the checked implementation
under the next actual function ID. Its body closes over the earlier prefix,
and the resulting parser state and callable prefix can be used by the next
declaration. This also checks functions that will never be called. -/
theorem readLocalDeclaration_sound {file : OriginalFile} {outer : ParserState} {arguments : Bool}
    {grammars : ParseContext → Visibility.Catalog → Readers file.prefixBytes}
    {schema : StateSchema} {p next : Prefix} {following : ParserState}
    (valid : Expressions.ValidState file.prefixBytes outer) (started : file.first ≤ outer.position)
    (grammatical : let frame := functionHeaderFrame file.prefixBytes outer arguments
      let ctx := boundContext frame (parameterFrame file.prefixBytes frame)
      (grammars ctx (localCatalog frame)).Original (callerAt ctx))
    (prior : p.Valid schema) (matched : p.Matches outer)
    (accepted : readLocalDeclaration file grammars outer arguments p = some (following, next)) :
    Expressions.ValidState file.prefixBytes following ∧ outer.position < following.position ∧
      next.Valid schema ∧ next.Matches following ∧
      ∃ body start close,
        let frame := functionHeaderFrame file.prefixBytes outer arguments
        let bound := parameterFrame file.prefixBytes frame
        let ctx := boundContext frame bound
        BodyAt (grammars ctx (localCatalog frame)) (callerAt ctx) bound.position body start close ∧
        following.position = body.after ∧
        ∀ globals, next.bodies globals (.localFunction (outer.functions.items.length + 1)) =
          some (localBody frame.firstParameter (localSignature file.prefixBytes outer arguments) body.result p.closed) := by
  unfold readLocalDeclaration at accepted
  obtain ⟨body, read, equal⟩ := Option.bind_eq_some_iff.mp accepted
  cases equal
  obtain ⟨header, _, _, progress, ⟨start, close, original⟩, sound⟩ :=
    readLocal_sound valid started grammatical (fun _ => rfl) (fun _ _ found => Prefix.closed_sound prior found) read
  have count : p.locals.length = outer.functions.items.length := by
    simpa only [List.length_map] using congrArg List.length matched.firsts
  refine ⟨finishLocal_valid valid header original.extent.2.2, progress,
    Prefix.appendLocal_valid prior sound (by intro _ _ _; rfl), Prefix.matches_append_local matched header body,
    body, start, close, original, rfl, ?_⟩
  intro globals
  rw [← count]
  exact p.appendLocal_new _ globals

end Silver.ScalarFunctions.ExpressionFunctions
