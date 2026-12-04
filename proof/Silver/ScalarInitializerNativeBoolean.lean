module

public import Silver.ScalarInitializerMainChoices
public import Silver.ComposeBooleanDeclarationCandidate

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.NativeBoolean
open Occurrence Predicate Compose SourceBridge

def signature := expectedTokens "(Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State"

def aspects := expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Function_Catalog (Text, Catalog) and then Valid_State (Text, State)," ++
  expectedTokens "Post => Valid_State (Text, Boolean_Declaration_At'Result) and then (Boolean_Declaration_At'Result.Position = 0 or else (Boolean_Declaration_At'Result.Position > State.Position" ++
  expectedTokens "and then Boolean_Declaration_At'Result.Functions = State.Functions and then Boolean_Declaration_At'Result.Procedures = State.Procedures" ++
  expectedTokens "and then Boolean_Declaration_At'Result.First_Procedure_Parameter = State.First_Procedure_Parameter and then Boolean_Declaration_At'Result.First_Parameter = State.First_Parameter and then Boolean_Declaration_At'Result.Pure = State.Pure))"

def conditionArguments := expectedTokens "Read_Condition_Into (Text, Context, Value_First, Initial_Flow (Context), Value, State.Array_Names.Values"

def beforeCondition := BooleanDeclarationNative.rendered.takeWhile (· != "read_condition_into")

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem existingCondition :
    (BooleanDeclarationNative.rendered.drop beforeCondition.length).take (conditionArguments.length + 2) =
      conditionArguments ++ [")", ";"] := by
  unfold beforeCondition
  rw [BooleanDeclarationNative.SourceChecks.candidate_matches]
  decide +kernel

/-- The preceding and following commands are rendered directly by the
existing command tree. Only its unique condition call gains the catalogue. -/
def bodyTokens := beforeCondition ++ conditionArguments ++ expectedTokens ", Catalog => Catalog);" ++
  BooleanDeclarationNative.rendered.drop (beforeCondition.length + conditionArguments.length + 2)

structure Checked (tokens : List String) : Prop where
  declaration : functionHeader "boolean_declaration_at" ";" tokens = some (signature ++ aspects)
  header : functionHeader "boolean_declaration_at" "is" tokens = some signature
  body : BooleanDeclarationNative.SourceChecks.ordinaryFunction "boolean_declaration_at" tokens = some bodyTokens

abbrev Reader := Source → ParseContext → Nat → ActiveFlow → Nat → ArrayBindings.InitializerCells.Storage → Visibility.Catalog → ConditionResult × ScalarReadEffects.ReadEffect

/-- The syntax of the unique call above fixes its source expression to
State.Array_Names.Values. The physical component field of that very state
is interval-valued. The old lexical command frame supplies the other
arguments, all of which are unchanged by this field projection. -/
def imports (reader : Reader) (cells : ArrayBindings.InitializerCells.Storage) (catalog : Visibility.Catalog) : BooleanDeclarationNative.Imports :=
  {BooleanDeclarationNative.modelImports with
    conditionInto := fun text c pos facts count _ => (reader text c.model pos facts count cells catalog).1}

def run (reader : Reader) (text : Source) (state : ParserState) (cells : ArrayBindings.InitializerCells.Storage)
    (arguments : Bool) (catalog : Visibility.Catalog) : ParserState :=
  BooleanDeclarationNative.body.eval (imports reader cells catalog) {text, state, arguments}

def finish (text : Source) (state : ParserState) (arguments : Bool) (cursor : Nat) : ParserState :=
  let parts := booleanDeclarationParts text state
  if !booleanDeclarationReady text state arguments parts then invalidState else
    let following := fixedAfter text cursor ";" false
    if following ≤ state.position then invalidState else addBooleanBinding state parts following

/-- At every input the command tree passes the original declaration
environment, physical array, condition slot count and catalogue to the
full result reader. The declaration observes only its final cursor. -/
theorem run_eq (reader : Reader) (text : Source) (state : ParserState) (cells : ArrayBindings.InitializerCells.Storage)
    (arguments : Bool) (catalog : Visibility.Catalog) :
    let parts := booleanDeclarationParts text state
    run reader text state cells arguments catalog = finish text state arguments
      (reader text (booleanDeclarationContext state parts) parts.valueFirst (booleanDeclarationFacts state)
        state.scalarNames.length cells catalog).1.after := by
  let i := imports reader cells catalog
  have parts (t : Source) (s : ParserState) : BooleanDeclarationNative.parts i t s = booleanDeclarationParts t s :=
    BooleanDeclarationNative.model_parts t s
  have reject (p : BooleanDeclarationParts) : BooleanDeclarationNative.reject i text state arguments p =
      !booleanDeclarationReady text state arguments p := BooleanDeclarationNative.model_reject text state arguments p
  have context (p : BooleanDeclarationParts) : (BooleanDeclarationNative.elaborationContext i state p).model =
      booleanDeclarationContext state p := BooleanDeclarationNative.model_context state p
  have facts (p : BooleanDeclarationParts) : i.initialFlow (BooleanDeclarationNative.elaborationContext i state p) =
      booleanDeclarationFacts state := BooleanDeclarationNative.model_facts state p
  change BooleanDeclarationNative.body.eval i _ = _
  rw [BooleanDeclarationNative.denotation]
  simp only [BooleanDeclarationNative.equation, parts, reject, facts, finish]
  change (if _ then invalidState else
    let after := (reader text (BooleanDeclarationNative.elaborationContext i state _).model _ _ _ _ catalog).1.after
    let following := fixedAfter text after ";" false
    if following ≤ state.position then invalidState else addBooleanBinding state _ following) = _
  rw [context]

def cursor : Option Mixed.CheckedBoolean → Nat
  | some value => value.original.after
  | none => 0

theorem finish_congr {text state arguments} {a b : Nat}
    (same : booleanDeclarationReady text state arguments (booleanDeclarationParts text state) = true → a = b) :
    finish text state arguments a = finish text state arguments b := by
  cases ready : booleanDeclarationReady text state arguments (booleanDeclarationParts text state) with
  | false => simp only [finish, ready, Bool.not_false, ↓reduceIte]
  | true => rw [same ready]

/-- A rejected mixed condition and a rejected header both reconstruct the
native invalid state. An accepted term installs the exact written Boolean
name, mutability and semicolon cursor. -/
theorem projected (file : OriginalFile) (arguments : Bool) (state : ParserState) (facts : Facts)
    (ctx : EntryContext) (s : Scope) (g : StoredReaders file) :
    let parts := booleanDeclarationParts file.prefixBytes state
    let candidate := Mixed.checkBoolean (booleanDeclarationGrammar state g.booleans) (s.caller ctx facts)
      (s.earlier (Packages.initialState ctx.schema)) parts.valueFirst (initializerFlow state parts.first parts.after facts.cells)
    finish file.prefixBytes state arguments (cursor candidate) = MainDispatch.project (fun r : BooleanDeclarationRead =>
      r.nextState file state) (readBooleanDeclaration file arguments state facts ctx s g.booleans) := by
  let text := file.prefixBytes
  let parts := booleanDeclarationParts text state
  let candidate := Mixed.checkBoolean (booleanDeclarationGrammar state g.booleans) (s.caller ctx facts)
    (s.earlier (Packages.initialState ctx.schema)) parts.valueFirst (initializerFlow state parts.first parts.after facts.cells)
  change finish text state arguments (cursor candidate) = _
  change (if !booleanDeclarationReady text state arguments parts then invalidState else
    let following := fixedAfter text (cursor candidate) ";" false
    if following ≤ state.position then invalidState else addBooleanBinding state parts following) =
    MainDispatch.project _ (if booleanDeclarationReady text state arguments parts then candidate.bind _ else none)
  cases ready : booleanDeclarationReady text state arguments parts with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases parsed : candidate with
    | none =>
      change (if fixedAfter text 0 ";" false ≤ state.position then _ else _) = invalidState
      exact ite_eq_left (show fixedAfter text 0 ";" false ≤ state.position from Nat.zero_le _)
    | some value =>
      let following := fixedAfter text value.original.after ";" false
      change (if following ≤ state.position then _ else _) = MainDispatch.project _ (if state.position < following then _ else _)
      by_cases advance : state.position < following
      · rw [ite_eq_right (Nat.not_le_of_gt advance), ite_eq_left advance]; rfl
      · rw [ite_eq_left (Nat.le_of_not_gt advance), ite_eq_right advance]; rfl

end Silver.ScalarFunctions.Initializers.NativeBoolean
