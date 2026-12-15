module

public import Silver.ScalarInitializerMainChoices
public import Silver.ComposeBooleanDeclarationSource

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.NativeBoolean
open Occurrence Predicate Compose SourceBridge

def signature := expectedTokens "(Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State"

def aspects := expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Function_Catalog (Text, Catalog) and then Valid_State (Text, State)," ++
  expectedTokens "Post => Valid_State (Text, Boolean_Declaration_At'Result) and then (Boolean_Declaration_At'Result.Position = 0 or else (Boolean_Declaration_At'Result.Position > State.Position" ++
  expectedTokens "and then Boolean_Declaration_At'Result.Functions = State.Functions and then Boolean_Declaration_At'Result.Procedures = State.Procedures" ++
  expectedTokens "and then Boolean_Declaration_At'Result.First_Procedure_Parameter = State.First_Procedure_Parameter and then Boolean_Declaration_At'Result.First_Parameter = State.First_Parameter and then Boolean_Declaration_At'Result.Pure = State.Pure))"

/-- The active declaration uses the full condition result and its original
catalogue. The earlier commands, guards and name fields share the checked
Boolean declaration tree. -/
def syntaxOf : BooleanDeclarationNative.ConditionSyntax where
  read position facts initialValues := BooleanDeclarationNative.call ["read_condition_into"]
    [["text"], ["context"], position.render, facts.render, ["value"], initialValues.render,
      ["catalog", "=>", "catalog"]]
  returned
    | .addBoolean position first after mutable =>
      BooleanDeclarationNative.renderBooleanBinding position.render
        (expectedTokens ", Direct_Uses => Names.With_Validity_Query (State.Direct_Uses, Value.Reads.Queries_Validity), Direct_Callees => Packages.Union_Callees (State.Direct_Callees, Value.Reads.Direct_Callees)")
        first.render after.render mutable.render
    | _ => []

def bodyTokens : List String :=
  BooleanDeclarationNative.body.renderWith syntaxOf ++ expectedTokens "end Boolean_Declaration_At;"

structure Checked (tokens : List String) : Prop where
  declaration : functionHeader "boolean_declaration_at" ";" tokens = some (signature ++ aspects)
  header : functionHeader "boolean_declaration_at" "is" tokens = some signature
  body : BooleanDeclarationNative.SourceChecks.ordinaryFunction "boolean_declaration_at" tokens = some bodyTokens

abbrev Reader := Source → ParseContext → Nat → ActiveFlow → Nat → ArrayBindings.InitializerCells.Storage → Visibility.Catalog → ConditionResult × ScalarReadEffects.ReadEffect

/-- The physical caller supplies the interval-valued State.Array_Names.Values
at this reached call. The result record supplies both the cursor read by
Take_Token and the validity observation used by the successful return. -/
def imports (i : BooleanDeclarationNative.Imports) (reader : Reader)
    (cells : ArrayBindings.InitializerCells.Storage) (catalog : Visibility.Catalog) :
    BooleanDeclarationNative.ConditionUse (Option ScalarReadEffects.ReadEffect) where
  read frame position facts _ :=
    let result := reader frame.text frame.context.model position facts frame.valueCount cells catalog
    (result.1, some result.2)
  returned observation frame value :=
    match observation, value with
    | some reads, .addBoolean position first after mutable =>
      let installed := (BooleanDeclarationNative.Expr.addBoolean position first after mutable).eval i frame
      {installed with
        directUses := frame.state.directUses.withValidityQuery reads.queriesValidity
        directCallees := PackageBindings.unionCallees frame.state.directCallees reads.directCallees}
    | _, _ => i.invalid

def run (reader : Reader) (text : Source) (state : ParserState) (cells : ArrayBindings.InitializerCells.Storage)
    (arguments : Bool) (catalog : Visibility.Catalog) : ParserState :=
  let i := BooleanDeclarationNative.modelImports
  BooleanDeclarationNative.body.evalWith i (imports i reader cells catalog) none {text, state, arguments}

def finish (text : Source) (state : ParserState) (arguments : Bool) (value : Nat × DeclarationEffects) : ParserState :=
  let parts := booleanDeclarationParts text state
  if !booleanDeclarationReady text state arguments parts then invalidState else
    let following := fixedAfter text value.1 ";" false
    if following ≤ state.position then invalidState else
      {addBooleanBinding state parts following with
        directUses := state.directUses.withValidityQuery value.2.queriesValidity
        directCallees := PackageBindings.unionCallees state.directCallees value.2.directCallees}

theorem run_eq (reader : Reader) (text : Source) (state : ParserState) (cells : ArrayBindings.InitializerCells.Storage)
    (arguments : Bool) (catalog : Visibility.Catalog) :
    let parts := booleanDeclarationParts text state
    run reader text state cells arguments catalog = finish text state arguments
      (observed (reader text (booleanDeclarationContext state parts) parts.valueFirst (booleanDeclarationFacts state)
        state.scalarNames.length cells catalog)) := by
  have equation (i : BooleanDeclarationNative.Imports) :
      BooleanDeclarationNative.body.evalWith i (imports i reader cells catalog) none {text, state, arguments} =
        (let p := BooleanDeclarationNative.parts i text state
         if BooleanDeclarationNative.reject i text state arguments p then i.invalid else
           let c := BooleanDeclarationNative.elaborationContext i state p
           let value := reader text c.model p.valueFirst (i.initialFlow c) state.scalarNames.length cells catalog
           let following := i.take text value.1.after .semicolon
           if following ≤ state.position then i.invalid else
             {addBooleanBinding state p following with
               directUses := state.directUses.withValidityQuery value.2.queriesValidity,
               directCallees := PackageBindings.unionCallees state.directCallees value.2.directCallees}) := by
    dsimp +instances only [BooleanDeclarationNative.body, BooleanDeclarationNative.Command.evalWith,
      BooleanDeclarationNative.Expr.eval, BooleanDeclarationNative.Frame.withLocal, imports, addBooleanBinding,
      BooleanDeclarationNative.rejected, BooleanDeclarationNative.parts, BooleanDeclarationNative.reject,
      BooleanDeclarationNative.elaborationContext, BooleanDeclarationNative.Mark.hidden]
    simp only [reduceCtorEq, ↓reduceIte, decide_eq_true_eq]
  rw [run, equation]
  simp only [BooleanDeclarationNative.model_parts, BooleanDeclarationNative.model_reject,
    BooleanDeclarationNative.model_context, observed, finish]
  rfl

theorem finish_congr {text state arguments} {a b : Nat × DeclarationEffects}
    (same : booleanDeclarationReady text state arguments (booleanDeclarationParts text state) = true → a = b) :
    finish text state arguments a = finish text state arguments b := by
  cases ready : booleanDeclarationReady text state arguments (booleanDeclarationParts text state) with
  | false => simp only [finish, ready, Bool.not_false, ↓reduceIte]
  | true => rw [same ready]

/-- A rejected mixed condition and a rejected header both reconstruct the
native invalid state. An accepted term installs the exact written Boolean
name, mutability, semicolon cursor and validity observation. -/
theorem projected (file : OriginalFile) (arguments : Bool) (state : ParserState) (facts : Facts)
    (ctx : EntryContext) (s : Scope) (g : StoredReaders file) :
    let parts := booleanDeclarationParts file.prefixBytes state
    let candidate := Mixed.checkBoolean (booleanDeclarationGrammar state g.booleans) (s.caller ctx facts)
      (s.earlier (Packages.initialState ctx.schema)) parts.valueFirst (initializerFlow state parts.first parts.after facts.cells)
    finish file.prefixBytes state arguments (cursor candidate, effects candidate) = MainDispatch.project (fun r : BooleanDeclarationRead =>
      r.nextState file state) (readBooleanDeclaration file arguments state facts ctx s g.booleans) := by
  let text := file.prefixBytes
  let parts := booleanDeclarationParts text state
  let candidate := Mixed.checkBoolean (booleanDeclarationGrammar state g.booleans) (s.caller ctx facts)
    (s.earlier (Packages.initialState ctx.schema)) parts.valueFirst (initializerFlow state parts.first parts.after facts.cells)
  change finish text state arguments (cursor candidate, effects candidate) = _
  change (if !booleanDeclarationReady text state arguments parts then invalidState else
    let following := fixedAfter text (cursor candidate) ";" false
    if following ≤ state.position then invalidState else
      {addBooleanBinding state parts following with
        directUses := state.directUses.withValidityQuery (queries candidate)
        directCallees := PackageBindings.unionCallees state.directCallees (effects candidate).directCallees}) =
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
