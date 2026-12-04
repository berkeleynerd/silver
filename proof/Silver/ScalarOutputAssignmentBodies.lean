module

public import Silver.ScalarCallMixedAssignments
public import Silver.ComposeBooleanDeclarationSource

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Assignments.Native
open Predicate PackageBindings ScalarReadEffects ScalarExpression.Native SourceBridge ApplicationPackages

inductive Kind | integer | boolean

/-- The assignment tests only these projections of a full typed RHS. Its
Boolean branch never uses the Integer interval or either physical outcome. -/
structure Value where
  after : Nat
  bounds : Integer.Interval
  reads : ReadEffect

structure Readers (text : Source) where
  integer : ParseContext → Nat → ActiveFlow → Visibility.Catalog → FullResult
  boolean : ParseContext → Nat → ActiveFlow → Visibility.Catalog → ConditionResult × ReadEffect

def Kind.value {text : Source} (k : Kind) (calls : Readers text) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (scan : BodyScan) : Value :=
  let start := scalarAssignmentStart text scan
  match k with
  | .integer => let v := calls.integer ctx start scan.facts catalog; ⟨v.after, v.bounds, v.reads⟩
  | .boolean => let v := calls.boolean ctx start scan.facts catalog; ⟨v.1.after, .empty, v.2⟩

def Kind.target : Kind → Source → ParseContext → Nat → Nat
  | .integer => scalarTarget
  | .boolean => booleanTarget

def Kind.row : Kind → String | .integer => "scalar_names" | .boolean => "boolean_names"
def Kind.name : Kind → String | .integer => "scalar_assignment_body" | .boolean => "boolean_assignment_body"

def Kind.declarations (kind : Kind) : List String :=
  expectedTokens "First : constant Literal_Position := Skip_At (Text, Scan.Position); After : constant Literal_Position := Name_After (Text, First);" ++
    match kind with
    | .integer => expectedTokens "Target : constant Scalar_Expressions.Binding_Count := Scalar_Expressions.Lookup (Text, Context.Scalar_Names, First, After); Value : constant Scalar_Expressions.Expression_Result := Read_Scalar_In_Flow (Text, Context, Take_Token (Text, After, Assignment), Scan.Facts, Catalog => Catalog); begin"
    | .boolean => expectedTokens "Target : constant Boolean_Count := Boolean_Target (Text, Context, Scan.Position); Value : Condition_Result (Scan.Count); begin Read_Condition_Into (Text, Context, Take_Token (Text, After, Assignment), Scan.Facts, Value, Catalog => Catalog);"

inductive Guard | missing | immutable | noProgress | empty | below | above

def Guard.render (kind : Kind) : Guard → List String
  | .missing => expectedTokens "Target = 0"
  | .immutable => ["not", "context", ".", kind.row] ++ expectedTokens ".Items (Target).Mutable"
  | .noProgress => expectedTokens "Value.After <= Scan.Position"
  | .empty => expectedTokens "Scalars.Is_Empty (Value.Bounds)"
  | .below => expectedTokens "Value.Bounds.Lower < Context.Scalar_Names.Items (Target).Declared_Bounds.Lower"
  | .above => expectedTokens "Value.Bounds.Upper > Context.Scalar_Names.Items (Target).Declared_Bounds.Upper"

def Guard.eval (kind : Kind) (ctx : ParseContext) (scan : BodyScan) (target : Nat) (v : Value) : Guard → Bool
  | .missing => decide (target = 0)
  | .immutable => match kind with
      | .integer => !(ScalarExpression.binding ctx.scalarNames target).mutable
      | .boolean => !(BooleanBindings.binding ctx.booleanNames target).mutable
  | .noProgress => decide (v.after ≤ scan.position)
  | .empty => v.bounds.isEmpty
  | .below => decide (v.bounds.lower < (ScalarExpression.binding ctx.scalarNames target).declaredBounds.lower)
  | .above => decide (v.bounds.upper > (ScalarExpression.binding ctx.scalarNames target).declaredBounds.upper)

inductive Field | position | assigned | reads | writes | bounds

def Field.place : Field → List String
  | .position => ["position"] | .assigned => ["assigned"] | .reads => ["reads"] | .writes => ["writes"]
  | .bounds => expectedTokens "Facts.Values (Target)"

def Kind.writeKind : Kind → ScalarKind | .integer => .integer | .boolean => .boolean

def Kind.definition (kind : Kind) (ctx : ParseContext) (target : Nat) : NameSpan := match kind with
  | .integer => let row := ScalarExpression.binding ctx.scalarNames target; ⟨row.first, row.after⟩
  | .boolean => let row := BooleanBindings.binding ctx.booleanNames target; ⟨row.first, row.after⟩

def Field.value (kind : Kind) : Field → List String
  | .position => expectedTokens "Value.After"
  | .assigned => ["true"]
  | .reads => expectedTokens "Scalar_Expressions.Union_Reads (Scan.Reads, Value.Reads)"
  | .writes => expectedTokens "Packages.Union (Scan.Writes, Binding_Read (Catalog, No_Watched_Object, (Context." ++ [kind.row] ++
      expectedTokens ".Items (Target).First, Context." ++ [kind.row] ++ expectedTokens ".Items (Target).After), Functions." ++
      [match kind with | .integer => "integer_kind" | .boolean => "boolean_kind"] ++ expectedTokens ", False).State_Reads)"
  | .bounds => expectedTokens "Value.Bounds"

def Field.update (kind : Kind) (ctx : ParseContext) (catalog : Visibility.Catalog) (target : Nat) (v : Value)
    (input output : ApplicationScan) : Field → ApplicationScan
  | .position => {output with scan := {output.scan with position := v.after}}
  | .assigned => {output with scan := {output.scan with assigned := true}}
  | .reads => output.withReadEffect (unionReads input.readEffect v.reads)
  | .writes =>
    let written := ReadEffects.bindingRead ⟨ctx, catalog, none⟩ (kind.definition ctx target) kind.writeKind false
    {output with writes := stateUnion input.writes written.stateReads}
  | .bounds => {output with scan := {output.scan with facts := output.scan.facts.replace target v.bounds}}

structure Body where
  kind : Kind
  tests : List Guard
  fields : List Field

def implementation : Kind → Body
  | .integer => ⟨.integer, [.missing, .immutable, .noProgress, .empty, .below, .above], [.position, .assigned, .reads, .writes, .bounds]⟩
  | .boolean => ⟨.boolean, [.missing, .immutable, .noProgress], [.position, .assigned, .reads, .writes]⟩

def Body.render (body : Body) : List String :=
  body.kind.declarations ++ ["if"] ++ List.intercalate ["or", "else"] (body.tests.map (Guard.render body.kind)) ++
    expectedTokens "then return Invalid_Body (Scan); end if;" ++ (match body.kind with
    | .integer => expectedTokens "return Result : Body_Scan (Scan.Count) do Result := Scan;" ++
        (body.fields.flatMap fun f => ["result", "."] ++ f.place ++ [":="] ++ Field.value body.kind f ++ [";"]) ++ expectedTokens "end return;"
    | .boolean => expectedTokens "return (Scan with delta" ++
        List.intercalate [","] (body.fields.map fun f => f.place ++ ["=>"] ++ Field.value body.kind f) ++ [")", ";"]) ++
    ["end", body.kind.name, ";"]

def Body.apply (body : Body) (text : Source) (ctx : ParseContext) (catalog : Visibility.Catalog) (input : ApplicationScan)
    (v : Value) : ApplicationScan :=
  let target := body.kind.target text ctx input.scan.position
  if body.tests.any (Guard.eval body.kind ctx input.scan target v) then
    invalidApplication input
  else body.fields.foldl (fun result field => field.update body.kind ctx catalog target v input result) input

def RhsSourceKind : Rhs → Kind | .integer _ => .integer | .boolean _ => .boolean

def sourceValue (ctx : ParseContext) (catalog : Visibility.Catalog) (rhs : Rhs) : Value :=
  ⟨rhs.after, rhs.callResult.bounds, ReadEffects.complete ⟨ctx, catalog, none⟩ rhs.expression.term rhs.expression.nested⟩

/-- Bind both result records to the same original reading. The writes include
the current target's defining span, and all inactive mask slots are preserved. -/
theorem assignment_denotation (text : Source) (ctx : ParseContext) (catalog : Visibility.Catalog) (input : ApplicationScan)
    (rhs : Rhs) : (implementation (RhsSourceKind rhs)).apply text ctx catalog input (sourceValue ctx catalog rhs) =
      rhs.finish text ctx catalog input := by
  cases rhs with
  | integer v =>
    let slot := scalarTarget text ctx input.scan.position
    let row := ScalarExpression.binding ctx.scalarNames slot
    by_cases fail : slot = 0 ∨ !row.mutable ∨ v.original.after ≤ input.scan.position ∨ v.bounds.isEmpty ∨
        v.bounds.lower < row.declaredBounds.lower ∨ v.bounds.upper > row.declaredBounds.upper
    all_goals simp only [Body.apply, implementation, RhsSourceKind, sourceValue, List.any_cons, List.any_nil,
      Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, Guard.eval, Kind.target, Rhs.after, Rhs.callResult,
      Rhs.finish, Rhs.scan, integerScan, Rhs.expression, Parsed.input, slot, row] at fail ⊢
    · simp only [fail, ↓reduceIte, invalidApplication, invalidBody]
    · have later : v.original.after ≠ 0 := by omega
      simp only [fail, ↓reduceIte, List.foldl_cons, List.foldl_nil, Field.update, Kind.definition, Kind.writeKind, writeReads, ApplicationScan.withReadEffect, later]
  | boolean v =>
    let slot := booleanTarget text ctx input.scan.position
    by_cases fail : slot = 0 ∨ !(BooleanBindings.binding ctx.booleanNames slot).mutable ∨ v.original.after ≤ input.scan.position
    all_goals simp only [Body.apply, implementation, RhsSourceKind, sourceValue, List.any_cons, List.any_nil,
      Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, Guard.eval, Kind.target, Rhs.after, Rhs.callResult,
      Rhs.finish, Rhs.scan, booleanScan, Rhs.expression, Parsed.input, slot] at fail ⊢
    · simp only [fail, ↓reduceIte, invalidApplication, invalidBody]
    · have later : v.original.after ≠ 0 := by omega
      simp only [fail, ↓reduceIte, List.foldl_cons, List.foldl_nil, Field.update, Kind.definition, Kind.writeKind, writeReads, ApplicationScan.withReadEffect, later]

def header := expectedTokens "(Text : String; Context : Body_Context; Scan : Body_Scan; Catalog : Function_Catalog) return Body_Scan"

structure Checked (tokens : List String) : Prop where
  signature : ∀ k : Kind, functionHeader k.name "is" tokens = some header
  body : ∀ k : Kind, Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction k.name tokens = some (implementation k).render

end Silver.ScalarFunctions.Occurrence.Mixed.Assignments.Native
