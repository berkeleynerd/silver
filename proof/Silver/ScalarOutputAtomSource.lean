module

public import Silver.ScalarOutputArrayAtom
public import Silver.ScalarOutputCallEffects
public import Silver.ScalarFlowReader

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.AtomSource
open SourceBridge Predicate PackageBindings ScalarFunctions ScalarReadEffects

abbrev Frame := ArrayAtom.Frame ActiveFlow ParseContext Visibility.Catalog WatchedObject

structure Calls where
  skipAt : Source → Nat → Nat
  reference : Source → Nat → QualifiedNames.Reference
  scalarIndex : Source → Environment → Nat → Nat → Nat → Nat → Nat
  arrayIndex : Source → ArrayBindings.Table → Nat → Nat → Nat
  number : Source → Nat → ScalarLiteral.Result
  literal : ScalarLiteral.Result → Bool → FullResult
  sameName : PackageBindings.Text → NameSpan → NameSpan → Bool
  bindingAt : Environment → ActiveFlow → Nat → Nat → Binding
  normalize : Integer.Interval → Integer.Interval
  bindingRead : Visibility.Catalog → WatchedObject → NameSpan → ScalarKind → Bool → ReadEffect
  token : Source → Nat → Nat → Nat
  userCall : Source → ParseContext → Nat → ActiveFlow → Visibility.Catalog → ScalarKind →
    NameSpan → ArrayReadMode → WatchedObject → ArrayBindings.InitializerCells.Storage → FullResult
  readAttribute : Source → Nat → Environment → ArrayBindings.Table → Nat → Nat → FullResult
  arrayAtom : Frame → Source → Nat → Nat → FullResult

structure Locals where
  first : Nat
  reference : QualifiedNames.Reference
  headName : NameSpan
  index : Nat
  target : Nat

/-- Each name, including the two masks and the declaration identity used for
reads, is taken from its original native argument or table. -/
def locals (c : Calls) (f : Frame) (text : Source) (p : Nat) : Locals :=
  let first := c.skipAt text p
  let ref := c.reference text first
  let head := if ref.qualifierFirst = 0 then ⟨ref.first, ref.after⟩ else ⟨ref.qualifierFirst, ref.qualifierAfter⟩
  ⟨first, ref, head, c.scalarIndex text f.names ref.first ref.after ref.qualifierFirst ref.qualifierAfter,
    if ref.qualifierFirst = 0 then c.arrayIndex text f.arrays ref.first ref.after else 0⟩

def declarations := expectedTokens "declare First : constant Literal_Position := Skip_At (Text, Position); Reference : constant Scalar_Expressions.Name_Reference := Scalar_Expressions.Read_Reference (Text, First); After : constant Literal_Position := Reference.After; Head_Name : constant Packages.Name_Span := (if Reference.Qualifier_First = 0 then (Reference.First, After) else (Reference.Qualifier_First, Reference.Qualifier_After)); Index : constant Scalar_Expressions.Binding_Count := Scalar_Expressions.Lookup (Text, Names, Reference.First, After, Reference.Qualifier_First, Reference.Qualifier_After); Target : constant Array_Bindings.Binding_Count := (if Reference.Qualifier_First = 0 then Array_Bindings.Lookup (Text, Arrays, Reference.First, After) else 0); begin ("

inductive Guard
  | outside | number | unnamed | masked | scalar | call | qualified | attribute | cannotIndex

def Guard.render : Guard → List String
  | .outside => expectedTokens "First = 0 or else First > Text'Last"
  | .number => expectedTokens "Number.After /= 0"
  | .unnamed => expectedTokens "After = 0"
  | .masked => expectedTokens "Packages.Same_Name (Text, (Mask_First, Mask_After), Head_Name) or else Packages.Same_Name (Text, (Exec_Context.Mask_First, Exec_Context.Mask_After), Head_Name)"
  | .scalar => expectedTokens "Index /= 0"
  | .call => expectedTokens "Catalog.Role /= No_User_Calls and then (Reference.Qualifier_First /= 0 or else (Target = 0 and then Take_Token (Text, After, Apostrophe) = 0))"
  | .qualified => expectedTokens "Reference.Qualifier_First /= 0"
  | .attribute => expectedTokens "Take_Token (Text, After, Apostrophe) /= 0"
  | .cannotIndex => expectedTokens "Target = 0 or else Array_Reads = Scalar_Expressions.No_Elements or else (Array_Reads = Scalar_Expressions.Mutable_Elements and then not Arrays.Items (Target).Mutable)"

def Guard.eval (c : Calls) (f : Frame) (text : Source) (l : Locals) (mode : ArrayReadMode) (n : ScalarLiteral.Result) : Guard → Bool
  | .outside => decide (l.first = 0 ∨ l.first > text.length)
  | .number => decide (n.after ≠ 0)
  | .unnamed => decide (l.reference.after = 0)
  | .masked => c.sameName ⟨1, text⟩ ⟨f.maskFirst, f.maskAfter⟩ l.headName ||
      c.sameName ⟨1, text⟩ ⟨f.execContext.maskFirst, f.execContext.maskAfter⟩ l.headName
  | .scalar => decide (l.index ≠ 0)
  | .call => decide (f.catalog.role ≠ .noUserCalls ∧
      (l.reference.qualifierFirst ≠ 0 ∨ (l.target = 0 ∧ c.token text l.reference.after 39 = 0)))
  | .qualified => decide (l.reference.qualifierFirst ≠ 0)
  | .attribute => decide (c.token text l.reference.after 39 ≠ 0)
  | .cannotIndex => decide (l.target = 0 ∨ mode = .noElements ∨
      (mode = .mutableElements ∧ (ArrayBindings.binding f.arrays.items l.target).mutable = false))

inductive Value | invalid | literal | scalar | call | attribute | array

def Value.render : Value → List String
  | .invalid => expectedTokens "Scalar_Expressions.Invalid"
  | .literal => expectedTokens "Scalar_Expressions.Literal_Result (Number, False)"
  | .scalar => expectedTokens "(After, Scalars.Normalize (Scalar_Binding_At (Names, Facts, Declaration_Count, Index).Bounds), 1, Names.Items (Index).Static, Binding_Read (Catalog, Watch, (Names.Items (Index).First, Names.Items (Index).After), Functions.Integer_Kind, Reference.Qualifier_First /= 0))"
  | .call => expectedTokens "Read_User_Call (Text, Exec_Context, Position, Facts, Catalog, Functions.Integer_Kind, ((Mask_First, Mask_After), Array_Reads, Watch), Initials)"
  | .attribute => expectedTokens "Scalar_Expressions.Read_Array_Attribute (Text, Position, Names, Arrays, Mask_First, Mask_After)"
  | .array => expectedTokens "Read_Array_Atom (Text, After, Names, Mask_First, Mask_After, Target, Arrays, Initials, Elaborating, Facts, Declaration_Count, Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch)"

def Value.eval (c : Calls) (f : Frame) (text : Source) (p : Nat) (l : Locals) (mode : ArrayReadMode) (n : ScalarLiteral.Result) : Value → FullResult
  | .invalid => fullInvalid
  | .literal => c.literal n false
  | .scalar =>
      let row := binding f.names l.index
      ⟨⟨l.reference.after, c.normalize (c.bindingAt f.names f.facts f.declarationCount l.index).bounds, 1, row.isStatic⟩,
        c.bindingRead f.catalog f.watch ⟨row.first, row.after⟩ .integer (decide (l.reference.qualifierFirst ≠ 0))⟩
  | .call => c.userCall text f.execContext p f.facts f.catalog .integer
      ⟨f.maskFirst, f.maskAfter⟩ mode f.watch f.initials
  | .attribute => c.readAttribute text p f.names f.arrays f.maskFirst f.maskAfter
  | .array => c.arrayAtom f text l.reference.after l.target

inductive Alternatives
  | when (guard : Guard) (value : Value) (rest : Alternatives)
  | otherwise (value : Value)

def Alternatives.render : Alternatives → List String
  | .when g v rest => ["elsif"] ++ g.render ++ ["then"] ++ v.render ++ rest.render
  | .otherwise v => ["else"] ++ v.render

def Alternatives.select (test : Guard → Bool) : Alternatives → Value
  | .when g v rest => if test g then v else rest.select test
  | .otherwise v => v

def afterLiteral : Alternatives := .when .unnamed .invalid <| .when .masked .invalid <| .when .scalar .scalar <|
  .when .call .call <| .when .qualified .invalid <| .when .attribute .attribute <| .when .cannotIndex .invalid (.otherwise .array)

inductive Body
  | result (v : Value)
  | choose (guard : Guard) (yes no : Body)
  | firstMatch (guard : Guard) (first : Value) (rest : Alternatives)
  | prepare (next : Body)
  | number (next : Body)

def Body.render : Body → List String
  | .result v => v.render
  | .choose g y n => ["if"] ++ g.render ++ ["then"] ++ y.render ++ ["else"] ++ n.render
  | .firstMatch g v rest => ["if"] ++ g.render ++ ["then"] ++ v.render ++ rest.render
  | .prepare next => declarations ++ next.render ++ [")"]
  | .number next => expectedTokens "(declare Number : constant Silver_Scalar_Literals.Literal_Result := Silver_Scalar_Literals.Read_Integer (Text, First); begin (" ++ next.render ++ [")", ")"]

def Body.eval (c : Calls) (f : Frame) (text : Source) (p : Nat) (mode : ArrayReadMode)
    (l : Locals) (n : ScalarLiteral.Result) : Body → FullResult
  | .result v => v.eval c f text p l mode n
  | .choose g y no => if g.eval c f text l mode n then y.eval c f text p mode l n else no.eval c f text p mode l n
  | .firstMatch g v rest =>
      let test := Guard.eval c f text l mode n
      (if test g then v else rest.select test).eval c f text p l mode n
  | .prepare next => next.eval c f text p mode (locals c f text p) n
  | .number next => next.eval c f text p mode l (c.number text l.first)

def implementation : Body := .prepare (.choose .outside (.result .invalid) (.number (.firstMatch .number .literal afterLiteral)))

def evaluate (c : Calls) (f : Frame) (text : Source) (p : Nat) (mode : ArrayReadMode) : FullResult :=
  implementation.eval c f text p mode ⟨0, {}, ⟨0, 0⟩, 0, 0⟩ ScalarLiteral.invalid

def modelCalls
    (userCall : Source → ParseContext → Nat → ActiveFlow → Visibility.Catalog → ScalarKind → NameSpan →
      ArrayReadMode → WatchedObject → ArrayBindings.InitializerCells.Storage → FullResult)
    (arrayAtom : Frame → Source → Nat → Nat → FullResult) : Calls where
  skipAt := skip
  reference := readReference
  scalarIndex := @lookup
  arrayIndex text arrays := ArrayBindings.lookup text arrays.items
  number := ScalarLiteral.read
  literal := fullLiteralResult
  sameName := PackageBindings.sameName
  bindingAt := FlowReader.bindingAt
  normalize := Integer.Interval.normalize
  bindingRead catalog watch definition kind qualified := OutputReadEffects.bindingBody.eval OutputReadEffects.modelCalls
    ⟨catalog, watch, definition, kind, qualified, none, 0, noReads⟩
  token := symbol
  userCall := userCall
  readAttribute text p names arrays first after := ⟨ArrayAttributes.read text p names arrays first after false, noReads⟩
  arrayAtom := arrayAtom

def header := positionalFormals ++ tableFormals ++ executionFormals true

structure Checked (tokens : List String) : Prop where
  signature : functionHeader "read_atom" "is" tokens = some header
  body : qualifiedExpressionBody "read_atom" tokens = some implementation.render

theorem watch_projection (c : Calls) (f : Frame) (text : Source) (p : Nat) (mode : ArrayReadMode) (w : WatchedObject)
    (call : (c.userCall text f.execContext p f.facts f.catalog .integer ⟨f.maskFirst, f.maskAfter⟩ mode w f.initials).toResult =
      (c.userCall text f.execContext p f.facts f.catalog .integer ⟨f.maskFirst, f.maskAfter⟩ mode f.watch f.initials).toResult)
    (array : ∀ q i, (c.arrayAtom {f with watch := w} text q i).toResult = (c.arrayAtom f text q i).toResult) :
    (evaluate c {f with watch := w} text p mode).toResult = (evaluate c f text p mode).toResult := by
  let l := locals c f text p
  have sameLocals : locals c {f with watch := w} text p = l := rfl
  have sameTest (n : ScalarLiteral.Result) : Guard.eval c {f with watch := w} text l mode n = Guard.eval c f text l mode n := by
    funext g; cases g <;> rfl
  simp only [evaluate, implementation, Body.eval, sameLocals, show locals c f text p = l from rfl, sameTest]
  split
  · rfl
  · generalize (if Guard.eval c f text l mode (c.number text l.first) .number then _ else _) = value
    cases value <;> first | rfl | exact call | exact array _ _

end Silver.ScalarExpression.Native.OutputReader.AtomSource
