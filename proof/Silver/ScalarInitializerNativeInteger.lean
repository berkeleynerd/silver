module

public import Silver.ScalarInitializerMainChoices

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.NativeInteger
open Occurrence Predicate Compose SourceBridge

/-- The three fields of the native Integer_Initializer result inspected by
Scalar_Declaration_At. The original parsed expression remains available to
the source row which carries its checks and runs it. -/
structure Operand where
  after : Nat
  bounds : Integer.Interval
  isStatic : Bool

def Operand.fromSource (caller : Caller) : Option Mixed.CheckedInteger → Operand
  | none => ⟨0, .empty, false⟩
  | some value => ⟨value.original.after, value.bounds, value.original.value.term.isStatic caller.analysis.static⟩

structure Frame where
  text : Source
  state : ParserState
  arguments : Bool
  header : IntegerHeader
  value : Operand

def Frame.following (f : Frame) : Nat := fixedAfter f.text f.value.after ";" false

def Frame.install (f : Frame) : ParserState :=
  let h := f.header
  {f.state with
    position := f.following
    scalarNames := f.state.scalarNames ++ [{
      first := h.name.first
      after := h.name.after
      bounds := f.value.bounds
      isStatic := decide (h.constantAfter ≠ 0) && f.value.isStatic
      declaredBounds := h.constraint.bounds
      mutable := decide (h.constantAfter = 0)}]}

inductive Guard | name | mark | constraint | cursor | capacity | empty | lower | upper | reserved | text | scalar | array | arrayType

def Guard.tokens : Guard → List String
  | .name => expectedTokens "not New_Name_Allowed (Text, State, First, After, Arguments)"
  | .mark => expectedTokens "Type_After = 0"
  | .constraint => expectedTokens "Constraint.After = 0"
  | .cursor => expectedTokens "Following <= State.Position"
  | .capacity => expectedTokens "State.Scalar_Names.Count = Scalar_Expressions.Max_Bindings"
  | .empty => expectedTokens "Scalars.Is_Empty (Value.Bounds)"
  | .lower => expectedTokens "Value.Bounds.Lower < Constraint.Bounds.Lower"
  | .upper => expectedTokens "Constraint.Bounds.Upper < Value.Bounds.Upper"
  | .reserved => expectedTokens "Name_Is (Text, First, After, \"integer\")"
  | .text => expectedTokens "Lookup_Name (Text, State.Names, Type_First, Type_After) /= 0"
  | .scalar => expectedTokens "Scalar_Expressions.Lookup (Text, State.Scalar_Names, Type_First, Type_After) /= 0"
  | .array => expectedTokens "Array_Bindings.Lookup (Text, State.Array_Names.Names, Type_First, Type_After) /= 0"
  | .arrayType => expectedTokens "Array_Bindings.Lookup_Type (Text, State.Array_Names.Names.Types, Type_First, Type_After) /= 0"

def Guard.reject (f : Frame) : Guard → Bool
  | .name => !newNameAllowed f.text f.state f.header.name.first f.header.name.after f.arguments
  | .mark => decide (f.header.typeMark.after = 0)
  | .constraint => decide (f.header.constraint.after = 0)
  | .cursor => decide (f.following ≤ f.state.position)
  | .capacity => decide (f.state.scalarNames.length = ScalarExpression.maxBindings)
  | .empty => f.value.bounds.isEmpty
  | .lower => decide (f.value.bounds.lower < f.header.constraint.bounds.lower)
  | .upper => decide (f.header.constraint.bounds.upper < f.value.bounds.upper)
  | .reserved => Named.nameIs f.text f.header.name.first f.header.name.after ("integer".toList.map Char.toNat)
  | .text => decide (lookupName f.text f.state.names f.header.typeFirst f.header.typeMark.after ≠ 0)
  | .scalar => decide (ScalarExpression.lookup f.text f.state.scalarNames f.header.typeFirst f.header.typeMark.after ≠ 0)
  | .array => decide (ArrayBindings.lookup f.text f.state.arrayNames.names f.header.typeFirst f.header.typeMark.after ≠ 0)
  | .arrayType => decide (ArrayBindings.lookupType f.text f.state.arrayNames.types f.header.typeFirst f.header.typeMark.after ≠ 0)

def guards : List Guard :=
  [.name, .mark, .constraint, .cursor, .capacity, .empty, .lower, .upper, .reserved, .text, .scalar, .array, .arrayType]

def bodyTokens : List String :=
  expectedTokens "declare First : constant Literal_Position := Skip_At (Text, State.Position); After : constant Literal_Position := Name_After (Text, First);" ++
  expectedTokens "Colon_After : constant Literal_Position := Take_Token (Text, After, Colon); Constant_After : constant Literal_Position := Take_Token (Text, Colon_After, Constant_Keyword);" ++
  expectedTokens "Type_First : constant Literal_Position := Skip_At (Text, (if Constant_After /= 0 then Constant_After else Colon_After));" ++
  expectedTokens "Type_Mark : constant Scalar_Constraint_Result := Scalar_Type_At (Text, State, Type_First); Type_After : constant Literal_Position := Type_Mark.After;" ++
  expectedTokens "Constraint : constant Scalar_Constraint_Result := Scalar_Constraint_At (Text, Type_After, State.Scalar_Names, Type_Mark.Bounds, State.Array_Names.Names);" ++
  expectedTokens "Value : constant Scalar_Expressions.Expression_Result := Integer_Initializer (Text, State, Take_Token (Text, Constraint.After, Assignment), First, After, Catalog);" ++
  expectedTokens "Following : constant Literal_Position := Take_Token (Text, Value.After, Semicolon); begin (if" ++
  ((guards.map Guard.tokens).intersperse (expectedTokens "or else")).flatten ++
  expectedTokens "then Invalid_State else (State with delta Position => Following, Scalar_Names => Scalar_Expressions.Append (State.Scalar_Names," ++
  expectedTokens "(First, After, Value.Bounds, Constant_After /= 0 and then Value.Static, Constraint.Bounds, Constant_After = 0, 0, 0))))"

def initializerTokens : List String :=
  expectedTokens "declare Context : constant Body_Context := Initialization_Context (State, First, After);" ++
  expectedTokens "begin Read_Integer_Expression (Text, Position, Context.Scalar_Names, Context.Mask_First, Context.Mask_After," ++
  expectedTokens "Arrays => Context.Array_Names, Initials => State.Array_Names.Values, Elaborating => True, Facts => Initial_Flow (Context)," ++
  expectedTokens "Declaration_Count => Context.Declaration_Count, Exec_Context => Context, Catalog => Catalog)"

def signature : List String := expectedTokens "(Text : String; State : Parser_State; Arguments : Boolean; Catalog : Function_Catalog) return Parser_State"

def initializerSignature : List String := expectedTokens "(Text : String; State : Parser_State; Position, First, After : Literal_Position; Catalog : Function_Catalog) return Scalar_Expressions.Expression_Result"

def declarationContract := signature ++ expectedTokens
    "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Function_Catalog (Text, Catalog) and then Valid_State (Text, State)," ++ expectedTokens
    "Post => Valid_State (Text, Scalar_Declaration_At'Result) and then (Scalar_Declaration_At'Result.Position = 0 or else (Scalar_Declaration_At'Result.Position > State.Position" ++ expectedTokens
    "and then Scalar_Declaration_At'Result.Functions = State.Functions and then Scalar_Declaration_At'Result.Procedures = State.Procedures" ++ expectedTokens
    "and then Scalar_Declaration_At'Result.First_Procedure_Parameter = State.First_Procedure_Parameter and then Scalar_Declaration_At'Result.First_Parameter = State.First_Parameter and then Scalar_Declaration_At'Result.Pure = State.Pure))"

structure Checked (tokens : List String) : Prop where
  declaration : functionHeader "scalar_declaration_at" ";" tokens = some declarationContract
  header : functionHeader "scalar_declaration_at" "is" tokens = some signature
  body : expressionDeclaration "scalar_declaration_at" tokens = some (bodyTokens, [])
  initializerSpec : functionHeader "integer_initializer" ";" tokens = some (initializerSignature ++ expectedTokens
    "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1 and then After <= Text'Last + 1" ++ expectedTokens
    "and then Valid_State (Text, State) and then Valid_Function_Catalog (Text, Catalog), Post => (Runtime => (if Integer_Initializer'Result.After /= 0 then" ++ expectedTokens
    "Integer_Initializer'Result.After in Position + 1 .. Text'Last + 1), Static => Valid_Result_Reads (Catalog, No_Watched_Object, Integer_Initializer'Result.After, Integer_Initializer'Result.Reads))")
  initializerHeader : functionHeader "integer_initializer" "is" tokens = some initializerSignature
  initializerBody : expressionDeclaration "integer_initializer" tokens = some (initializerTokens, [])

def Frame.run (f : Frame) : ParserState := if guards.any (Guard.reject f) then invalidState else f.install

abbrev Reader := Source → Nat → ScalarExpression.Environment → Nat → Nat → ArrayBindings.Table →
  ArrayBindings.InitializerCells.Storage → Bool → Predicate.ActiveFlow → Nat → ParseContext → Visibility.Catalog →
    ScalarExpression.Native.FullResult

/-- The native scalar reader sees the complete pre-widening context, the
physical initialization table and the catalogue. Integer_Initializer
returns its full record, including reads and the operand count. -/
def initializer (read : Reader) (text : Source) (state : ParserState) (cells : ArrayBindings.InitializerCells.Storage)
    (position first after : Nat)
    (catalog : Visibility.Catalog) : ScalarExpression.Native.FullResult :=
  let c := initializationContext state first after
  read text position c.scalarNames c.maskFirst c.maskAfter c.arrayTable cells true
    (booleanDeclarationFacts state) c.declarationCount c catalog

def declaration (read : Reader) (text : Source) (state : ParserState) (cells : ArrayBindings.InitializerCells.Storage)
    (arguments : Bool) (catalog : Visibility.Catalog) :
    ParserState :=
  let h := integerHeader text state
  let v := initializer read text state cells h.valueFirst h.name.first h.name.after catalog
  (Frame.mk text state arguments h ⟨v.after, v.bounds, v.isStatic⟩).run

set_option maxHeartbeats 1000000 in
private theorem passes (f : Frame) :
    guards.any (Guard.reject f) = false ↔
    f.header.allowed f.text f.state f.arguments = true ∧ f.state.position < f.following ∧
      (!f.value.bounds.isEmpty && f.value.bounds.included f.header.constraint.bounds) = true := by
  cases empty : f.value.bounds.isEmpty <;>
    simp [guards, Guard.reject, IntegerHeader.allowed, Integer.Interval.included, empty,
      Nat.not_le, Int.not_lt] <;> grind only

private theorem Frame.rejectedHeader (f : Frame) (bad : f.header.allowed f.text f.state f.arguments ≠ true) :
    f.run = invalidState := by
  have reject : guards.any (Guard.reject f) = true :=
    Bool.eq_true_of_ne_false (fun ok => bad ((passes f).mp ok).1)
  exact ite_eq_left reject

theorem Frame.run_congr {text state arguments} {h : IntegerHeader} {a b : Operand} (same : h.allowed text state arguments = true → a = b) :
    (Frame.mk text state arguments h a).run = (Frame.mk text state arguments h b).run := by
  by_cases accepted : h.allowed text state arguments = true
  · rw [same accepted]
  · exact ((Frame.mk text state arguments h a).rejectedHeader accepted).trans
      ((Frame.mk text state arguments h b).rejectedHeader accepted).symm

/-- Integer_Initializer is called on the initialization context and the
written name mask, with the physical cell table in force at this declaration.
No expression can start at the missing assignment cursor. -/
def checkedOperand (file : OriginalFile) (state : ParserState) (facts : Facts) (ctx : EntryContext)
    (scope : Scope) (g : StoredReaders file) : Option Mixed.CheckedInteger :=
  let h := integerHeader file.prefixBytes state
  if h.valueFirst = 0 then none else
    Mixed.checkInteger (h.grammar state g.integers) (scope.caller ctx facts) (scope.earlier (Packages.initialState ctx.schema))
      h.valueFirst (initializerFlow state h.name.first h.name.after facts.cells)

theorem projected (file : OriginalFile) (arguments : Bool) (state : ParserState) (facts : Facts)
    (ctx : EntryContext) (scope : Scope) (g : StoredReaders file) :
    let h := integerHeader file.prefixBytes state
    let caller := scope.caller ctx facts
    let f : Frame := ⟨file.prefixBytes, state, arguments, h, Operand.fromSource caller (checkedOperand file state facts ctx scope g)⟩
    f.run = MainDispatch.project (fun r : IntegerDeclarationRead => r.nextState caller state)
      (readIntegerDeclaration file arguments state facts ctx scope g.integers) := by
  let h := integerHeader file.prefixBytes state
  let caller := scope.caller ctx facts
  let candidate := Mixed.checkInteger (h.grammar state g.integers) caller (scope.earlier (Packages.initialState ctx.schema))
    h.valueFirst (initializerFlow state h.name.first h.name.after facts.cells)
  let raw := checkedOperand file state facts ctx scope g
  let f : Frame := ⟨file.prefixBytes, state, arguments, h, Operand.fromSource caller raw⟩
  change f.run = _
  by_cases header : h.allowed file.prefixBytes state arguments = true ∧ h.valueFirst ≠ 0
  · have selected : raw = candidate := by unfold raw checkedOperand; exact ite_eq_right header.2
    cases input : candidate with
    | none =>
      have missing : raw = none := selected.trans input
      have failed : guards.any (Guard.reject f) = true := Bool.eq_true_of_ne_false fun ok => by
        have progress := ((passes f).mp ok).2.1
        change state.position < fixedAfter file.prefixBytes (Operand.fromSource caller raw).after ";" false at progress
        simp [missing, Operand.fromSource, fixedAfter] at progress
      rw [Frame.run, ite_eq_left failed]
      change invalidState = MainDispatch.project _ (if _ then (candidate.bind _) else _)
      rw [ite_eq_left header, input]; rfl
    | some v =>
      have parsed : raw = some v := selected.trans input
      let following := fixedAfter file.prefixBytes v.original.after ";" false
      let good := state.position < following ∧ (!v.bounds.isEmpty && v.bounds.included h.constraint.bounds) = true
      have accepted : guards.any (Guard.reject f) = false ↔ good := by
        rw [passes]
        change _ ↔ good
        simp only [f, Frame.following, parsed, Operand.fromSource, header.1, true_and]
        rfl
      change f.run = MainDispatch.project _ (if _ then (candidate.bind _) else _)
      rw [ite_eq_left header, input, Option.bind_some]
      by_cases ok : good
      · rw [Frame.run, (accepted.mpr ok), ite_eq_right (by decide : ¬false = true), ite_eq_left ok]
        change f.install = _
        simp only [f, Frame.install, Frame.following, parsed, Operand.fromSource]
        rfl
      · rw [Frame.run, ite_eq_left (Bool.eq_true_of_ne_false (fun valid => ok (accepted.mp valid))), ite_eq_right ok]
        rfl
  · have failed : guards.any (Guard.reject f) = true := Bool.eq_true_of_ne_false fun valid => by
      have ok := (passes f).mp valid
      apply header
      refine ⟨ok.1, ?_⟩
      intro absent
      have missing : raw = none := by unfold raw checkedOperand; exact ite_eq_left absent
      have progress := ok.2.1
      change state.position < fixedAfter file.prefixBytes (Operand.fromSource caller raw).after ";" false at progress
      simp [missing, Operand.fromSource, fixedAfter] at progress
    rw [Frame.run, ite_eq_left failed]
    change invalidState = MainDispatch.project _ (if _ then _ else _)
    rw [ite_eq_right header]; rfl

end Silver.ScalarFunctions.Initializers.NativeInteger
