module

public import Silver.ScalarExpressionNativeArrayAtomEquation
public import Silver.ScalarOutputReaderSource

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.ArrayAtom
open SourceBridge

set_option backward.dsimp.instances true

/-- The native subscript call forwards the parent tables and physical cells.
The other arguments have independent types so their identities survive both
successful reads and rejections. -/
structure Frame (Flow Context Catalog Watch : Type) where
  names : Environment
  maskFirst : Nat
  maskAfter : Nat
  arrays : ArrayBindings.Table
  initials : ArrayBindings.InitializerCells.Storage
  elaborating : Bool
  facts : Flow
  declarationCount : Nat
  execContext : Context
  catalog : Catalog
  watch : Watch

structure Calls (Flow Context Catalog Watch : Type) where
  token : Source → Nat → Nat → Nat
  read : Frame Flow Context Catalog Watch → Source → Nat → Bool → ArrayReadMode → FullResult
  contains : ArrayBindings.Binding → Integer.Interval → Bool
  bounds : ArrayBindings.Table → ArrayBindings.InitializerCells.Storage → Bool → Nat → Integer.Interval → Integer.Interval

structure State where
  position : Nat
  target : Nat
  opened : Nat
  closed : Nat
  subscript : FullResult

inductive Guard
  | noOpening | booleanArray | noProgress | limit | outside
  | either (left right : Guard)

def Guard.render : Guard → List String
  | .noOpening => ["open_after", "=", "0"]
  | .booleanArray => expectedTokens "Arrays.Items (Target).Boolean_Elements"
  | .noProgress => ["close_after", "<=", "position"]
  | .limit => expectedTokens "Subscript.Operands = Scalar_Expressions.Max_Operands"
  | .outside => expectedTokens "not Array_Bindings.Contains (Arrays.Items (Target), Subscript.Bounds)"
  | .either left right => left.render ++ ["or", "else"] ++ right.render

def Guard.eval (calls : Calls flow context catalog watch) (f : Frame flow context catalog watch)
    (s : State) : Guard → Bool
  | .noOpening => decide (s.opened = 0)
  | .booleanArray => (ArrayBindings.binding f.arrays.items s.target).isBoolean
  | .noProgress => decide (s.closed ≤ s.position)
  | .limit => decide (s.subscript.operands = maxOperands)
  | .outside => !calls.contains (ArrayBindings.binding f.arrays.items s.target) s.subscript.bounds
  | .either l r => l.eval calls f s || r.eval calls f s

inductive Body
  | invalid | element
  | select (guard : Guard) (yes no : Body)
  | opening (next : Body)
  | subscript (next : Body)
  | group (next : Body)

def forwardedIndex : List String :=
  expectedTokens "Read_Integer_Expression (Text, Open_After, Names, Mask_First, Mask_After, Arrays => Arrays, Initials => Initials, Elaborating => Elaborating, Array_Reads => Scalar_Expressions.No_Elements, Facts => Facts, Declaration_Count => Declaration_Count, Exec_Context => Exec_Context, Catalog => Catalog, Watch => Watch)"

def Body.render : Body → List String
  | .invalid => ["scalar_expressions", ".", "invalid"]
  | .element => expectedTokens "(Close_After, Array_Bindings.Read_Bounds (Arrays, Initials, Elaborating, Target, Subscript.Bounds), Subscript.Operands + 1, False, Subscript.Reads)"
  | .select g y n => ["if"] ++ g.render ++ ["then"] ++ y.render ++ ["else"] ++ n.render
  | .opening next => expectedTokens "declare Open_After : constant Literal_Position := Take_Token (Text, Position, Left_Parenthesis); begin (" ++ next.render ++ [")"]
  | .subscript next =>
      expectedTokens "declare Subscript : constant Scalar_Expressions.Expression_Result :=" ++ forwardedIndex ++
      expectedTokens "; Close_After : constant Literal_Position := Take_Token (Text, Subscript.After, Right_Parenthesis); begin (" ++ next.render ++ [")"]
  | .group next => ["("] ++ next.render ++ [")"]

def Body.eval (calls : Calls flow context catalog watch) (f : Frame flow context catalog watch)
    (text : Source) (s : State) : Body → FullResult
  | .invalid => fullInvalid
  | .element => ⟨⟨s.closed, calls.bounds f.arrays f.initials f.elaborating s.target s.subscript.bounds,
      s.subscript.operands + 1, false⟩, s.subscript.reads⟩
  | .select g y n => if g.eval calls f s then y.eval calls f text s else n.eval calls f text s
  | .opening next => next.eval calls f text {s with opened := calls.token text s.position 40}
  | .subscript next =>
      let value := calls.read f text s.opened true .noElements
      next.eval calls f text {s with subscript := value, closed := calls.token text value.after 41}
  | .group next => next.eval calls f text s

def implementation : Body :=
  .opening <| .select (.either .noOpening .booleanArray) .invalid <| .group <|
    .subscript <| .select (.either (.either .noProgress .limit) .outside) .invalid .element

def header := expectedTokens "(Text : String; Position : Literal_Position; Names : Scalar_Expressions.Environment; Mask_First, Mask_After : Literal_Position; Target : Array_Bindings.Binding_Index; Arrays : Array_Bindings.Metadata; Initials : Array_Bindings.Element_Array; Elaborating : Boolean; Facts : Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count;" ++ executionFormals true

structure Checked (tokens : List String) : Prop where
  signature : functionHeader "read_array_atom" "is" tokens = some header
  body : qualifiedExpressionBody "read_array_atom" tokens = some implementation.render

theorem denotation (calls : Calls flow context catalog watch) (f : Frame flow context catalog watch) (text : Source) (s : State) :
    implementation.eval calls f text s =
      let opened := calls.token text s.position 40
      let item := ArrayBindings.binding f.arrays.items s.target
      if opened = 0 ∨ item.isBoolean then fullInvalid else
        let subscript := calls.read f text opened true .noElements
        let closed := calls.token text subscript.after 41
        if closed ≤ s.position ∨ subscript.operands = maxOperands ∨ calls.contains item subscript.bounds = false then fullInvalid
        else ⟨⟨closed, calls.bounds f.arrays f.initials f.elaborating s.target subscript.bounds,
          subscript.operands + 1, false⟩, subscript.reads⟩ := by
  simp [implementation, Body.eval, Guard.eval, or_assoc]

def modelCalls (child : Frame flow context catalog watch → Source → Nat → Bool → ArrayReadMode → FullResult) :
    Calls flow context catalog watch where
  token := symbol
  read := child
  contains := ArrayBindings.contains
  bounds table := ArrayBindings.InitializerCells.readViewBounds table.items

/-- A successful index forwards its full effect and adds exactly the array
operand. Rejected indices and bounds checks return the primitive invalid value. -/
theorem successful (child : Frame flow context catalog watch → Source → Nat → Bool → ArrayReadMode → FullResult)
    (f : Frame flow context catalog watch) (text : Source) (s : State)
    (ok : (implementation.eval (modelCalls child) f text s).after ≠ 0) :
    let value := child f text (symbol text s.position 40) true .noElements
    let result := implementation.eval (modelCalls child) f text s
    result.after = symbol text value.after 41 ∧ result.operands = value.operands + 1 ∧
      result.bounds = ArrayBindings.InitializerCells.readViewBounds f.arrays.items f.initials f.elaborating s.target value.bounds ∧
      result.isStatic = false ∧ result.reads = value.reads := by
  by_cases opening : symbol text s.position 40 = 0 ∨ (ArrayBindings.binding f.arrays.items s.target).isBoolean = true
  · simp [denotation, modelCalls, opening, fullInvalid, invalid] at ok
  · let value := child f text (symbol text s.position 40) true .noElements
    by_cases rejected : symbol text value.after 41 ≤ s.position ∨ value.operands = maxOperands ∨
        ArrayBindings.contains (ArrayBindings.binding f.arrays.items s.target) value.bounds = false
    · dsimp only [value] at rejected
      simp [denotation, modelCalls, opening, rejected, fullInvalid, invalid] at ok
    · dsimp only [value] at rejected
      simp [denotation, modelCalls, opening, rejected]

/-- In the inherited call-free grammar an index in No_Elements mode can
read scalar data and array attributes. Its inferred result is independent
of the initializer vector and the elaboration flag. -/
theorem inherited_index {text : Source} {names : Environment} (valid : ValidEnvironment text names)
    (arrays : ArrayBindings.Table) (initials : ArrayBindings.Initials) (elaborating : Bool)
    (p first after : Nat) (bounded : p ≤ text.length + 1) :
    tableReader text p names first after true arrays initials elaborating .noElements =
      tableReader text p names first after true arrays [] false .noElements := by
  unfold tableReader ArrayGrammar.read
  cases parsed : ArrayGrammar.parseFuel (text.length + 1) text p names arrays first after true .noElements with
  | none => rfl
  | some v =>
      have reads := ArrayGrammar.parseFuel_noElements_readsOnly bounded parsed
      exact (summarizeTable_readsOnly arrays initials elaborating valid.1 reads).trans
        (summarizeTable_readsOnly arrays [] false valid.1 reads).symm

/-- Project an actual point-valued invocation to the inherited array reader.
The hypothesis on the nested read keeps the original initializer arguments. -/
theorem singleton_projection
    (child : Frame flow context catalog watch → Source → Nat → Bool → ArrayReadMode → FullResult)
    (f : Frame flow context catalog watch) (text : Source) (s : State) (values : ArrayBindings.Initials)
    (physical : f.initials = ArrayBindings.InitializerCells.ofList (values.map Integer.Interval.singleton))
    (valid : ValidEnvironment text f.names) (bounded : s.position ≤ text.length + 1)
    (index : ∀ q, s.position < q → q ≤ text.length + 1 →
      (child f text q true .noElements).toResult =
        tableReader text q f.names f.maskFirst f.maskAfter true f.arrays values f.elaborating .noElements) :
    (implementation.eval (modelCalls child) f text s).toResult =
      tableArrayAtomStep (@tableReader) text s.position f.names f.maskFirst f.maskAfter s.target f.arrays values f.elaborating := by
  rw [denotation]
  simp only [modelCalls, tableArrayAtomStep, physical, ArrayBindings.InitializerCells.readViewBounds_singletons]
  split
  · rfl
  · rename_i openOK
    have reach := symbol_bounds bounded (not_or.mp openOK).1
    have same := (index _ reach.1 reach.2).trans
      (inherited_index valid f.arrays values f.elaborating _ f.maskFirst f.maskAfter reach.2)
    rw [← same]
    split <;> rfl

end Silver.ScalarExpression.Native.OutputReader.ArrayAtom
