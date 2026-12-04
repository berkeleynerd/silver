module

public import Silver.ScalarLiteral
public import Silver.IntegerExpressions
public import Silver.ArrayBindings
public import Silver.NamedIdentifier
public import Silver.QualifiedNames

@[expose] public section

/-! The scalar environment, checked syntax summary, and leaf readers shared by
the precedence grammar and the array readers. -/
namespace Silver.ScalarExpression

structure Binding where
  first : Nat
  after : Nat
  bounds : Integer.Interval
  isStatic : Bool
  declaredBounds : Integer.Interval := .full
  mutable : Bool := false
  qualifierFirst : Nat := 0
  qualifierAfter : Nat := 0
  deriving DecidableEq, Repr

abbrev Environment := List Binding

def emptyBinding : Binding := ⟨0, 0, Integer.Interval.empty, false, Integer.Interval.empty, false, 0, 0⟩
def binding (names : Environment) (index : Nat) : Binding := names.getD (index - 1) emptyBinding

def ranges (names : Environment) : Integer.Ranges := fun index =>
  if 0 < index ∧ index ≤ names.length then some (binding names index).bounds else none

def constants (names : Environment) : List Int :=
  names.map fun item => item.bounds.lower

/-- Declaration environments carry exact initial values, independently of Ada
staticness. Body environments expose every mutable object's declared range. -/
def bodyBinding (item : Binding) : Binding :=
  {item with bounds := if item.mutable then item.declaredBounds else item.bounds}

def bodyEnvironment (names : Environment) : Environment := names.map bodyBinding

def mutability (names : Environment) : Nat → Bool := fun index =>
  decide (0 < index ∧ index ≤ names.length) && (binding names index).mutable

def lookupFrom (text : Source) (names : Environment) (first after index : Nat)
    (qualifierFirst qualifierAfter : Nat := 0) : Nat :=
  match index with
  | 0 => 0
  | index + 1 =>
      if first = 0 ∨ after ≤ first then 0
      else if Named.equalName text (binding names (index + 1)).first
          (binding names (index + 1)).after first after &&
          QualifiedNames.qualifierMatches text (binding names (index + 1)).qualifierFirst
            (binding names (index + 1)).qualifierAfter qualifierFirst qualifierAfter
      then index + 1
      else lookupFrom text names first after index qualifierFirst qualifierAfter

def lookup (text : Source) (names : Environment) (first after : Nat)
    (qualifierFirst qualifierAfter : Nat := 0) : Nat :=
  lookupFrom text names first after names.length qualifierFirst qualifierAfter

theorem lookupFrom_bound (text : Source) (names : Environment) (first after index : Nat)
    (qualifierFirst qualifierAfter : Nat := 0) :
    lookupFrom text names first after index qualifierFirst qualifierAfter ≤ index := by
  induction index with
  | zero => simp [lookupFrom]
  | succ index ih =>
      simp only [lookupFrom]
      split <;> (try omega)
      split <;> omega

theorem lookup_bound (text : Source) (names : Environment) (first after : Nat)
    (qualifierFirst qualifierAfter : Nat := 0) :
    lookup text names first after qualifierFirst qualifierAfter ≤ names.length :=
  lookupFrom_bound text names first after names.length qualifierFirst qualifierAfter

theorem lookup_invalid (text : Source) (names : Environment) (first after : Nat)
    (qualifierFirst qualifierAfter : Nat) (invalid : first = 0 ∨ after ≤ first) :
    lookup text names first after qualifierFirst qualifierAfter = 0 := by
  unfold lookup
  cases names.length <;> simp [lookupFrom, invalid]

def leaves : Integer.Expr → Nat
  | .literal _ | .snapshot _ | .name _ => 1
  | .indexed _ index => 1 + leaves index
  | .positive value | .negative value | .absolute value | .parenthesized value => leaves value
  | .add left right | .subtract left right | .multiply left right
  | .divide left right | .modulo left right | .remainder left right => leaves left + leaves right

def isStatic (names : Environment) : Integer.Expr → Bool
  | .literal _ => true
  | .snapshot _ => false
  | .name index => (binding names index).isStatic
  | .indexed _ _ => false
  | .positive value | .negative value | .absolute value | .parenthesized value => isStatic names value
  | .add left right | .subtract left right | .multiply left right
  | .divide left right | .modulo left right | .remainder left right =>
      isStatic names left && isStatic names right

theorem leaves_positive (expression : Integer.Expr) : 0 < leaves expression := by
  induction expression <;> simp_all [leaves] <;> omega

structure Result where
  after : Nat
  bounds : Integer.Interval
  operands : Nat
  isStatic : Bool
  deriving DecidableEq, Repr

def invalid : Result := ⟨0, Integer.Interval.empty, 0, false⟩
def maxOperands : Nat := 64

structure Parsed where
  after : Nat
  expression : Integer.Expr
  deriving DecidableEq, Repr

def summarize (names : Environment) (parsed : Option Parsed) : Result :=
  match parsed with
  | none => invalid
  | some value =>
      if value.after = 0 ∨ maxOperands < leaves value.expression then invalid
      else match value.expression.infer (ranges names) with
      | none => invalid
      | some bounds => ⟨value.after, bounds, leaves value.expression, isStatic names value.expression⟩

def skip (text : Source) (position : Nat) : Nat :=
  if position = 0 then 0 else Cursor.triviaPosition text position

def symbol (text : Source) (position byte : Nat) : Nat :=
  let first := skip text position
  if first = 0 ∨ first > text.length ∨ Cursor.byteAt text first ≠ byte then 0 else first + 1

def nameAfter (text : Source) (position : Nat) : Nat :=
  if position = 0 then 0 else Named.identifierEnd text position

abbrev NameReference := QualifiedNames.Reference
def readReference := QualifiedNames.read

/-- End of one complete scalar operator token; `/=` remains a comparison. -/
def binaryAfter (text : Source) (position : Nat) : Nat :=
  let after := nameAfter text position
  if position = 0 ∨ position > text.length then 0
  else if Cursor.byteAt text position = 43 ∨ Cursor.byteAt text position = 45 ∨
      Cursor.byteAt text position = 42 then position + 1
  else if Cursor.byteAt text position = 47 then
    if position < text.length ∧ Cursor.byteAt text (position + 1) = 61 then 0 else position + 1
  else if after ≠ 0 ∧ (Named.nameIs text position after ("mod".toList.map Char.toNat) = true ∨
      Named.nameIs text position after ("rem".toList.map Char.toNat) = true) then after else 0

def signedValue (value : Nat) (negative : Bool) : Int :=
  if negative then -(Int.ofNat value) else Int.ofNat value

def literal (number : ScalarLiteral.Result) (negative : Bool) : Option Parsed :=
  if number.after = 0 then none else some ⟨number.after, .literal (signedValue number.value negative)⟩

def unary (value : Parsed) (negative : Bool) : Parsed :=
  ⟨value.after, if negative then .negative value.expression else .positive value.expression⟩

def binary (left right : Parsed) (operator : Nat) : Option Parsed :=
  if operator = 43 then some ⟨right.after, .add left.expression right.expression⟩
  else if operator = 45 then some ⟨right.after, .subtract left.expression right.expression⟩
  else if operator = 42 then some ⟨right.after, .multiply left.expression right.expression⟩
  else if operator = 47 then some ⟨right.after, .divide left.expression right.expression⟩
  else if operator = 109 then some ⟨right.after, .modulo left.expression right.expression⟩
  else if operator = 114 then some ⟨right.after, .remainder left.expression right.expression⟩
  else none

def close (text : Source) (parsed : Option Parsed) : Option Parsed := do
  let value ← parsed
  let finish := symbol text value.after 41
  if finish = 0 then none else some {value with after := finish}

def atom (text : Source) (position : Nat) (names : Environment)
    (maskFirst maskAfter : Nat) (allowSign : Bool) : Option Parsed :=
  let first := skip text position
  let reference := readReference text first
  let index := lookup text names reference.first reference.after reference.qualifierFirst reference.qualifierAfter
  if first = 0 ∨ first > text.length then none
  else if Cursor.byteAt text first = 43 ∨ Cursor.byteAt text first = 45 then
    if !allowSign then none else
      literal (ScalarLiteral.read text (skip text (first + 1))) (Cursor.byteAt text first == 45)
  else
    let number := ScalarLiteral.read text first
    if number.after ≠ 0 then literal number false
    else if index = 0 ∨ QualifiedNames.masked text reference maskFirst maskAfter = true
    then none
    else some ⟨reference.after, .name index⟩

end Silver.ScalarExpression
