module

public import Silver.ScalarExpressionAtoms

@[expose] public section

/-! The common expression reader above the choice of scalar or array primary.
Each operator uses the previous accumulator as its left operand. The cursor
variant starts anew at each precedence level and admits the full source. -/
namespace Silver.ScalarExpression.Precedence

inductive Level | adding | multiplying
  deriving DecidableEq, Repr

def AtLevel (text : Source) (position : Nat) : Level → Prop
  | .adding => Cursor.byteAt text position = 43 ∨ Cursor.byteAt text position = 45
  | .multiplying =>
      ¬ (Cursor.byteAt text position = 43 ∨ Cursor.byteAt text position = 45) ∧
      ¬ (Cursor.byteAt text position = 42 ∧ position < text.length ∧ Cursor.byteAt text (position + 1) = 42)

instance (text : Source) (position : Nat) (level : Level) : Decidable (AtLevel text position level) := by
  cases level <;> unfold AtLevel <;> infer_instance

def operatorAfter (text : Source) (position : Nat) (level : Level) : Nat :=
  if AtLevel text position level then binaryAfter text position else 0

def wordAfter (text : Source) (position : Nat) (word : Source) : Nat :=
  let after := nameAfter text position
  if position ≠ 0 ∧ after > position ∧ Named.nameIs text position after word then after else 0

def readTail (text : Source) (level : Level) (readOperand : Nat → Option Parsed)
    (left : Parsed) : Option Parsed :=
  let operator := skip text left.after
  let after := operatorAfter text operator level
  if after = 0 then some left else
    match readOperand after with
    | none => none
    | some right =>
      match binary left right (lowercase (Cursor.byteAt text operator)) with
      | none => none
      | some combined =>
        if _progress : text.length + 1 - combined.after < text.length + 1 - left.after then
          readTail text level readOperand combined
        else none
termination_by text.length + 1 - left.after

def readPrimary (text : Source) (readAtom readGroup : Nat → Option Parsed) (position : Nat) : Option Parsed :=
  let opened := symbol text position 40
  if opened = 0 then readAtom position else do
    let value ← readGroup opened
    let closed := symbol text value.after 41
    if closed = 0 then none else some ⟨closed, .parenthesized value.expression⟩

def readFactor (text : Source) (readPrimary : Nat → Option Parsed) (position : Nat) : Option Parsed :=
  let after := wordAfter text (skip text position) ("abs".toList.map Char.toNat)
  if after = 0 then readPrimary position else
    (readPrimary after).map fun value => {value with expression := .absolute value.expression}

def readTerm (text : Source) (readPrimary : Nat → Option Parsed) (position : Nat) : Option Parsed :=
  (readFactor text readPrimary position).bind (readTail text .multiplying (readFactor text readPrimary))

def readSignedTerm (text : Source) (readPrimary : Nat → Option Parsed) (position : Nat)
    (allowSign : Bool) : Option Parsed :=
  let first := skip text position
  if first = 0 ∨ first > text.length then none
  else if ¬ AtLevel text first .adding then readTerm text readPrimary first
  else if !allowSign then none
  else
    let start := skip text (first + 1)
    let number := ScalarLiteral.read text start
    if Cursor.byteAt text first = 45 ∧ number.after ≠ 0 ∧ number.value = ScalarLiteral.maxMagnitude ∧
        operatorAfter text (skip text number.after) .multiplying = 0 then
      literal number true
    else (readTerm text readPrimary start).map fun value => unary value (Cursor.byteAt text first == 45)

def readExpression (text : Source) (readPrimary : Nat → Option Parsed) (position : Nat)
    (allowSign : Bool) : Option Parsed :=
  (readSignedTerm text readPrimary position allowSign).bind (readTail text .adding (readTerm text readPrimary))

/-- A primary determines the mode for a nested subscript. Grouping retains
the current mode; both recursively read a complete signed expression. -/
abbrev AtomReader (Mode : Type) := Nat → (Mode → Nat → Option Parsed) → Mode → Nat → Option Parsed

def readNested {Mode : Type} (text : Source) (readAtom : AtomReader Mode) : Nat → Mode → Bool → Nat → Option Parsed
  | 0, _, _, _ => none
  | fuel + 1, mode, allowSign, position =>
    let child m p := readNested text readAtom fuel m true p
    readExpression text (readPrimary text (readAtom fuel child mode) (child mode)) position allowSign

@[simp] theorem readNested_zero {Mode : Type} (text : Source) (readAtom : AtomReader Mode)
    (fuel : Nat) (mode : Mode) (allowSign : Bool) : readNested text readAtom fuel mode allowSign 0 = none := by
  cases fuel <;> simp [readNested, readExpression, readSignedTerm, skip]

end Silver.ScalarExpression.Precedence
