module

public import Silver.ProtectedWhyInput
public import Silver.ApplicationUnits

@[expose] public section
namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why
open ImageModel.JSON

structure Point where
  row : Nat := 1
  col : Nat := 1
  afterCR : Bool := false
  deriving DecidableEq, Repr

def Point.advance (atPoint : Point) (c : Nat) : Point :=
  if c = 13 then ⟨atPoint.row + 1, 1, true⟩
  else if c = 10 then ⟨if atPoint.afterCR then atPoint.row else atPoint.row + 1, 1, false⟩
  else if c = 9 then ⟨atPoint.row, ((atPoint.col - 1) / 8 + 1) * 8 + 1, false⟩
  else ⟨atPoint.row, atPoint.col + 1, false⟩

def Point.names (p : Point) (line column c : Nat) : Bool :=
  p.row == line && p.col == column && !(c == 10 && p.afterCR)

/-- One-based source offset, reinitializing coordinates at Main's unit
boundary. The second byte of CR/LF never names a second source position. -/
def position (line column : Nat) (p : Point) (index : Nat) : List Nat → Nat
  | [] => 0
  | c :: rest => if p.names line column c then index else position line column (p.advance c) (index + 1) rest

/-- An original producer coordinate, specified by its preceding bytes
and the first byte at this point in the unit. -/
inductive AtPoint (line column : Nat) : List Nat → Point → Nat → Nat → Prop
  | here {c rest p index} (matchPoint : Point.names p line column c = true) :
    AtPoint line column (c :: rest) p index index
  | later {c rest p index found} (before : Point.names p line column c = false)
      (atByte : AtPoint line column rest (p.advance c) (index + 1) found) :
    AtPoint line column (c :: rest) p index found

theorem AtPoint.found {line column bytes p index result} (present : AtPoint line column bytes p index result) :
    position line column p index bytes = result := by
  induction present with
  | here eq => simp only [position, eq, ↓reduceIte]
  | later eq _ ih => simp only [position, eq, Bool.false_eq_true, ↓reduceIte, ih]

/-- The original application unit and projected Main identifier offset.
The valid source and Main span bounds are established at admission. -/
structure Owner where
  sources : ApplicationUnits.Bundle
  first : Nat

def Owner.atLocation (owner : Owner) (line column : Nat) : Bool :=
  line != 0 && column != 0 && owner.first != 0 &&
  position line column {} (owner.sources.units .mainBody).first
    (owner.sources.unitSource .mainBody) == owner.first

def decimal (digits : List Nat) (limit : Nat) : Option Nat :=
  if digits.isEmpty || !(digits.all digit) then none else
  let n := digits.foldl (fun v c => v * 10 + (c - 48)) 0
  if n ≤ limit then some n else none

def lineNumber (word : Word) : Option Nat :=
  if word.long || (word.data.length > 1 && word.data.head? == some 48) then none
  else decimal word.data 4097

def afterKind (text : List Nat) : Option (List Nat) :=
  let start := ascii (Tag.text .check)
  let kind := ascii (Tag.text .kind)
  let number := text.drop start.length
  let rest := number.dropWhile digit
  if start.isPrefixOf text && number.head?.any digit && kind.isPrefixOf rest then
    some (rest.drop kind.length)
  else none

def parsePosition (suffix : List Nat) : Option (Nat × Nat) := do
  let file := ascii (Tag.text .file)
  guard (file.isPrefixOf suffix)
  let tail := suffix.drop file.length
  let row ← decimal (tail.takeWhile digit) 2147483647
  let 58 :: col := tail.dropWhile digit | none
  let column ← decimal col 2147483647
  return (row, column)

structure Location where
  file : Word
  line : Word
  deriving Inhabited

/-- Registration precedes all validation of the suffix, as in Ceiling_Goal.
A malformed registered label therefore cannot silently disappear. -/
def classify (owner : Owner) (loc : Location) (word : Word) : Option Bool := do
  let suffix ← afterKind word.data
  return match parsePosition suffix with
    | none => false
    | some (line, column) => !word.long && loc.file.matchesText (Tag.text .main) &&
        lineNumber loc.line == some line && owner.atLocation line column

/-- Coordinates and spelling supplied by the typed work order. No result of
the label recognizer or the location search occurs in these facts. -/
structure Located (owner : Owner) (loc : Location) (word : Word) (suffix : List Nat) : Prop where
  short : word.long = false
  main : loc.file = ⟨ascii (Tag.text .main), false⟩
  point : ∃ row column, parsePosition suffix = some (row, column) ∧
    lineNumber loc.line = some row ∧ row ≠ 0 ∧ column ≠ 0 ∧ owner.first ≠ 0 ∧
    AtPoint row column (owner.sources.unitSource .mainBody) {} (owner.sources.units .mainBody).first owner.first

theorem located {owner loc word suffix} (registered : afterKind word.data = some suffix)
    (genuine : Located owner loc word suffix) : classify owner loc word = some true := by
  obtain ⟨row, col, parsed, line, positive, nonzero, present, original⟩ := genuine.point
  simp [classify, registered, parsed, genuine.short, genuine.main, Word.matchesText, line,
    Owner.atLocation, positive, nonzero, present, original.found]

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why
