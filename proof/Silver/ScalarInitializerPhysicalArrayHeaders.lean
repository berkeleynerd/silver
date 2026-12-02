module

public import Silver.ScalarInitializerStaticBoundCells
public import Silver.ScalarInitializerSourceArrays

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PhysicalArrayHeaders
open Compose ScalarExpression ArrayBindings.InitializerCells

abbrev Reader := Nat → ScalarExpression.Result

def legacy (text : Source) (s : ParserState) : Reader := fun p =>
  ArrayGrammar.read text p s.scalarNames s.arrayNames.table (initials := s.arrayNames.values) (elaborating := true)

def physical (text : Source) (s : ParserState) (cells : Storage) : Reader := fun p =>
  StaticBounds.summarize s.scalarNames (projectRanges s.arrayNames.names cells true (ranges s.scalarNames))
    (ArrayGrammar.parseFuel (text.length + 1) text p s.scalarNames s.arrayNames.table 0 0 true .allElements)

theorem readStatic {text : Source} {s : ParserState} {cells p} (bound : p ≤ text.length + 1)
    (count : s.scalarNames.length ≤ ArrayBindings.scalarLimit) :
    StaticBounds.observed (physical text s cells p) = StaticBounds.observed (legacy text s p) :=
  StaticBounds.same s.scalarNames s.arrayNames.table cells s.arrayNames.values true bound count

def start (t : Source) (s : ParserState) :=
  if declarationConstantAfter t s ≠ 0 then declarationConstantAfter t s else declarationColonAfter t s

def named (t : Source) (s : ParserState) := arrayTypeAt t s (skipAt t (start t s))

def lower (t : Source) (s : ParserState) (reader : Reader) : Result :=
  if named t s ≠ 0 then ⟨Compose.nameAfter t (skipAt t (start t s)),
    .singleton (ArrayBindings.arrayType s.arrayNames.types (named t s)).bounds.lower, 1, true⟩
  else reader (fixedAfter t (fixedAfter t (start t s) "array" true) "(" false)

def upper (t : Source) (s : ParserState) (reader : Reader) (low : Result) : Result :=
  if named t s ≠ 0 then ⟨Compose.nameAfter t (skipAt t (start t s)),
    .singleton (ArrayBindings.arrayType s.arrayNames.types (named t s)).bounds.upper, 1, true⟩
  else reader (fixedAfter t low.after ".." false)

/-- Complete the named or anonymous header using the two bound results at
their actual native cursors. Both object kinds share all preceding fields. -/
def finish (t : Source) (s : ParserState) (lo hi : Result) : ArrayDeclarationParts :=
  let first := skipAt t (start t s)
  let typeFirst := if named t s ≠ 0 then first else skipAt t (fixedAfter t (fixedAfter t hi.after ")" false) "of" true)
  let intType : ScalarConstraintResult := if named t s ≠ 0 then
    ⟨Compose.nameAfter t first, (ArrayBindings.arrayType s.arrayNames.types (named t s)).componentBounds⟩ else scalarTypeAt t s typeFirst
  let boolean := decide (intType.after = 0) && decide (fixedAfter t typeFirst "boolean" true ≠ 0)
  let mark := if boolean then ScalarConstraintResult.mk (fixedAfter t typeFirst "boolean" true) .full else intType
  ⟨declarationFirst t s, declarationAfter t s, declarationConstantAfter t s, fixedAfter t (start t s) "array" true,
    lo, hi, typeFirst, mark.after, mark.bounds, fixedAfter t (fixedAfter t mark.after ":=" false) "(" false, boolean, named t s⟩

def parts (t : Source) (s : ParserState) (reader : Reader) :=
  let lo := lower t s reader
  finish t s lo (upper t s reader lo)

theorem original (t : Source) (s : ParserState) : parts t s (legacy t s) = arrayDeclarationParts t s := rfl

/-- A dynamic bound makes the whole declaration fail, including when the
next delimiter or type would have been read at a different cursor. -/
def staticParts (p : ArrayDeclarationParts) : Option ArrayDeclarationParts :=
  if p.lower.isStatic && p.upper.isStatic then some p else none

private theorem pair (t : Source) (s : ParserState) (reader : Reader) :
    staticParts (parts t s reader) = do
      let lo ← StaticBounds.observed (lower t s reader)
      let hi ← StaticBounds.observed (upper t s reader lo)
      return finish t s lo hi := by
  let lo := lower t s reader
  let hi := upper t s reader lo
  change (if lo.isStatic && hi.isStatic then some (finish t s lo hi) else none) =
    (StaticBounds.observed lo).bind (fun l => (StaticBounds.observed (upper t s reader l)).bind fun h => some (finish t s l h))
  cases first : lo.isStatic <;> cases last : hi.isStatic <;>
    simp only [StaticBounds.observed, first, last, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      Option.bind_some, Option.bind_none, show (upper t s reader lo) = hi from rfl]

def ReadsStatic (text : Source) (s : ParserState) (reader : Reader) : Prop :=
  ∀ p, p ≤ text.length + 1 → StaticBounds.observed (reader p) = StaticBounds.observed (legacy text s p)

theorem headers_of_read {text : Source} {s : ParserState} {reader : Reader} (read : ReadsStatic text s reader) :
    staticParts (parts text s reader) = staticParts (arrayDeclarationParts text s) := by
  rw [← original, pair, pair]
  have low : StaticBounds.observed (lower text s reader) = StaticBounds.observed (lower text s (legacy text s)) := by
    unfold lower
    split
    · rfl
    · exact read _ (fixedAfter_result_bound _ _ "(" false (by decide))
  rw [low]
  apply congrArg (Option.bind (StaticBounds.observed (lower text s (legacy text s))))
  funext lo
  have high : StaticBounds.observed (upper text s reader lo) = StaticBounds.observed (upper text s (legacy text s) lo) := by
    unfold upper
    split
    · rfl
    · exact read _ (fixedAfter_result_bound _ _ ".." false (by decide))
  rw [high]

theorem headers {text : Source} {s : ParserState} (cells : Storage) (count : s.scalarNames.length ≤ ArrayBindings.scalarLimit) :
    staticParts (parts text s (physical text s cells)) = staticParts (arrayDeclarationParts text s) :=
  headers_of_read fun _ within => readStatic within count

def choice (t : Source) (p : ArrayDeclarationParts) (reader : Reader) : Nat :=
  if p.length = 1 then
    match StaticBounds.observed (reader p.position) with
    | none => 0
    | some index =>
      let arrow := fixedAfter t index.after "=>" false
      if arrow = 0 ∨ index.bounds.isEmpty = true ∨ index.bounds.lower ≠ p.lower.bounds.lower ∨
          index.bounds.upper ≠ p.lower.bounds.lower then 0 else arrow
  else p.position

theorem choice_original (t : Source) (s : ParserState) (p : ArrayDeclarationParts) :
    choice t p (legacy t s) = arrayComponentsFirst t s p := by
  unfold choice arrayComponentsFirst arrayAggregatePosition
  split
  · let index := legacy t s p.position
    change (match StaticBounds.observed index with | none => 0 | some i => _) =
      (if fixedAfter t index.after "=>" false = 0 ∨ index.isStatic = false ∨ index.bounds.isEmpty = true ∨
        index.bounds.lower ≠ p.lower.bounds.lower ∨ index.bounds.upper ≠ p.lower.bounds.lower then 0 else fixedAfter t index.after "=>" false)
    cases fixed : index.isStatic <;> simp [StaticBounds.observed, fixed]
  · rfl

theorem choices_of_read {t : Source} {s : ParserState} {reader : Reader} (read : ReadsStatic t s reader)
    (p : ArrayDeclarationParts) (bound : p.position ≤ t.length + 1) :
    choice t p reader = arrayComponentsFirst t s p := by
  rw [← choice_original]
  unfold choice
  rw [read _ bound]

theorem choices {t : Source} (s : ParserState) (cells : Storage) (p : ArrayDeclarationParts)
    (bound : p.position ≤ t.length + 1) (count : s.scalarNames.length ≤ ArrayBindings.scalarLimit) :
    choice t p (physical t s cells) = arrayComponentsFirst t s p :=
  choices_of_read (fun _ within => readStatic within count) p bound

end Silver.ScalarFunctions.Initializers.PhysicalArrayHeaders
