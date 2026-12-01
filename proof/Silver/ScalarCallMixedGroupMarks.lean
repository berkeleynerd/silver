module

public import Silver.ComposeBounds
public import Silver.ScalarExpressionTerminals

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.GroupScan

inductive Mark | booleanOperator | indexRange | matchingClose
  deriving DecidableEq

inductive Token | opening | closing | booleanOperator | rangeStart | ordinary
  deriving DecidableEq

def logicalWord (text : Source) (first after : Nat) : Bool :=
  ["and", "or", "xor", "not"].any fun word : String => Named.nameIs text first after (word.toList.map Char.toNat)

/-- Scan one original token after trivia. An association arrow is consumed
before looking for equality. A character or String literal owns all its bytes. -/
def nextToken (text : Source) (p : Nat) : Option (Nat × Token) :=
  let first := Compose.skipAt text p
  let c := Cursor.byteAt text first
  if first = 0 ∨ first > text.length then none
  else if c = 34 then
    let after := (Compose.literalAt text first).after
    if after = 0 then none else some (after, .ordinary)
  else if c = 39 then
    let after := Compose.characterLiteralAfter text first
    some (if after = 0 then first + 1 else after, .ordinary)
  else if c = 40 then some (first + 1, .opening)
  else if c = 41 then some (first + 1, .closing)
  else if c = 61 ∧ first < text.length ∧ Cursor.byteAt text (first + 1) = 62 then some (first + 2, .ordinary)
  else if c = 61 ∨ c = 60 ∨ c = 62 then some (first + 1, .booleanOperator)
  else if c = 46 ∧ first < text.length ∧ Cursor.byteAt text (first + 1) = 46 then some (first + 1, .rangeStart)
  else if Named.letter c then
    let after := Compose.nameAfter text first
    if after = 0 then some (first + 1, .ordinary)
    else some (after, if logicalWord text first after then .booleanOperator else .ordinary)
  else some (first + 1, .ordinary)

private theorem literal_extent {text : Source} {p} (found : (Compose.literalAt text p).after ≠ 0) :
    p < (Compose.literalAt text p).after ∧ (Compose.literalAt text p).after ≤ text.length + 1 := by
  unfold Compose.literalAt at found ⊢
  split
  · rename_i good
    have extent := Output.literalEnd_bounds text (p + 1) good.2.2.2
    exact ⟨Nat.lt_trans (Nat.lt_succ_self _) extent.1, extent.2⟩
  · rename_i bad
    simp [bad, Compose.invalidValue] at found

theorem nextToken_extent {text : Source} {p after token} (bounded : p ≤ text.length + 1)
    (found : nextToken text p = some (after, token)) : p < after ∧ after ≤ text.length + 1 := by
  have trivia : p ≤ Compose.skipAt text p ∧ Compose.skipAt text p ≤ text.length + 1 := ScalarExpression.skip_bounds text p bounded
  unfold nextToken at found
  dsimp only at found
  split at found
  · contradiction
  · rename_i valid
    split at found
    · split at found
      · contradiction
      · rename_i present
        cases found
        have extent := literal_extent present
        omega
    · split at found
      · split at found
        · cases found; omega
        · rename_i present
          cases found
          have extent := Compose.characterLiteralAfter_bounds present
          omega
      · split at found
        · cases found; omega
        · split at found
          · cases found; omega
          · split at found
            · cases found; omega
            · split at found
              · cases found; omega
              · split at found
                · cases found; omega
                · split at found
                  · split at found
                    · cases found; omega
                    · rename_i nz
                      cases found
                      have progress := Compose.Expressions.model_name_advances text _ nz
                      have limit : Compose.nameAfter text (Compose.skipAt text p) ≤ text.length + 1 := Compose.Expressions.model_name_valid text _
                      omega
                  · cases found; omega

structure CursorState where
  position : Nat
  leading : Nat
  nested : Nat
  atStart : Bool
  deriving DecidableEq

inductive Step | finished (found : Bool) | next (state : CursorState)
  deriving DecidableEq

def advance (state : CursorState) (mark : Mark) (after : Nat) (token : Token) : Step :=
  let next := {state with position := after, atStart := false}
  match token with
  | .opening =>
    if state.atStart then .next {next with leading := state.leading + 1, atStart := true}
    else .next {next with nested := state.nested + 1}
  | .closing =>
    if state.nested > 0 then .next {next with nested := state.nested - 1}
    else if state.leading > 0 then .next {next with leading := state.leading - 1}
    else .finished (decide (mark = .matchingClose))
  | .booleanOperator => if mark = .booleanOperator ∧ state.nested = 0 then .finished true else .next next
  | .rangeStart => if mark = .indexRange ∧ state.nested = 0 then .finished true else .next next
  | .ordinary => .next next

theorem advance_position {state mark after token next} (found : advance state mark after token = .next next) : next.position = after := by
  cases token <;> simp only [advance] at found <;> (repeat' split at found) <;> cases found <;> rfl

theorem postfix_hides_marks {state mark after token} (nested : 0 < state.nested) :
    advance state mark after token ≠ .finished true := by
  cases token <;> simp [advance, nested, Nat.ne_of_gt nested]
  split <;> simp

def run (text : Source) (mark : Mark) (state : CursorState) (bounded : state.position ≤ text.length + 1) : Bool :=
  match emitted : nextToken text state.position with
  | none => false
  | some (after, token) =>
    match moved : advance state mark after token with
    | .finished found => found
    | .next next => run text mark next (by rw [advance_position moved]; exact (nextToken_extent bounded emitted).2)
termination_by text.length + 1 - state.position
decreasing_by
  have extent := nextToken_extent bounded emitted
  rw [advance_position moved]
  omega

inductive Reading (text : Source) (mark : Mark) : CursorState → Bool → Prop
  | endOfSource {state} : nextToken text state.position = none → Reading text mark state false
  | matched {state after token result} : nextToken text state.position = some (after, token) →
      advance state mark after token = .finished result → Reading text mark state result
  | skipped {state after token next result} : nextToken text state.position = some (after, token) →
      advance state mark after token = .next next → Reading text mark next result → Reading text mark state result

theorem step_decreases {text state mark after token next} (bounded : state.position ≤ List.length text + 1)
    (emitted : nextToken text state.position = some (after, token)) (moved : advance state mark after token = .next next) :
    text.length + 1 - next.position < text.length + 1 - state.position := by
  have span := nextToken_extent bounded emitted
  rw [advance_position moved]
  omega

theorem run_reading {text mark state} (bounded : state.position ≤ List.length text + 1) (result : Bool)
    (found : run text mark state bounded = result) : Reading text mark state result := by
  rw [run] at found
  split at found
  · cases found; exact .endOfSource (by assumption)
  · rename_i after token emitted
    split at found
    · cases found; exact .matched emitted (by assumption)
    · rename_i next moved
      exact .skipped emitted moved (run_reading (by rw [advance_position moved]; exact (nextToken_extent bounded emitted).2) result found)
termination_by text.length + 1 - state.position
decreasing_by exact step_decreases bounded (by assumption) (by assumption)

theorem Reading.unique {text mark state a b} (one : Reading text mark state a) (other : Reading text mark state b) : a = b := by
  induction one generalizing b <;> cases other <;> grind

theorem run_iff {text mark state} (bounded : state.position ≤ List.length text + 1) (result : Bool) :
    run text mark state bounded = result ↔ Reading text mark state result :=
  ⟨run_reading bounded result, fun source => (run_reading bounded _ rfl).unique source⟩

def contains (text : Source) (p : Nat) (mark : Mark) : Bool :=
  if bounded : p ≤ text.length + 1 then run text mark ⟨p, 0, 0, decide (mark = .booleanOperator)⟩ bounded else false

end Silver.ScalarFunctions.Occurrence.Mixed.GroupScan
