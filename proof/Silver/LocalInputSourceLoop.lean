module

public import Silver.LocalInputSourceMachine
public import Silver.LocalInputSourceTree

@[expose] public section

namespace Silver.LocalInput.Scanner.Native

set_option maxHeartbeats 500000

/-- A parameter of type String may have any first index. The rebasing
assignment changes only that index, preserving every byte in order. -/
structure Text where
  first : Nat
  bytes : Source

def normalize (t : Text) : Text := ⟨1, t.bytes⟩

def bytesAllowed (c : Library) (t : Text) : Bool :=
  decide (1 ≤ t.bytes.length ∧ t.bytes.length ≤ maxSourceLength) &&
    c.helpers.base.primitive.allowed t.bytes

theorem bytesAllowed_eq (c : Library) (t : Text) : bytesAllowed c t = admissible t.bytes := by
  have allowed : c.helpers.base.primitive.allowed t.bytes = t.bytes.all allowedCharacter :=
    c.meaning.allowed t.bytes
  rw [bytesAllowed, allowed]
  rfl

inductive Test | position | finished

def Test.eval (s : State) : Test → Bool
  | .position => s.position != 0
  | .finished => !s.finished

def tests : List Test := [.position, .finished]

def result (s : State) : Bool × Bool :=
  if s.position = 0 then (false, false) else (true, s.outputs)

/-- The production while condition and assignment. The decreasing fuel
in Lean is sufficient by the strictly increasing source cursor, even
when the last attempted step returns a zero position. -/
def iterate (loop : List Test) (advance : State → State) : Nat → State → Bool × Bool
  | 0, _ => (false, false)
  | fuel + 1, s =>
    if loop.all (Test.eval s) then iterate loop advance fuel (advance s)
    else result s

theorem iterate_eq (t : Source) (fuel : Nat) (s : State)
    (enough : s.position = 0 ∨ t.length + 1 < fuel + s.position)
    (bound : s.position ≤ t.length + 1) :
    iterate tests (step t) fuel s = suffix t s := by
  induction fuel generalizing s with
  | zero =>
    have dead : s.position = 0 := by omega
    rw [iterate, suffix, ite_eq_left dead]
  | succ fuel ih =>
    rw [iterate, loop_equation]
    have check : tests.all (Test.eval s) = true ↔ s.position ≠ 0 ∧ !s.finished := by
      simp [tests, Test.eval]
    by_cases continueLoop : s.position ≠ 0 ∧ !s.finished
    · rw [ite_eq_left (check.mpr continueLoop), ite_eq_left continueLoop]
      by_cases dead : (step t s).position = 0
      · exact ih _ (.inl dead) (by omega)
      · have progress := step_progress dead
        exact ih _ (.inr (by omega)) progress.2
    · rw [ite_eq_right (fun h => continueLoop (check.mp h)), ite_eq_right continueLoop]
      rfl

theorem take_bound (t : Source) (pos : Nat) (tok : Token) :
    take t pos tok ≤ t.length + 1 := by
  simp only [take]
  split
  · exact Nat.zero_le _
  · split
    · split
      · rename_i hit
        simp only [isWord, Bool.and_eq_true, decide_eq_true_eq] at hit
        exact hit.1.2.2
      · exact Nat.zero_le _
    · split
      · rename_i hit
        simp only [sliceMatches, Bool.and_eq_true, decide_eq_true_eq] at hit
        exact hit.1
      · exact Nat.zero_le _

theorem header_bound (t : Source) : header t ≤ t.length + 1 := by
  have bound (p : Nat) : scan t p modeTail ≤ t.length + 1 := by
    simp only [scan, modeTail, List.foldl_cons, List.foldl_nil]
    exact take_bound _ _ _
  unfold header
  exact bound _

theorem header_eq (t : Source) : plan.header (standard t) = header t := by
  dsimp +instances only [Plan.header, plan, standard, header, scan]

def run (a : Plan) (table : List Case) (loop : List Test) (c : Library) (source : Text) :
    Bool × Bool :=
  if bytesAllowed c source then
    let t := (normalize source).bytes
    let l := native c t
    let s : State := {position := a.header l}
    iterate loop (a.step table l t) (t.length + 2) s
  else (false, false)

theorem model_eq (c : Library) (source : Text) :
    run plan casesTable tests c source = analyze source.bytes := by
  simp only [run, normalize, bytesAllowed_eq, analyze]
  split
  · rename_i ok
    have valid := ((admissible_iff _).mp ok).1
    rw [leaves_eq c valid, funext (step_eq source.bytes), header_eq]
    have bound : (initial source.bytes).position ≤ source.bytes.length + 1 := by
      rw [initial, startingAt_position]
      exact header_bound _
    have enough (p : Nat) : source.bytes.length + 1 < source.bytes.length + 2 + p := by omega
    exact iterate_eq source.bytes (source.bytes.length + 2) (initial source.bytes)
      (.inr (enough _)) bound
  · rfl

end Silver.LocalInput.Scanner.Native
