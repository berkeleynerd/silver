module

public import Silver.ProtectedWhyLayout

@[expose] public section
namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why

/-- Failure to open a present file, including a dangling link, differs
from a private directory with a confirmed absent zero-VC work order. -/
inductive File
  | absent
  | inaccessible
  | contents (bytes : List Nat) (eof closed : Bool)

def read (owner : Owner) : File → Option Bool
  | .absent => some false
  | .inaccessible => none
  | .contents bytes eof closed =>
    let state := bytes.foldl (consume (event (count owner))) (.between, {}, {})
    let result := state.2.2.result
    if eof && closed && !result.failed && !(state.1 matches .quoted ..) && imageCheck bytes
    then some result.found else none

/-- Producer spelling and field positions, including unselected theories.
The count refers to actual annotated Main sites. Evidence about the
separate ALI graph and native success flags is deliberately absent. -/
inductive Emitted (owner : Owner) : File → Bool → Prop
  | absent : Emitted owner .absent false
  | contents {bytes tokens} {theories : List Theory} (document : Document bytes)
      (spelling : Spelling bytes tokens)
      (layout : Layout {} tokens (theories.flatMap Theory.events))
      (genuine : ∀ t ∈ theories, t.Genuine owner)
      (unique : (theories.map Theory.issued).sum ≤ 1) :
      Emitted owner (.contents bytes true true) (decide (0 < (theories.map Theory.issued).sum))

/-- The native loop tests Failed before processing the next byte. A
successful final scan implies that no shorter prefix could have stopped it. -/
private theorem propagate {α β} (bad : α → Bool) (step : α → β → α)
    (sticky : ∀ s x, bad s = true → bad (step s x) = true)
    (s : α) (xs : List β) (failed : bad s = true) : bad (xs.foldl step s) = true := by
  induction xs generalizing s with
  | nil => exact failed
  | cons x xs ih => exact ih _ (sticky s x failed)

private theorem failed_notice (owner : Owner) (s : Count) (n : Notice) (bad : s.result.failed = true) :
    (count owner s n).result.failed = true := by
  cases n <;> simp only [count, Result.commit] <;> (repeat' split) <;> simp [bad]

private theorem failed_token (owner : Owner) (s : Cursor × Count) (t : Token) (bad : s.2.result.failed = true) :
    (event (count owner) s t).2.result.failed = true :=
  propagate (fun x => x.result.failed) (count owner) (failed_notice owner) s.2 (s.1.visit t).2 bad

theorem no_early_exit (owner : Owner) (bytes : List Nat)
    (success : read owner (.contents bytes true true) ≠ none)
    (initial tail : List Nat) (partition : bytes = initial ++ tail) :
    (initial.foldl (consume (event (count owner))) (.between, {}, {})).2.2.result.failed = false := by
  let bad := fun x : Lexer × Cursor × Count => x.2.2.result.failed
  have sticky : ∀ s b, bad s = true → bad (consume (event (count owner)) s b) = true :=
    fun s b prior => propagate (fun x => x.2.result.failed) (event (count owner)) (failed_token owner)
      s.2 (lexByte s.1 b).2 prior
  subst bytes
  cases h : (initial.foldl (consume (event (count owner))) (.between, {}, {})).2.2.result.failed with
  | false => rfl
  | true =>
    have final := propagate bad _ sticky _ tail h
    unfold bad at final
    simp [read, List.foldl_append, final] at success

theorem read_exact {owner file ceiling} (genuine : Emitted owner file ceiling) :
    read owner file = some ceiling := by
  cases genuine with
  | absent => rfl
  | @contents bytes tokens theories document spelling layout located unique =>
    have tally := theories_fold owner theories located {} 0 rfl (by simpa using unique)
    simp only [Nat.zero_add] at tally
    have scan := split_stream (event (count owner)) bytes .between (({} : Cursor), ({} : Count))
    simp only [spelling.lexed] at scan
    have result := split_events (count owner) tokens {} {}
    rw [layout.exact] at result
    simp [read, scan, result, tally, document.valid_image]

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Why
