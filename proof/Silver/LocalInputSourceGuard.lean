module

public import Silver.LocalInputSourceValues
public import Silver.LocalInputSourceFrames

@[expose] public section

namespace Silver.LocalInput.Scanner

set_option maxHeartbeats 700000
set_option maxRecDepth 5000

/-- The first projection is the machine return. The second retains the
resolved operand and decoded value even though the scanner needs no AST. -/
structure Parsed (α : Type) where
  after : Nat
  item : α

def prefixTest (text : Source) (id pos : Nat) : Parsed Atom :=
  let low := number text (take text pos .left)
  let high := number text (take text low.after .range)
  let cmp := comparison text (take text high.after .right)
  let item := literal text cmp.1
  let ok := low.value = 1 ∧ 1 ≤ high.value ∧ high.value ≤ width ∧ item.value = high.value
  ⟨if ok then item.after else 0, .slice id high.value cmp.2 (contents text cmp.1)⟩

theorem prefix_valid {text : Source} {id pos : Nat} {s : Scope}
    (kind : s id = some .buffer) (ok : (prefixTest text id pos).after ≠ 0) :
    (prefixTest text id pos).item.Valid s := by
  simp only [prefixTest] at ok ⊢
  split at ok
  · rename_i good
    have data := literal_source ok
    exact ⟨kind, good.2.1, good.2.2.1, data.2.2.2.2.trans good.2.2.2,
      (Output.literalAt_bounds data.2.2.2.1).2.2⟩
  · contradiction

def failedAtom : Parsed Atom := ⟨0, .flag 0 false⟩

def operand (text : Source) (fs : Frames) (name : Span) (negation : Nat) : Parsed Atom :=
  let binding := lookup text name fs
  let id := binding.name.first
  if binding.kind = some .flag then ⟨name.after, .flag id (negation != 0)⟩
  else if negation ≠ 0 then failedAtom
  else if binding.kind = some .integer ∨ binding.kind = some .index then
    let cmp := comparison text name.after
    let n := number text cmp.1
    ⟨n.after, .number id cmp.2 n.value⟩
  else if binding.kind = some .buffer then prefixTest text id name.after
  else failedAtom

def atom (text : Source) (fs : Frames) (pos : Nat) : Parsed Atom :=
  let neg := take text pos .notK
  operand text fs (identifier text (if neg = 0 then pos else neg)) neg

theorem operand_valid {text : Source} {fs : Frames} {n : Span} {neg : Nat}
    (wf : Scoped text fs) (ok : (operand text fs n neg).after ≠ 0) :
    (operand text fs n neg).item.Valid (scope fs) := by
  simp only [operand] at ok ⊢
  split at ok
  · rename_i flag
    rw [ite_eq_left flag]
    exact wf.resolve n flag
  · rename_i other
    rw [ite_eq_right other]
    split at ok
    · exact (ok rfl).elim
    · rename_i pos
      rw [ite_eq_right pos]
      split at ok
      · rename_i numeric
        rw [ite_eq_left numeric]
        exact ⟨numeric.imp (wf.resolve n) (wf.resolve n), (number_bounds ok).2.2.2⟩
      · rename_i otherKind
        rw [ite_eq_right otherKind]
        split at ok
        · rename_i buffer
          rw [ite_eq_left buffer]
          exact prefix_valid (wf.resolve n buffer) ok
        · exact (ok rfl).elim

theorem atom_bound (text : Source) (fs : Frames) (pos : Nat) :
    (atom text fs pos).after ≤ text.length + 1 := by
  simp only [atom]
  generalize (if take text pos .notK = 0 then pos else take text pos .notK) = start
  simp only [operand]
  split
  · by_cases live : identifier text start = {}
    · rw [live]; exact Nat.zero_le _
    · exact (identifier_span live).1.2.2
  · split
    · exact Nat.zero_le _
    · split
      · exact number_bound _ _
      · split
        · simp only [prefixTest]; split
          · exact literal_bound _ _
          · exact Nat.zero_le _
        · exact Nat.zero_le _

def connector (conjunction : Bool) := if conjunction then Token.andK else Token.orK
def continuation (conjunction : Bool) := if conjunction then Token.thenK else Token.elseK

def nextAtom (text : Source) (fs : Frames) (conjunction : Bool) (link : Nat) :=
  atom text fs (take text link (continuation conjunction))

theorem nextAtom_bound (text : Source) (fs : Frames) (conjunction : Bool) (link : Nat) :
    (nextAtom text fs conjunction link).after ≤ text.length + 1 := atom_bound _ _ _

/-- The native increasing variant discharges termination on every input.
The first missing connector transfers to the final Take, and a connector
with a malformed tail returns zero immediately. -/
def links (text : Source) (fs : Frames) (conjunction : Bool) (p : Nat) :
    Parsed (List Atom) :=
  if p = 0 then ⟨take text p .thenK, []⟩ else
  let link := take text p (connector conjunction)
  if link = 0 then ⟨take text p .thenK, []⟩ else
  let tail := nextAtom text fs conjunction link
  if tail.after ≤ p then ⟨0, []⟩ else
  let rest := links text fs conjunction tail.after
  ⟨rest.after, tail.item :: rest.item⟩
termination_by text.length + 1 - p
decreasing_by
  have bound := nextAtom_bound text fs conjunction link
  change text.length + 1 - tail.after < text.length + 1 - p
  change tail.after ≤ text.length + 1 at bound
  omega

theorem links_valid {text : Source} {fs : Frames} (wf : Scoped text fs)
    (conjunction : Bool) (p : Nat) (success : (links text fs conjunction p).after ≠ 0) :
    p ≠ 0 ∧ ∀ a ∈ (links text fs conjunction p).item, a.Valid (scope fs) := by
  rw [links] at success ⊢
  split at success
  · rename_i zero
    exact (success (by simp [zero])).elim
  · rename_i live
    rw [ite_eq_right live]
    refine ⟨live, ?_⟩
    dsimp only at success ⊢
    split at success
    · rename_i absent
      rw [ite_eq_left absent]
      simp
    · rename_i existsLink
      rw [ite_eq_right existsLink]
      split at success
      · exact (success rfl).elim
      · rename_i progress
        rw [ite_eq_right progress]
        let link := take text p (connector conjunction)
        let tail := nextAtom text fs conjunction link
        change ¬ tail.after ≤ p at progress
        have ih := links_valid wf conjunction tail.after success
        intro a member
        rcases List.mem_cons.mp member with eq | rest
        · subst a
          exact operand_valid wf ih.1
        · exact ih.2 a rest
termination_by text.length + 1 - p
decreasing_by
  have bound := nextAtom_bound text fs conjunction link
  change text.length + 1 - tail.after < text.length + 1 - p
  change tail.after ≤ text.length + 1 at bound
  omega

def guard (text : Source) (fs : Frames) (pos : Nat) : Parsed Condition :=
  let first := atom text fs pos
  let conjunction := take text first.after .andK != 0
  let rest := links text fs conjunction first.after
  ⟨rest.after, ⟨conjunction, first.item, rest.item⟩⟩

theorem guard_valid {text : Source} {fs : Frames} {pos : Nat} (wf : Scoped text fs)
    (ok : (guard text fs pos).after ≠ 0) : (guard text fs pos).item.Valid (scope fs) := by
  simp only [guard] at ok ⊢
  have facts := links_valid wf _ _ ok
  intro a member
  rcases List.mem_cons.mp member with eq | rest
  · subst a
    exact operand_valid wf facts.1
  · exact facts.2 a rest

end Silver.LocalInput.Scanner
