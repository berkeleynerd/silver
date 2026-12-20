module

public import Silver.LocalInputSourceLibrary
public import Silver.LocalInputSourceStep

@[expose] public section

namespace Silver.LocalInput.Scanner.Native

set_option maxHeartbeats 500000
set_option maxRecDepth 8000

/-- Operands of the executable grammar, in source order within each
clause. The same values drive the byte rendering and the scanner below. -/
structure Plan where
  truth : Token := .trueK
  falsity : Token := .falseK
  child : List Token := Scanner.child
  main : List Token := mainHeader
  mode : List Token := modeHeader
  tail : List Token := modeTail
  excluded : List Token := Scanner.excluded
  mark : Token := .colon
  assign : Token := .assign
  string : Token := .string
  integer : Token := .integer
  boolean : Token := .boolean
  bufferLength : Nat := width
  semi : Token := .semi
  equal : Token := .equal
  unequal : Token := .unequal
  left : Token := .left
  range : Token := .range
  right : Token := .right
  first : Nat := 1
  negate : Token := .notK
  conjunction : Token := .andK
  disjunction : Token := .orK
  thenK : Token := .thenK
  elseK : Token := .elseK
  inK : Token := .inK
  loopK : Token := .loopK
  dot : Token := .dot
  put : Token := .putLine
  input : Token := .input
  read : Token := .readLine
  comma : Token := .comma
  mainName : Token := .main
  ifK : Token := .ifK
  beginK : Token := .beginK
  endK : Token := .endK
  forK : Token := .forK
  elsifK : Token := .elsifK
  nullK : Token := .nullK
  silverIO : Token := .silverIO

def plan : Plan := {}

def Plan.flag (a : Plan) (l : Leaves) (pos : Nat) : Nat :=
  let name := l.name pos
  if l.isWord name a.truth || l.isWord name a.falsity then name.after else 0

def Plan.header (a : Plan) (l : Leaves) : Nat :=
  let child := a.child.foldl l.take a.first
  let main := a.main.foldl l.take child
  let mode := a.mode.foldl l.take main
  a.tail.foldl l.take mode

/-- Descending frame order. A nonbinding marker has No_Name, so a
successful comparison never selects it. -/
def descend (l : Leaves) (n : Span) : Frames → Found
  | [] => {}
  | .marker .. :: rest => descend l n rest
  | .binding k name p :: rest =>
    if l.equivalent n name then ⟨some k, name, p⟩ else descend l n rest

theorem descend_eq (t : Source) (n : Span) (fs : Frames) :
    descend (standard t) n fs = lookup t n fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases f <;> simp only [descend, lookup, ih] <;> rfl

def Plan.fresh (a : Plan) (l : Leaves) (fs : Frames) (n : Span) : Bool :=
  l.allowed n && !(a.excluded.any (l.isWord n)) && (descend l n fs).kind.isNone

theorem fresh_eq (t : Source) (fs : Frames) (n : Span) :
    plan.fresh (standard t) fs n = fresh t fs n := by
  rw [Plan.fresh, descend_eq]
  rfl

def Plan.comparison (a : Plan) (l : Leaves) (pos : Nat) : Nat :=
  let eq := l.take pos a.equal
  if eq ≠ 0 then eq else l.take pos a.unequal

theorem comparison_eq (t : Source) (pos : Nat) :
    plan.comparison (standard t) pos = (comparison t pos).1 := by
  unfold Plan.comparison comparison
  dsimp only [plan, standard]
  split <;> rfl

def Plan.slice (a : Plan) (l : Leaves) (pos : Nat) : Nat :=
  let low := l.number (l.take pos a.left)
  let high := l.number (l.take low.after a.range)
  let item := l.literal (a.comparison l (l.take high.after a.right))
  if low.value = a.first ∧ a.first ≤ high.value ∧ high.value ≤ a.bufferLength ∧
      item.value = high.value then item.after else 0

theorem slice_eq (t : Source) (id pos : Nat) :
    plan.slice (standard t) pos = (prefixTest t id pos).after := by
  unfold Plan.slice
  dsimp only
  rw [comparison_eq]
  rfl

def Plan.operand (a : Plan) (l : Leaves) (fs : Frames) (n : Span) (neg : Nat) : Nat :=
  let binding := descend l n fs
  if binding.kind = some .flag then n.after
  else if neg ≠ 0 then 0
  else if binding.kind = some .integer ∨ binding.kind = some .index then
    (l.number (a.comparison l n.after)).after
  else if binding.kind = some .buffer then a.slice l n.after
  else 0

theorem operand_eq (t : Source) (fs : Frames) (n : Span) (neg : Nat) :
    plan.operand (standard t) fs n neg = (operand t fs n neg).after := by
  simp only [Plan.operand, operand, descend_eq, comparison_eq]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · exact slice_eq _ _ _
        · rfl

def Plan.atom (a : Plan) (l : Leaves) (fs : Frames) (pos : Nat) : Nat :=
  let neg := l.take pos a.negate
  let name := l.name (if neg = 0 then pos else neg)
  a.operand l fs name neg

theorem atom_eq (t : Source) (fs : Frames) (pos : Nat) :
    plan.atom (standard t) fs pos = (atom t fs pos).after := by
  simp only [Plan.atom, operand_eq]
  rfl

/-- Fuel is solely a structural presentation of the increasing P variant.
The proof below removes it on every source, including every failing path. -/
def Plan.chain (a : Plan) (l : Leaves) (fs : Frames) (conj : Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, p =>
    if p = 0 then l.take p a.thenK else
    let link := l.take p (if conj then a.conjunction else a.disjunction)
    if link = 0 then l.take p a.thenK else
    let tail := a.atom l fs (l.take link (if conj then a.thenK else a.elseK))
    if tail ≤ p then 0 else a.chain l fs conj n tail

theorem chain_eq (t : Source) (fs : Frames) (conj : Bool) (fuel pos : Nat)
    (enough : t.length + 1 < fuel + pos) :
    plan.chain (standard t) fs conj fuel pos = (links t fs conj pos).after := by
  induction fuel generalizing pos with
  | zero =>
    have outside : next t pos = 0 := by simp [next, show ¬pos ≤ t.length + 1 by omega]
    have fail (tok : Token) : take t pos tok = 0 := by simp [take, outside]
    rw [links]
    simp [Plan.chain, fail]
  | succ n ih =>
    rw [Plan.chain, links]
    change (if pos = 0 then take t pos .thenK else
      let link := take t pos (connector conj)
      if link = 0 then take t pos .thenK else
      let tail := plan.atom (standard t) fs (take t link (continuation conj))
      if tail ≤ pos then 0 else plan.chain (standard t) fs conj n tail) = _
    have link_eq (link : Nat) :
        plan.atom (standard t) fs (take t link (continuation conj)) =
          (nextAtom t fs conj link).after := atom_eq _ _ _
    simp +instances only [link_eq]
    split
    · rfl
    · split
      · rfl
      · by_cases stop : (nextAtom t fs conj (take t pos (connector conj))).after ≤ pos
        · simp only [stop, ↓reduceIte]
        · simp only [stop, ↓reduceIte]
          exact ih (nextAtom t fs conj (take t pos (connector conj))).after (by omega)

def Plan.guard (a : Plan) (l : Leaves) (fs : Frames) (pos fuel : Nat) : Nat :=
  let p := a.atom l fs pos
  let conj := l.take p a.conjunction != 0
  a.chain l fs conj fuel p

theorem guard_eq (t : Source) (fs : Frames) (pos : Nat) :
    plan.guard (standard t) fs pos (t.length + 2) = (guard t fs pos).after := by
  simp only [Plan.guard, atom_eq]
  rw [chain_eq _ _ _ _ _ (by omega)]
  rfl

end Silver.LocalInput.Scanner.Native
