module

public import Silver.LocalInputSourceLexical

@[expose] public section

namespace Silver.LocalInput.Scanner

set_option maxHeartbeats 500000

/-- Only these seven kinds are pushed. The list is the active prefix of
Frames in reverse order, retaining the original post-event cursor. -/
inductive Marker | main | thenArm | elseArm
  deriving DecidableEq

inductive Frame
  | binding (kind : Kind) (name : Span) (after : Nat)
  | marker (which : Marker) (after : Nat)
  deriving DecidableEq

abbrev Frames := List Frame

inductive Phase | declarations | main | thenArm | elseArm | loopBody
  deriving DecidableEq

def top : Frames → Phase
  | .marker .main _ :: _ => .main
  | .marker .thenArm _ :: _ => .thenArm
  | .marker .elseArm _ :: _ => .elseArm
  | .binding .index .. :: _ => .loopBody
  | _ => .declarations

def scope : Frames → Scope
  | [] => emptyScope
  | .marker .. :: fs => scope fs
  | .binding k n _ :: fs => bind (scope fs) n.first k

structure Found where
  kind : Option Kind := none
  name : Span := {}
  after : Nat := 0

def same (text : Source) (a b : Span) : Bool :=
  decide (a.Valid text) && decide (b.Valid text) &&
    Named.equalName text a.first a.after b.first b.after

/-- A marker's No_Name fails Valid. Iteration in the opposite order would
give the wrong result on a general stack with shadowed names. -/
def lookup (text : Source) (n : Span) : Frames → Found
  | [] => {}
  | .marker .. :: fs => lookup text n fs
  | .binding k b p :: fs =>
    if same text n b then ⟨some k, b, p⟩ else lookup text n fs

def excluded : List Token := [.integer, .boolean, .trueK, .falseK]

def fresh (text : Source) (fs : Frames) (n : Span) : Bool :=
  decide (n.Valid text) && !Named.forbiddenName text n.first n.after &&
    !(excluded.any (isWord text n)) && (lookup text n fs).kind.isNone

def Span.Genuine (n : Span) (text : Source) : Prop :=
  n.Valid text ∧ n.after = Named.identifierEnd text n.first

theorem identifier_genuine {text : Source} {pos : Nat} (h : (identifier text pos).Valid text) :
    (identifier text pos).Genuine text := by
  have live : identifier text pos ≠ {} := by
    intro empty
    rw [empty] at h
    exact Nat.not_succ_le_zero 0 h.1
  exact ⟨h, (identifier_span live).2.2.2⟩

theorem same_self {text : Source} {a b : Span} (left : a.Genuine text)
    (right : b.Genuine text) (id : a.first = b.first) : same text a b = true := by
  have last : a.after = b.after := by rw [left.2, right.2, id]
  simp [same, left.1, right.1, Named.equalName, id, last]

/-- Only defining spans occur here. Distinct first bytes give distinct
keys, even when a popped loop's spelling is later reused. -/
inductive Scoped (text : Source) : Frames → Prop
  | empty : Scoped text []
  | marker {fs m p} : Scoped text fs → Scoped text (.marker m p :: fs)
  | binding {fs k n p} : Scoped text fs → Span.Genuine n text →
      scope fs n.first = none → Scoped text (.binding k n p :: fs)

theorem Scoped.miss {text : Source} {fs : Frames} (wf : Scoped text fs) {n : Span}
    (genuine : n.Genuine text) (absent : (lookup text n fs).kind = none) :
    scope fs n.first = none := by
  induction wf with
  | empty => rfl
  | marker _ ih => exact ih absent
  | @binding fs k b p before legal unused ih =>
    simp only [lookup] at absent
    split at absent
    · contradiction
    · rename_i different
      have ne : n.first ≠ b.first := fun eq => different (same_self genuine legal eq)
      exact (ite_eq_right ne).trans (ih absent)

theorem Scoped.newKey {text : Source} {fs : Frames} (wf : Scoped text fs) {pos : Nat}
    (free : fresh text fs (identifier text pos) = true) :
    (identifier text pos).Genuine text ∧ scope fs (identifier text pos).first = none := by
  simp only [fresh, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at free
  have legal := identifier_genuine free.1.1.1
  exact ⟨legal, wf.miss legal free.2⟩

theorem Scoped.resolve {text : Source} {fs : Frames} (wf : Scoped text fs) (n : Span)
    {k : Kind} (found : (lookup text n fs).kind = some k) :
    scope fs (lookup text n fs).name.first = some k := by
  induction wf with
  | empty => contradiction
  | marker _ ih => exact ih found
  | @binding fs kind b p before legal unused ih =>
    simp only [lookup, scope] at found ⊢
    split at found
    · rename_i eq
      rw [ite_eq_left eq]
      have kindEq : kind = k := Option.some.inj found
      simp only [bind, ↓reduceIte, kindEq]
    · rename_i ne
      rw [ite_eq_right ne]
      have inner := ih found
      have apart : (lookup text n fs).name.first ≠ b.first := by
        intro eq
        rw [eq, unused] at inner
        contradiction
      exact (ite_eq_right apart).trans inner

theorem same_iff {text : Source} {a b : Span} (left : a.Valid text)
    (right : b.Valid text) :
    same text a b = true ↔
      Named.canonicalName text a.first a.after = Named.canonicalName text b.first b.after := by
  simp only [same, left, right, decide_true, Bool.true_and]
  exact Named.equalName_iff _ _ _ _ _ left.1 (Nat.le_of_lt left.2.1) left.2.2
    right.1 (Nat.le_of_lt right.2.1) right.2.2

end Silver.LocalInput.Scanner
