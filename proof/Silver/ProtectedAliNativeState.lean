module

public import Silver.ProtectedAliProjection

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
open Driver (Job)
open Packages.ProtectedObjects.Locking

/-! Successful-state interpretation. A failed State.Good test has no
continuation to the next word. In particular, a later test in the same
arm only conjoins conditions or is guarded by State.Good itself. We do
not project any part of a rejected receipt. All live fields, including
Owner and Is_Spec across End_Line, are retained.

Each cell is the value of an Ada packed Boolean array at its typed index.
Recording a key affects just its cell. No list of accepted input rows is
used to initialize these arrays. -/

abbrev Cells := (c : Column) → c.Index → Bool

def clear : Cells := fun _ _ => false

def Cells.receipt (a : Cells) : Receipt :=
  ⟨false, (fun who id => a .calls (who, id)), a .locks,
    (fun who op => a .runtime (who, op)), (fun id op => a .localRuntime (id, op)), false, false⟩

def Cells.write (a : Cells) (c : Column) (i : c.Index) : Cells :=
  fun d j => a d j || decide (d.key j = c.key i)

theorem write_same (a : Cells) (c : Column) (i : c.Index) :
    (a.write c i) c i = true := by simp [Cells.write]

theorem write_other (a : Cells) (c : Column) (i : c.Index) (d : Column) (j : d.Index)
    (other : d.key j ≠ c.key i) : (a.write c i) d j = a d j := by
  simp [Cells.write, other]

def Cells.add (a : Cells) (owner : Symbol) (targets : List Symbol) : Cells :=
  fun c i => a c i || match (c.key i).2 with
    | some t => decide (owner = (c.key i).1 ∧ t ∈ targets)
    | none => false

theorem add_nil (a : Cells) (owner) : a.add owner [] = a := by
  funext c i
  unfold Cells.add
  cases (c.key i).2 <;> simp

theorem add_append (a : Cells) (owner) (xs ys : List Symbol) :
    a.add owner (xs ++ ys) = (a.add owner xs).add owner ys := by
  funext c i
  unfold Cells.add
  cases (c.key i).2 <;> simp [Bool.or_assoc, Bool.and_or_distrib_left]

theorem add_one (a : Cells) (c : Column) (i : c.Index) {owner target}
    (key : c.key i = (owner, some target)) :
    a.write c i = a.add owner [target] := by
  funext d j
  unfold Cells.add Cells.write
  rw [key]
  cases d.key j with
  | mk s t => cases t <;> simp [eq_comm]

theorem add_local (a : Cells) (owner target : Symbol)
    (localTarget : (∃ i, target = .fn i) ∨ (∃ i, target = .proc i)) :
    a.add owner [target] = a := by
  rcases localTarget with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    funext c i <;> cases c <;> simp [Cells.add, Column.key]

def Cells.includeGraph (a : Cells) (s : Graph) : Cells := fun c i => a c i || s.cell c i

theorem include_empty (a : Cells) : a.includeGraph {} = a := by
  funext c i
  unfold Cells.includeGraph Graph.cell
  cases (c.key i).2 <;> simp [Graph.bit]

theorem include_direct (a : Cells) (s : Graph) (owner targets) :
    (a.includeGraph s).add owner targets = a.includeGraph (s.add owner targets) := by
  funext c i
  simp only [Cells.add, Cells.includeGraph, Graph.cell, Graph.add_bit, Bool.or_assoc]
  rfl

theorem include_lock (a : Cells) (s : Graph) (who : Caller) :
    (a.includeGraph s).write .locks who = a.includeGraph (s.lock (.caller who)) := by
  funext c i
  simp only [Cells.write, Cells.includeGraph, Graph.cell, Graph.lock_bit, Bool.or_assoc, show Column.key .locks who = (.caller who, none) by rfl]
  cases c.key i <;> simp [Bool.and_comm]

theorem include_join (a b : Graph) :
    ((clear.includeGraph a).includeGraph b).receipt = (a.join b).receipt := by
  have eq : (clear.includeGraph a).includeGraph b = Graph.cell (a.join b) := by
    funext c i
    simp only [Cells.includeGraph, clear, Bool.false_or, Graph.join_cell]
  rw [eq]
  rfl

inductive Phase | header | graph | finished deriving DecidableEq
inductive Kind
  | other | unitRow | dependency | version | gg | direct | locking | instance | marker
  deriving DecidableEq

structure Data where
  phase : Phase := .header
  header : Header := ⟨false, false, false, List.replicate 8 ' ', []⟩
  isSpec : Bool := false
  owner : Option Symbol := none
  seen : List Symbol := []
  bits : Cells
  locked : Bool := false
  hasInstance : Bool := false

structure Parser where
  data : Data
  kind : Kind := .other
  field : Nat := 0
  selected : Bool := false
  expected : Nat := 0
  edges : Nat := 0
  targets : List Symbol := []

def boundary (s : Data) : Parser := {data := s}

def increment (n : Nat) := if n < unknown + 8 then n + 1 else n
theorem increment_mono (n : Nat) : n ≤ increment n := by unfold increment; split <;> omega

/-- Source combinators specialize ordinary Ada expressions and statements.
Rendering preserves the original whitespace. Its only role in evaluation
is to determine the lexical boundaries. -/
structure Fragment (α : Type) where
  source : Bytes
  run : α

-- A rendering may contain thousands of characters. Associate to the right
-- so that each prefix is reduced once during the actual-source comparison.
scoped infixr:65 " +++ " => List.append

def Fragment.wrap {α} (before after : Bytes) (x : Fragment α) : Fragment α :=
  ⟨before +++ x.source +++ after, x.run⟩

def quote (cs : Bytes) := ['"'] ++ cs ++ ['"']

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
