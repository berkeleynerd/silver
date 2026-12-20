module

public import Silver.LocalInputReply
public import Silver.SequenceEffects

@[expose] public section

namespace Silver.LocalInput

/-- Keys are the first byte of the defining identifier. Distinct occurrences
of a use share their resolved defining key. The loop key has read-only type. -/
inductive Kind
  | buffer | integer | flag | index
  deriving DecidableEq, Repr

inductive Value
  | buffer (bytes : Source)
  | integer (n : Nat)
  | flag (b : Bool)
  deriving DecidableEq, Repr

def Value.kind : Value → Kind
  | .buffer _ => .buffer
  | .integer _ => .integer
  | .flag _ => .flag

def Value.Valid : Value → Prop
  | .buffer bytes => Buffer bytes
  | .integer n => n ≤ maxSourceLength
  | .flag _ => True

structure Declaration where
  id : Nat
  initial : Value
  deriving DecidableEq, Repr

abbrev Scope := Nat → Option Kind
def emptyScope : Scope := fun _ => none
def bind (scope : Scope) (id : Nat) (kind : Kind) : Scope :=
  fun i => if i = id then some kind else scope i

def declarationsScope (scope : Scope) : List Declaration → Scope
  | [] => scope
  | d :: ds => declarationsScope (bind scope d.id d.initial.kind) ds

def DeclarationsValid (scope : Scope) : List Declaration → Prop
  | [] => True
  | d :: ds => scope d.id = none ∧ d.initial.Valid ∧
      DeclarationsValid (bind scope d.id d.initial.kind) ds

inductive Atom
  | flag (id : Nat) (negated : Bool)
  | number (id : Nat) (unequal : Bool) (value : Nat)
  | slice (id length : Nat) (unequal : Bool) (literal : Source)
  deriving DecidableEq, Repr

structure Condition where
  conjunction : Bool
  first : Atom
  rest : List Atom
  deriving DecidableEq, Repr

def Atom.Valid (scope : Scope) : Atom → Prop
  | .flag id _ => scope id = some .flag
  | .number id _ value =>
      (scope id = some .integer ∨ scope id = some .index) ∧ value ≤ maxSourceLength
  | .slice id length _ literal => scope id = some .buffer ∧
      1 ≤ length ∧ length ≤ width ∧ literal.length = length ∧ Bindings.Printable literal

def Condition.Valid (scope : Scope) (condition : Condition) : Prop :=
  ∀ atom ∈ condition.first :: condition.rest, atom.Valid scope

/-- An elsif occurs as a choice in the false arm. Empty continuations and
absent alternatives are represented by done. The source grammar additionally
requires a statement in every written arm, loop body and Main. -/
inductive Block
  | done
  | skip (rest : Block)
  | read (line count status : Nat) (rest : Block)
  | putLine (bytes : Source) (rest : Block)
  | assign (id : Nat) (value : Bool) (rest : Block)
  | choice (guard : Condition) (yes no rest : Block)
  | loop (index lower upper : Nat) (body rest : Block)
  deriving DecidableEq, Repr

structure Targets (scope : Scope) (line count status : Nat) : Prop where
  lineKind : scope line = some .buffer
  countKind : scope count = some .integer
  statusKind : scope status = some .integer
  distinct : count ≠ status

theorem Targets.apart {scope line count status} (t : Targets scope line count status) :
    line ≠ count ∧ line ≠ status ∧ count ≠ status := by
  refine ⟨?_, ?_, t.distinct⟩
  · intro same
    have h := t.countKind
    rw [← same, t.lineKind] at h
    contradiction
  · intro same
    have h := t.statusKind
    rw [← same, t.lineKind] at h
    contradiction

def Block.Valid (scope : Scope) : Block → Prop
  | .done => True
  | .skip rest => rest.Valid scope
  | .read line count status rest => Targets scope line count status ∧ rest.Valid scope
  | .putLine bytes rest => (Sequence.Effect.output bytes).Valid ∧ rest.Valid scope
  | .assign id _ rest => scope id = some .flag ∧ rest.Valid scope
  | .choice guard yes no rest => guard.Valid scope ∧ yes.Valid scope ∧ no.Valid scope ∧ rest.Valid scope
  | .loop index lower upper body rest => scope index = none ∧ lower ≤ maxSourceLength ∧
      upper ≤ maxSourceLength ∧ body.Valid (bind scope index .index) ∧ rest.Valid scope

def Block.reads : Block → Bool
  | .done => false
  | .read .. => true
  | .skip rest | .putLine _ rest | .assign _ _ rest => rest.reads
  | .choice _ yes no rest => yes.reads || no.reads || rest.reads
  | .loop _ _ _ body rest => body.reads || rest.reads

def Block.outputs : Block → Bool
  | .done => false
  | .putLine .. => true
  | .skip rest | .read _ _ _ rest | .assign _ _ rest => rest.outputs
  | .choice _ yes no rest => yes.outputs || no.outputs || rest.outputs
  | .loop _ _ _ body rest => body.outputs || rest.outputs

structure Program where
  declarations : List Declaration
  body : Block
  deriving DecidableEq, Repr

def Program.scope (p : Program) : Scope := declarationsScope emptyScope p.declarations

structure Program.Valid (p : Program) : Prop where
  initialized : DeclarationsValid emptyScope p.declarations
  body : p.body.Valid p.scope
  reads : p.body.reads = true

end Silver.LocalInput
