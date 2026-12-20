module

public import Silver.LocalInputPolicy

@[expose] public section

namespace Silver.LocalInput.Policy

/-- The producer can independently eliminate the reader and the reply.
The same view must govern the entity map and *every* dependency list. -/
inductive View | eliminated | readOnly | replyOnly | both
  deriving DecidableEq

def View.read (v : View) : Bool := decide (v = .readOnly ∨ v = .both)
def View.reply (v : View) : Bool := decide (v = .replyOnly ∨ v = .both)

theorem unique_view {v w : View} (read : v.read = w.read) (reply : v.reply = w.reply) :
    v = w := by
  cases v <;> cases w <;> first | rfl | contradiction | (revert read reply; decide)

inductive Job | reader | libc | main (v : View)
  deriving DecidableEq

inductive Coverage | all | spec
  deriving DecidableEq

def Job.expected : Job → Entity → Bool
  | .reader, e => decide (e = .inputPackage ∨ e = .readLine ∨ e = .readByte ∨ e = .setExitStatus)
  | .libc, e => decide (e = .inputLibc ∨ e = .readByte)
  | .main v, .readLine => v.read
  | .main v, .putLine => v.reply
  | .main _, e => decide (e = .main)

def Job.coverage : Job → Entity → Option Coverage
  | .reader, .inputPackage | .reader, .readLine | .libc, .inputLibc | .main _, .main => some .all
  | .libc, .readByte => some .spec
  | _, _ => none

structure Maps where
  names : List Entity
  coverage : List (Entity × Coverage)

structure MapsOK (j : Job) (sourceReply : Bool) (m : Maps) : Prop where
  unique : m.names.Nodup
  single : (m.coverage.map Prod.fst).Nodup
  entities : ∀ e, e ∈ m.names ↔ j.expected e = true
  covered : ∀ e c, (e, c) ∈ m.coverage ↔ j.coverage e = some c
  permitted : ∀ v, j = .main v → v.reply = true → sourceReply = true

theorem covered_entities (j : Job) (e : Entity) (c : Coverage) :
    j.coverage e = some c → j.expected e = true := by
  cases j <;> cases e <;> cases c <;> simp [Job.coverage, Job.expected]

theorem retained_calls {v m sourceReply} (ok : MapsOK (.main v) sourceReply m) :
    (.readLine ∈ m.names ↔ v.read = true) ∧ (.putLine ∈ m.names ↔ v.reply = true) ∧
    (.putLine ∈ m.names → sourceReply = true) :=
  ⟨ok.entities .readLine, ok.entities .putLine, fun h => ok.permitted v rfl ((ok.entities _).mp h)⟩

theorem map_determines_view {v w m sr} (left : MapsOK (.main v) sr m)
    (right : MapsOK (.main w) sr m) : v = w := by
  obtain ⟨a, b, _⟩ := retained_calls left
  obtain ⟨c, d, _⟩ := retained_calls right
  apply unique_view
  · exact Bool.eq_iff_iff.mpr (a.symm.trans c)
  · exact Bool.eq_iff_iff.mpr (b.symm.trans d)

inductive Token | effects | safety | post
  deriving DecidableEq

structure Claim where
  owner : Entity
  token : Token
  deriving DecidableEq

inductive Slot | elaboration | readerSafety | readerPost | mainSafety | mainEffects
  deriving DecidableEq

def Slot.claim : Slot → Claim
  | .elaboration => ⟨.inputPackage, .safety⟩
  | .readerSafety => ⟨.readLine, .safety⟩
  | .readerPost => ⟨.readLine, .post⟩
  | .mainSafety => ⟨.main, .safety⟩
  | .mainEffects => ⟨.main, .effects⟩

def Claim.index (c : Claim) : Slot :=
  if c.owner = .inputPackage then .elaboration
  else if c.owner = .readLine then (if c.token = .post then .readerPost else .readerSafety)
  else if c.token = .effects then .mainEffects else .mainSafety

def Job.allowed : Job → Claim → Bool
  | .reader, c => decide (c.token ≠ .effects ∧
      (c.owner = .readLine ∨ (c.owner = .inputPackage ∧ c.token ≠ .post)))
  | .libc, _ => false
  | .main _, c => decide (c.owner = .main ∧ c.token ≠ .post)

theorem slot_index (s : Slot) : s.claim.index = s := by cases s <;> rfl

theorem claim_inverse {j : Job} {c : Claim} (valid : j.allowed c = true) :
    c.index.claim = c := by
  obtain ⟨e, t⟩ := c
  cases j <;> cases e <;> cases t <;> first | rfl | contradiction

/-- The true cells of an Ada Boolean array are represented by a list.
Rejecting an already set cell matters for both claims and references. -/
def fresh {α : Type} [DecidableEq α] : List α → List α → Bool
  | [], _ => true
  | x :: xs, seen => decide (x ∉ seen) && fresh xs (x :: seen)

theorem fresh_iff {α : Type} [DecidableEq α] (xs seen : List α) :
    fresh xs seen = true ↔ xs.Nodup ∧ ∀ a ∈ xs, a ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [fresh]
  | cons x xs ih =>
    simp only [fresh, Bool.and_eq_true_iff, decide_eq_true_eq, ih, List.nodup_cons, List.mem_cons]
    grind

def Job.requiredReference : Job → Claim → Claim → Bool
  | .libc, _, _ => false
  | .reader, c, r =>
    decide (c.owner = .readLine ∧ (r.owner = .readByte ∨ r.owner = .setExitStatus) ∧
      r.token ≠ .post)
  | .main v, c, r =>
    decide (c.owner = .main ∧
      ((r.owner = .readLine ∧ v.read = true) ∨ (r.owner = .putLine ∧ v.reply = true)) ∧
      (r.token = .effects ∨ c.token ≠ .effects))

structure Entry where
  claim : Claim
  references : List Claim

def Entry.slot (e : Entry) := e.claim.index

structure EntryOK (j : Job) (e : Entry) : Prop where
  allowed : j.allowed e.claim = true
  freshReferences : fresh e.references [] = true
  complete : ∀ r, r ∈ e.references ↔ j.requiredReference e.claim r = true

structure Needs where
  safety : Bool
  effects : Bool

def needs (flowEmpty proofEmpty : Bool) : Needs :=
  ⟨!proofEmpty, flowEmpty⟩

def Job.requiredSlot : Job → Needs → Slot → Bool
  | .reader, _, s => decide (s = .elaboration ∨ s = .readerSafety ∨ s = .readerPost)
  | .main _, n, .mainSafety => n.safety
  | .main _, n, .mainEffects => n.effects
  | _, _, _ => false

def Job.live : Job → Needs → Prop
  | .main v, n => v = .eliminated ∨ n.safety = true ∨ n.effects = true
  | _, _ => True

structure Dependencies (j : Job) (n : Needs) (es : List Entry) : Prop where
  every : ∀ e ∈ es, EntryOK j e
  unique : fresh (es.map Entry.slot) [] = true
  complete : ∀ s, s ∈ es.map Entry.slot ↔ j.requiredSlot n s = true
  live : j.live n

theorem exact_claims {j n es} (ok : Dependencies j n es) (s : Slot) :
    (∃ e ∈ es, e.claim = s.claim) ↔ j.requiredSlot n s = true := by
  rw [← ok.complete, List.mem_map]
  constructor
  · rintro ⟨e, mem, matched⟩
    exact ⟨e, mem, by simp [Entry.slot, matched, slot_index]⟩
  · rintro ⟨e, mem, matched⟩
    subst s
    exact ⟨e, mem, (claim_inverse (ok.every e mem).allowed).symm⟩

theorem empty_import {n es} (ok : Dependencies .libc n es) : es = [] := by
  cases es with
  | nil => rfl
  | cons e es => have impossible := (ok.every e List.mem_cons_self).allowed; contradiction

theorem reader_claims {n es} (ok : Dependencies .reader n es) :
    (∃ e ∈ es, e.claim = Slot.elaboration.claim) ∧
    (∃ e ∈ es, e.claim = Slot.readerSafety.claim) ∧
    (∃ e ∈ es, e.claim = Slot.readerPost.claim) ∧ (es.map Entry.slot).Nodup :=
  ⟨(exact_claims ok _).mpr rfl, (exact_claims ok _).mpr rfl,
   (exact_claims ok _).mpr rfl, ((fresh_iff _ _).mp ok.unique).1⟩

theorem main_claims {v flowEmpty proofEmpty es}
    (ok : Dependencies (.main v) (needs flowEmpty proofEmpty) es) :
    ((∃ e ∈ es, e.claim = Slot.mainSafety.claim) ↔ proofEmpty = false) ∧
    ((∃ e ∈ es, e.claim = Slot.mainEffects.claim) ↔ flowEmpty = true) ∧
    (es.map Entry.slot).Nodup := by
  refine ⟨?_, exact_claims ok .mainEffects, ((fresh_iff _ _).mp ok.unique).1⟩
  rw [exact_claims ok]
  simp [needs, Job.requiredSlot]

theorem main_references {v e} (ok : EntryOK (.main v) e) (r : Claim) :
    (r ∈ e.references ↔
      ((r.owner = .readLine ∧ v.read = true) ∨ (r.owner = .putLine ∧ v.reply = true)) ∧
      (r.token = .effects ∨ e.claim.token ≠ .effects)) ∧ e.references.Nodup := by
  have owner : e.claim.owner = .main := (of_decide_eq_true ok.allowed).1
  exact ⟨by rw [ok.complete]; simp [Job.requiredReference, owner],
    ((fresh_iff _ _).mp ok.freshReferences).1⟩

theorem reader_references {e} (ok : EntryOK .reader e) (r : Claim) :
    (r ∈ e.references ↔ e.claim.owner = .readLine ∧
      (r.owner = .readByte ∨ r.owner = .setExitStatus) ∧ r.token ≠ .post) ∧
    e.references.Nodup :=
  ⟨by rw [ok.complete]; simp [Job.requiredReference],
    ((fresh_iff _ _).mp ok.freshReferences).1⟩

end Silver.LocalInput.Policy
