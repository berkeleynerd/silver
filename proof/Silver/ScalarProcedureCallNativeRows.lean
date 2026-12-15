module

public import Silver.ScalarProcedureCallNativePayload

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Compose Predicate PackageBindings ApplicationPackages

structure Frame where
  cursor : Nat
  named : Bool
  rows : Nat → Actual
  result : ApplicationScan
  writes : StateSet

/-- The written ordinal determines the comma or close. The independently
selected formal slot determines the parameter, payload and table update. -/
structure Written where
  ordinal : Nat
  cursor : Nat
  namedBefore : Bool
  selection : ActualAssociation
  actual : Actual
  next : Nat

def delimiter (text : Source) (ordinal last after : Nat) : Nat :=
  fixedAfter text after (if ordinal = last then ")" else ",") false

def Site.entry (s : Site) (read : ReadInput) (id : Identity) (after first last : Nat)
    (before : Frame) (ordinal : Nat) : Option Written :=
  let chosen := association s.text s.catalog s.locals id before.cursor first last ordinal before.named
  if chosen.formal = 0 ∨ (before.rows chosen.formal).after ≠ 0 then none else
    let f := formal s.catalog s.locals (some (id, after)) chosen.formal
    let a := payloadBody.eval s read chosen.payloadFirst f
    if a.after = 0 then none else
      let next := delimiter s.text.bytes ordinal last a.after
      if next = 0 then none else some ⟨ordinal, before.cursor, before.named, chosen, a, next⟩

def Frame.install (before : Frame) (r : Written) : Frame :=
  {cursor := r.next, named := r.selection.named
   rows := fun slot => if slot = r.selection.formal then r.actual else before.rows slot
   result := {before.result with
     reads := stateUnion before.result.reads r.actual.reads
     watchedObject := before.result.watchedObject || r.actual.watchedObject
     queriesValidity := before.result.queriesValidity || r.actual.queriesValidity
     directCallees := unionCallees before.result.directCallees r.actual.directCallees}
   writes := ApplicationPackageCalls.markState before.writes r.actual.state}

def Site.parseRows (s : Site) (read : ReadInput) (id : Identity) (after first last : Nat)
    (before : Frame) : List Nat → Option Frame
  | [] => some before
  | ordinal :: more => do
    let r ← s.entry read id after first last before ordinal
    s.parseRows read id after first last (before.install r) more

structure RowAt (s : Site) (read : ReadInput) (id : Identity) (after first last : Nat)
    (before : Frame) (ordinal : Nat) (r : Written) : Prop where
  written : r.ordinal = ordinal
  cursor : r.cursor = before.cursor
  named : r.namedBefore = before.named
  selected : r.selection = association s.text s.catalog s.locals id r.cursor first last r.ordinal r.namedBefore
  nonzero : r.selection.formal ≠ 0
  empty : (before.rows r.selection.formal).after = 0
  payload : r.actual = payloadBody.eval s read r.selection.payloadFirst
    (formal s.catalog s.locals (some (id, after)) r.selection.formal)
  present : r.actual.after ≠ 0
  punctuation : r.next = delimiter s.text.bytes r.ordinal last r.actual.after
  nextPresent : r.next ≠ 0

theorem entry_original {s : Site} {read id after first last before ordinal r}
    (found : s.entry read id after first last before ordinal = some r) :
    RowAt s read id after first last before ordinal r := by
  unfold Site.entry at found
  dsimp only at found
  split at found
  · contradiction
  · rename_i selected
    split at found
    · contradiction
    · rename_i present
      split at found
      · contradiction
      · rename_i next
        cases Option.some.inj found
        obtain ⟨nonzero, unseen⟩ := not_or.mp selected
        exact ⟨rfl, rfl, rfl, rfl, nonzero, Classical.not_not.mp unseen, rfl, present, rfl, next⟩

inductive RowsAt (s : Site) (read : ReadInput) (id : Identity) (after first last : Nat) :
    Frame → List Nat → List Written → Frame → Prop
  | done (b) : RowsAt s read id after first last b [] [] b
  | next {b ordinal more tail r finish} : RowAt s read id after first last b ordinal r →
    RowsAt s read id after first last (b.install r) more tail finish →
    RowsAt s read id after first last b (ordinal :: more) (r :: tail) finish

theorem parse_original {s : Site} {read id after first last} {before : Frame} {order : List Nat} {finish : Frame}
    (found : s.parseRows read id after first last before order = some finish) :
    ∃ entries, RowsAt s read id after first last before order entries finish := by
  induction order generalizing before with
  | nil =>
    cases Option.some.inj found
    exact ⟨[], .done _⟩
  | cons ordinal more ih =>
    change (s.entry read id after first last before ordinal).bind _ = some finish at found
    obtain ⟨r, one, rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨tail, following⟩ := ih rest
    exact ⟨r :: tail, .next (entry_original one) following⟩

theorem RowsAt.preserves {s read id after first last before order entries finish slot}
    (source : RowsAt s read id after first last before order entries finish)
    (occupied : (before.rows slot).after ≠ 0) : finish.rows slot = before.rows slot := by
  induction source with
  | done => rfl
  | @next b ordinal more tail r final row rest ih =>
    have different : slot ≠ r.selection.formal := fun eq => occupied (eq ▸ row.empty)
    have same : (b.install r).rows slot = b.rows slot := ite_eq_right different
    exact (ih (same ▸ occupied)).trans same

theorem RowsAt.installed {s read id after first last before order entries finish}
    (source : RowsAt s read id after first last before order entries finish) :
    ∀ r ∈ entries, finish.rows r.selection.formal = r.actual := by
  induction source with
  | done => simp
  | @next b ordinal more tail r final row rest ih =>
    intro item member
    rcases List.mem_cons.mp member with rfl | later
    · have set : (b.install item).rows item.selection.formal = item.actual := ite_eq_left rfl
      exact (rest.preserves (set ▸ row.present)).trans set
    · exact ih item later

theorem RowsAt.origin {s read id after first last before order entries finish slot}
    (source : RowsAt s read id after first last before order entries finish)
    (occupied : (finish.rows slot).after ≠ 0) :
    (before.rows slot).after ≠ 0 ∨ ∃ r ∈ entries, r.selection.formal = slot := by
  induction source with
  | done => exact Or.inl occupied
  | @next b ordinal more tail r final row rest ih =>
    rcases ih occupied with previous | ⟨item, member, selected⟩
    · by_cases same : slot = r.selection.formal
      · exact Or.inr ⟨r, List.mem_cons_self, same.symm⟩
      · exact Or.inl (by simpa only [Frame.install, same, ↓reduceIte] using previous)
    · exact Or.inr ⟨item, List.mem_cons_of_mem _ member, selected⟩

theorem RowsAt.ordinals {s read id after first last before order entries finish}
    (source : RowsAt s read id after first last before order entries finish) :
    entries.map Written.ordinal = order := by
  induction source with
  | done => rfl
  | next row _ ih => simp [row.written, ih]

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
