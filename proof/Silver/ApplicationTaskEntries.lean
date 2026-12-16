module

public import Silver.ApplicationEntryReaders
public import Silver.PackageBindingsCompletionFacts

@[expose] public section

namespace Silver.ApplicationPackageNames
open PackageBindings

/-- The entry header is read in the private declaration environment.
The cell id counts both kinds of component in declaration order. -/
def taskBarrier (text : Source) (info : Metadata) : NameSpan :=
  barrierName text (info.routineAt 2).bodyName.after

def taskCell (text : Source) (info : Metadata) : Nat :=
  lookupState (metadataText text) info (taskBarrier text info)

def taskHeadersRejected (text : Source) (info : Metadata) : Bool :=
  decide (info.routines.length ≠ 2) || decide (info.protectedRoutineCount ≠ 2) ||
    entryAt text (info.routineAt 1).specFirst || entryAt text (info.routineAt 1).bodyFirst ||
    !entryAt text (info.routineAt 2).specFirst || !entryAt text (info.routineAt 2).bodyFirst

def validTaskEntries (text : Source) (info : Metadata) : Bool :=
  if entryFree text info then true else
  if taskHeadersRejected text info then false else
  let cell := taskCell text info
  decide (1 ≤ cell ∧ cell ≤ info.protectedStateCount) && decide ((info.stateAt cell).kind = .boolean)

/-- The proof records both complete matching introducers and the exact
source name resolved by the private-state lookup. -/
structure EntryBinding (text : Source) (info : Metadata) (cell : Nat) : Prop where
  actions : info.routines.length = 2
  count : info.protectedRoutineCount = 2
  procedureSpec : entryAt text (info.routineAt 1).specFirst = false
  procedureBody : entryAt text (info.routineAt 1).bodyFirst = false
  entrySpec : entryAt text (info.routineAt 2).specFirst = true
  entryBody : entryAt text (info.routineAt 2).bodyFirst = true
  resolved : taskCell text info = cell
  positive : 1 ≤ cell
  privateCell : cell ≤ info.protectedStateCount
  bounded : cell ≤ info.states.length
  boolean : (info.stateAt cell).kind = .boolean
  declared : sameName (metadataText text) (info.stateAt cell).name (taskBarrier text info) = true

theorem bind_entry {text : Source} {info : Metadata}
    (valid : validTaskEntries text info = true) (present : entryFree text info ≠ true) :
    EntryBinding text info (taskCell text info) := by
  unfold validTaskEntries at valid
  rw [ite_eq_right present] at valid
  split at valid
  · contradiction
  · rename_i matching
    have matched := Bool.eq_false_iff.mpr matching
    simp [taskHeadersRejected] at matched
    simp only [Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨⟨⟨⟨actions, count⟩, first⟩, firstBody⟩, second⟩, secondBody⟩ := matched
    refine ⟨actions, count, first, firstBody, second, secondBody, rfl, valid.1.1,
      valid.1.2, ?_, valid.2, ?_⟩
    · exact lookupFrom_bound (metadataText text) (taskBarrier text info)
        (fun index => (info.stateAt index).name) info.states.length
    · exact lookupFrom_found (text := metadataText text) (name := taskBarrier text info)
        (itemName := fun index => (info.stateAt index).name)
        (limit := info.states.length) (Nat.ne_of_gt valid.1.1)

/-- The evidence reader reclassifies the original bytes at operation two.
The packed source bounds follow from the complete metadata guard. Conversely,
the protected count makes this row part of the finite exclusion scan. -/
theorem entry_keyword_iff {text : Source} {info : Metadata}
    (complete : completeMetadata (metadataText text) info = true)
    (entries : validTaskEntries text info = true) :
    entryFree text info ≠ true ↔
      let pos := (info.routineAt 2).specFirst
      info.protectedRoutineCount = 2 ∧ 0 < text.length ∧ text.length ≤ maxSourceLength ∧
      0 < pos ∧ pos ≤ text.length + 1 ∧ packageWord text pos "entry" ≠ 0 := by
  have valid := completeMetadata_valid complete
  simp only [validMetadata, Bool.and_eq_true, decide_eq_true_eq] at valid
  have layout := valid.1.1.1.1.1.1.1.1.1
  have header := valid.1.1.1.1.1.1.2
  simp only [protectedHeaderValid, Bool.and_eq_true, decide_eq_true_eq] at header
  constructor
  · intro present
    have binding := bind_entry entries present
    have keyword := binding.entrySpec
    simp only [entryAt, Bool.and_eq_true, decide_eq_true_eq] at keyword
    refine ⟨binding.count, layout.2.1, layout.2.2.1, ?_, keyword⟩
    apply Nat.pos_of_ne_zero
    intro zero
    exact keyword.2 (by simp [zero, packageWord, Compose.skipAt])
  · rintro ⟨two, _, _, _, inside, found⟩ free
    have included : 2 ≤ info.routines.length := two ▸ header.1.2.2
    have absent := (entryFree_at free 2 (by decide) included).1
    simp [entryAt, inside, found] at absent

end Silver.ApplicationPackageNames
