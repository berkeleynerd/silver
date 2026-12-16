module

public import Silver.ApplicationPackageNames
public import Silver.ComposeBounds

@[expose] public section

namespace Silver.ApplicationPackageNames
open Compose Compose.Expressions PackageBindings

/-- The procedure token keeps its usual imported meaning. Only the
package signature reader tries the alternative keyword after failure. -/
def procedureOrEntry (take : Source → Nat → ShellToken → Nat) (text : Source) (position : Nat) : Nat :=
  let next := take text position (.word "procedure")
  if next = 0 then packageWord text position "entry" else next

def entryAt (text : Source) (position : Nat) : Bool :=
  decide (position ≤ text.length + 1) && decide (packageWord text position "entry" ≠ 0)

def barrierName (text : Source) (position : Nat) : NameSpan :=
  let first := if position > text.length + 1 then 0 else skipAt text (packageWord text position "when")
  ⟨first, nameAfter text first⟩

def afterBarrier (text : Source) (position : Nat) (item : Routine) (completing : Bool) : Nat :=
  if completing && entryAt text item.bodyFirst then (barrierName text position).after else position

/-- The final checks inspect both original introducers. In particular
a procedure declaration cannot disguise an entry body or vice versa. -/
def entryFree (text : Source) (info : Metadata) : Bool :=
  (List.range info.routines.length).all fun i =>
    !entryAt text (info.routineAt (i + 1)).specFirst && !entryAt text (info.routineAt (i + 1)).bodyFirst

theorem procedureOrEntry_bound (text : Source) (position : Nat) :
    ValidCursor text (procedureOrEntry tokenAfter text position) := by
  dsimp only [procedureOrEntry]
  split
  · dsimp only [packageWord]
    split
    · exact model_name_valid text _
    · exact Nat.zero_le _
  · exact fixedAfter_result_bound text position "procedure" true (by decide)

theorem afterBarrier_bound (text : Source) (position : Nat) (item : Routine) (completing : Bool)
    (bounded : ValidCursor text position) : ValidCursor text (afterBarrier text position item completing) := by
  unfold afterBarrier
  split
  · exact model_name_valid text _
  · exact bounded

theorem entryFree_at {text : Source} {info : Metadata} (free : entryFree text info = true)
    (i : Nat) (lo : 1 ≤ i) (hi : i ≤ info.routines.length) :
    entryAt text (info.routineAt i).specFirst = false ∧ entryAt text (info.routineAt i).bodyFirst = false := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt lo)
  have absent := List.all_eq_true.mp free j (List.mem_range.mpr hi)
  simpa only [Bool.and_eq_true, Bool.not_eq_true'] using absent

end Silver.ApplicationPackageNames
