module

public import Silver.ScalarOutputTextLoop

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeText
open Compose ScalarReadEffects

/-- An accepted operand records the cursor where the flat native scanner
called Value_At and the full result it used to advance that cursor. -/
structure Piece where
  position : Nat
  value : Atom

def piecesAt (text : Source) (elaborating : Bool) (read : Nat → Atom) (s : Scan) : List Piece :=
  let value := read s.position
  match choose text elaborating s.toExpressionState value.toValueResult with
  | .operand => [⟨s.position, value⟩]
  | _ => []

inductive Trace (text : Source) (elaborating : Bool) (read : Nat → Atom) : Scan → List Piece → Result → Prop
  | complete {s} : s.position ≠ 0 → s.complete = true → Trace text elaborating read s [] s.result
  | last {s} : s.position ≠ 0 → s.complete = false →
      (step text elaborating read s).position ≠ 0 → (step text elaborating read s).complete = true →
      Trace text elaborating read s (piecesAt text elaborating read s) (step text elaborating read s).result
  | next {s pieces answer} : s.position ≠ 0 → s.complete = false →
      (step text elaborating read s).position ≠ 0 → (step text elaborating read s).complete = false →
      text.length + 1 - (step text elaborating read s).position < text.length + 1 - s.position →
      Trace text elaborating read (step text elaborating read s) pieces answer →
      Trace text elaborating read s (piecesAt text elaborating read s ++ pieces) answer

theorem tail_trace (text : Source) (elaborating : Bool) (read : Nat → Atom) (s : Scan)
    {answer : Result} (found : tail text elaborating read s = answer) (positive : answer.after ≠ 0) :
    ∃ pieces, Trace text elaborating read s pieces answer := by
  rw [tail] at found
  split at found
  · cases found; exact False.elim (positive rfl)
  · rename_i before
    split at found
    · cases found; exact ⟨_, .complete before (by assumption)⟩
    · rename_i running
      dsimp only at found
      split at found
      · cases found; exact False.elim (positive rfl)
      · rename_i advanced
        split at found
        · cases found; exact ⟨_, .last before (Bool.eq_false_iff.mpr running) advanced (by assumption)⟩
        · rename_i notDone
          split at found
          · rename_i less
            obtain ⟨pieces, walked⟩ := tail_trace text elaborating read _ found positive
            exact ⟨_, .next before (Bool.eq_false_iff.mpr running) advanced (Bool.eq_false_iff.mpr notDone) less walked⟩
          · cases found; exact False.elim (positive rfl)
termination_by text.length + 1 - s.position

structure Accumulated where
  summary : LengthSummary
  reads : ReadEffect

def Scan.accumulated (s : Scan) : Accumulated := ⟨⟨s.minimumLength, s.staticLength, s.dynamicCount, s.emptyValue⟩, s.reads⟩
def Result.accumulated (r : Result) : Accumulated := ⟨⟨r.minimumLength, r.staticLength, r.dynamicCount, r.emptyValue⟩, r.reads⟩

def Accumulated.add (s : Accumulated) (piece : Piece) : Accumulated :=
  ⟨s.summary.add ⟨piece.value.minimumLength, piece.value.staticLength, if piece.value.dynamicSeen then 1 else 0,
    piece.value.emptyValue⟩, unionReads s.reads piece.value.reads⟩

theorem step_accumulated {text elaborating read s} (positive : (step text elaborating read s).position ≠ 0) :
    (step text elaborating read s).accumulated = (piecesAt text elaborating read s).foldl Accumulated.add s.accumulated := by
  dsimp only [step, piecesAt] at positive ⊢
  cases selected : choose text elaborating s.toExpressionState (read s.position).toValueResult with
  | invalid => simp only [selected, Action.update, invalidExpressionState, ne_self_iff_false] at positive
  | operand | unchanged | opened | join | closed | complete => rfl

/-- The full native mask and length fields fold over the operands in their
original order. Parentheses and delimiters do not inject an extra operand. -/
theorem Trace.accumulated {text elaborating read s pieces answer} (source : Trace text elaborating read s pieces answer) :
    answer.accumulated = pieces.foldl Accumulated.add s.accumulated := by
  induction source with
  | complete => rfl
  | last _ _ positive _ => exact step_accumulated positive
  | next _ _ positive _ _ _ ih => rw [List.foldl_append, ← step_accumulated positive]; exact ih

theorem Trace.selected {text elaborating read s pieces answer} (source : Trace text elaborating read s pieces answer) :
    ∀ piece ∈ pieces, piece.value = read piece.position := by
  have atStep (s : Scan) : ∀ piece ∈ piecesAt text elaborating read s, piece.value = read piece.position := by
    intro piece present
    dsimp only [piecesAt] at present
    split at present
    · cases List.mem_singleton.mp present; rfl
    · contradiction
  induction source with
  | complete => simp
  | last => exact atStep _
  | next _ _ _ _ _ _ ih =>
    intro piece hit
    rcases List.mem_append.mp hit with here | later
    · exact atStep _ _ here
    · exact ih _ later

end Silver.ScalarFunctions.Occurrence.Mixed.NativeText
