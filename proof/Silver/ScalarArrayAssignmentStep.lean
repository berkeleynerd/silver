module

public import Silver.ScalarArrayAssignmentReading
public import Silver.ScalarCallMixedStatements

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ArrayWriteNative
open Compose Predicate ApplicationPackages PackageBindings

def arrayArms (i : Input) (r : Readers i.text) (remaining : BasicKind → Basic.Outcome) : BasicKind → Basic.Outcome
  | .arrayAssignment => .ordinary (integerRun i r)
  | .booleanArrayAssignment => .ordinary (booleanRun i r)
  | kind => remaining kind

noncomputable def dispatch {file : OriginalFile} (s : Sources file) (ctx : Predicate.Native.Context)
    (catalog : Visibility.Catalog) (before : ApplicationScan) (scalar : Assignments.Native.Readers file.prefixBytes)
    (remaining : BasicKind → Basic.Outcome) : ApplicationScan :=
  Basic.dispatchBody ctx catalog scalar before (arrayArms (inputAt file ctx.model catalog before) s.readers remaining)

theorem dispatch_selected {file : OriginalFile} (s : Sources file) (ctx : Predicate.Native.Context)
    (catalog before scalar remaining) (boolean : Bool) (present : before.scan.position ≠ 0)
    (selected : Basic.kind file.prefixBytes ctx.model before.scan = if boolean then .booleanArrayAssignment else .arrayAssignment) :
    dispatch s ctx catalog before scalar remaining =
      Basic.finish file.prefixBytes before (run boolean (inputAt file ctx.model catalog before) s.readers) := by
  cases boolean <;> simp [dispatch, Basic.dispatchBody, present, Basic.selected_kind, selected, arrayArms, run]

private theorem finish_positive {text before raw}
    (accepted : (Basic.finish text before raw).scan.position ≠ 0) :
    raw.scan.position ≠ 0 ∧ before.scan.position < (bodyToken text raw.scan (.symbol ";")).position := by
  unfold Basic.finish at accepted
  dsimp only at accepted
  split at accepted
  · exact False.elim (accepted rfl)
  · rename_i reached
    have advanced := Nat.lt_of_not_ge reached
    exact ⟨fixedAfter_nonzero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advanced)), advanced⟩

/-- A selected, successful native Basic_Body call yields the statement's
source reading, its checked operands and the same semicolon-terminated scan. -/
theorem original_step {file : OriginalFile} (s : Sources file) (ctx : Predicate.Native.Context)
    {catalog before scalar remaining} (boolean : Bool)
    (flow : s.model [] ctx.model = ctx.model.flow)
    (started : file.first ≤ before.scan.position) (bounded : before.scan.position ≤ file.prefixBytes.length + 1)
    (compatible : ScalarMetadata.OverlayCompatible ctx.model.scalarNames ctx.model.declarationCount before.scan.facts)
    (within : before.scan.facts.path.Bounded) (arrays : ctx.model.ArraysReady file.prefixBytes)
    (selected : Basic.kind file.prefixBytes ctx.model before.scan = if boolean then .booleanArrayAssignment else .arrayAssignment)
    (accepted : (dispatch s ctx catalog before scalar remaining).scan.position ≠ 0) :
    ∃ r : ArrayWrite.Reading,
      ArrayWrite.At file ctx.model catalog (s.bodies catalog) (s.lengths [] ctx.model) before.scan r ∧
      Statements.StepAt file ctx.model catalog (s.bodies catalog) (s.lengths [] ctx.model) before
        (.arrayAssignment r.payload) (dispatch s ctx catalog before scalar remaining) := by
  have present : before.scan.position ≠ 0 := by
    intro zero
    apply accepted
    simp only [dispatch, Basic.dispatchBody, zero, ↓reduceIte]
    rfl
  have same := dispatch_selected s ctx catalog before scalar remaining boolean present selected
  rw [same] at accepted ⊢
  obtain ⟨body, advanced⟩ := finish_positive accepted
  obtain ⟨r, source, kind, value, result⟩ := original_reading s boolean flow started bounded compatible within body
  rw [result] at advanced ⊢
  exact ⟨r, source, .arrayAssignment present (selected.trans kind.symm) source arrays value advanced⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ArrayWriteNative
