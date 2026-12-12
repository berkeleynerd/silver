module

public import Silver.ProtectedApplicationBasicMeaning

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ApplicationBasic
open Compose Predicate ApplicationPackages

theorem getter_bound (calls : Calls) (f : Frame) (value : ScalarExpression.Native.FullResult) :
    (getter.eval calls f value).scan.position ≤ f.text.bytes.length + 1 := by
  rw [getter_denotation]
  split
  · exact Nat.zero_le _
  split
  · exact Nat.zero_le _
  exact fixedAfter_result_bound _ _ ";" false (by decide)

theorem procedure_bound (calls : Calls) (f : Frame) (id : ScalarFunctions.Occurrence.Mixed.ProcedureCallNative.Identity)
    (after : Nat) : (procedure.eval calls f id after).scan.position ≤ f.text.bytes.length + 1 := by
  rw [procedure_denotation]
  split
  · exact Nat.zero_le _
  exact fixedAfter_result_bound _ _ ";" false (by decide)

/-- The closing token bounds both newly admitted branches, even when a
callback returns an arbitrary cursor. The fallback retains its own bound. -/
theorem cursor_bound (calls : Calls) (f : Frame)
    (basic : calls.basic.scan.position ≤ f.text.bytes.length + 1) :
    (implementation.eval calls f).scan.position ≤ f.text.bytes.length + 1 := by
  have path := trace calls f
  generalize implementation.eval calls f = result at path ⊢
  cases path with
  | fallback => exact basic
  | getter => exact getter_bound calls f _
  | procedure _ _ _ id after => exact procedure_bound calls f id after

end Silver.Packages.ProtectedObjects.ApplicationBasic
