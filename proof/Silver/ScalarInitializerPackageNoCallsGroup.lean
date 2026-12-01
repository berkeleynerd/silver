module

public import Silver.ScalarInitializerPackageNoCallsExpression
public import Silver.ScalarOutputGroupSource

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageNoCalls
open ScalarExpression ScalarExpression.Native ScalarExpression.Native.OutputReader ScalarExpression.Precedence

/-- All calls from the group carry the same incoming frame. The loop behind
Read_Closed_Groups returns its Group_Tail_Model result in full. -/
def groupCallbacks {F : Type} (primary : F → Source → Nat → FullResult) : GroupSource.Calls F where
  close := fullCloseResult
  openings text p := if bound : p ≤ text.length + 1 then openings text p 0 bound else ⟨0, 0⟩
  integer f text := expression text (primary f text)
  tail f text value level := tail text level
    (if level = .multiplying then factor text (primary f text) else term text (primary f text)) value
  step f text := OutputReader.groupStep text (factor text (primary f text)) (term text (primary f text))
  tailModel f text value n := groupTail text (factor text (primary f text)) (term text (primary f text)) n value
  closedGroups f text value n := groupTail text (factor text (primary f text)) (term text (primary f text)) n value

theorem group_step_source {F : Type} (primary : F → Source → Nat → FullResult)
    (f : F) (text : Source) (s : GroupSource.State) :
    GroupSource.stepBody.eval (groupCallbacks primary) f text s =
      OutputReader.groupStep text (factor text (primary f text)) (term text (primary f text))
        (s.result .value) s.hasOuter :=
  GroupSource.step_model _ _ _ _ _ _ rfl (fun _ _ => rfl)

theorem group_tail_source {F : Type} (primary : F → Source → Nat → FullResult)
    (f : F) (text : Source) (s : GroupSource.State) :
    GroupSource.tailBody.eval (groupCallbacks primary) f text s =
      groupTail text (factor text (primary f text)) (term text (primary f text)) s.additional (s.result .value) :=
  GroupSource.tail_model _ _ _ _ _ _ (fun _ => rfl) (fun _ _ _ => rfl)

/-- At each original Read_Group, Read_Integer_Expression starts at the
physical opening-run cursor with Allow_Sign = True. The closing operator
tails call the same nonlocal primary, including its Read_Atom branch. -/
theorem group_source (user array) {text : Source} (valid : ValidText text)
    {names : ScalarExpression.Environment} (table : ValidEnvironment text names) {first after : Nat}
    (mask : PackageBindings.validName ⟨1, text⟩ ⟨first, after⟩ = true)
    (s : GroupSource.State) (bound : s.position ≤ text.length + 1) :
    GroupSource.groupBody.eval (groupCallbacks (fun (f : AtomSource.Frame) t =>
      readPrimaryAt user array t f.names f.maskFirst f.maskAfter)) (frame names first after) text s =
      readGroup text names first after s.position bound := by
  let primary := readPrimaryAt user array text names first after
  have physical := GroupSource.group_model
    (groupCallbacks (fun (f : AtomSource.Frame) t => readPrimaryAt user array t f.names f.maskFirst f.maskAfter))
    (frame names first after) text s (factor text primary) (term text primary) bound
    (dite_eq_left bound) (fun _ _ => rfl)
  rw [physical, readGroup_value]
  change group text (factor text primary) (term text primary) (fun q => expression text primary q true) s.position bound = _
  apply of_fields
  · apply group_summary (scalarLeafCalls text names first after) () names (ranges names)
    · exact fun q within => congrArg FullResult.toResult (readPrimaryAt_value user array valid table within mask)
    · have inside := (openings_bounds text s.position 0 bound).2.1
      have observed := congrArg FullResult.toResult (readInteger_value user array valid table inside mask true)
      change (expression text primary _ true).toResult = summarize names _ at observed
      exact observed.trans (scalar_summary names _)
  · have empty := readPrimaryAt_reads user array text names first after
    exact group_reads (factor_reads empty) (term_reads empty) (fun q => expression_reads empty q true) _ bound

end Silver.ScalarFunctions.Initializers.PackageNoCalls
