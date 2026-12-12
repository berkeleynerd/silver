module

public import Silver.ProtectedSpecification
public import Silver.ApplicationPackageSignatureSpecificationTypes

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose Compose.Expressions PackageBindings ApplicationPackageNames ApplicationPackageDeclarations
open ApplicationPackageFrames

set_option backward.dsimp.instances true

namespace MemberTypes
open SignatureSpecificationTypes

private theorem start_typed {text : Source} (valid : ValidText text) (outer : ParserState)
    (framed : ReaderFrame text outer) (info : Metadata) (typed : info.Typed) :
    StartTyped (signatureStart protectedSignatureCalls text outer info false) := by
  let original := skipAt text outer.position
  let functionEnd := tokenAfter text outer.position (.word "function")
  let procedureEnd := tokenAfter text outer.position (.word "procedure")
  let first := skipAt text (if functionEnd ≠ 0 then functionEnd else procedureEnd)
  let last := nameAfter text first
  have originalBound : original ≤ maxSourceLength + 1 :=
    Nat.le_trans (model_skip_valid text outer.position framed.cursor) (Nat.add_le_add_right valid.2 1)
  change StartTyped (if original = 0 ∨ (functionEnd = 0 ∧ procedureEnd = 0) ∨ first = 0 ∨ last ≤ first then _ else _)
  split
  · exact typed
  · rename_i accepted
    have span : ValidName text first last := by
      simp only [not_or] at accepted
      exact ⟨Nat.pos_of_ne_zero accepted.2.2.1, Nat.lt_of_not_ge accepted.2.2.2, model_name_valid text first⟩
    have named := MetadataTypes.span valid (⟨first,last⟩ : NameSpan) span
    change StartTyped (if decide (info.routines.length = maxRoutines) ||
        !protectedSignatureCalls.fresh text info ⟨first,last⟩ then .returned (rejectedSignature info)
      else startSignatureBody protectedSignatureCalls text outer info first last (info.routines.length + 1)
        {kind := if functionEnd ≠ 0 then .function else .procedure, specName := ⟨first,last⟩, specFirst := original} 0)
    by_cases allowed : (decide (info.routines.length = maxRoutines) ||
        !protectedSignatureCalls.fresh text info ⟨first,last⟩) = true
    · rw [ite_eq_left allowed]
      exact typed
    · rw [ite_eq_right allowed]
      have room : info.routines.length < maxRoutines := by
        have capacity := typed.2.2.2.2.2.1
        have distinct : info.routines.length ≠ maxRoutines :=
          fun same => allowed (by simp only [same, decide_true, Bool.true_or])
        omega
      have itemTyped : PackageBindings.Routine.Typed
          {kind := if functionEnd ≠ 0 then .function else .procedure, specName := ⟨first,last⟩,
            specFirst := original} := by
        simp [PackageBindings.Routine.Typed, NameSpan.Typed, named.1, named.2, originalBound,
          Integer.Interval.empty_bounded, emptyStateSet]
      exact enter_body text outer info typed first last _ _ itemTyped room

private theorem framed_if {text : Source} (condition : Prop)
    [Decidable condition] {yes no : SignatureStart}
    (whenTrue : SignatureStartFramed text yes) (whenFalse : SignatureStartFramed text no) :
    SignatureStartFramed text (if condition then yes else no) := by
  split <;> assumption

private theorem start_framed {text : Source} (outer : ParserState) (framed : ReaderFrame text outer)
    (info : PackageBindings.Metadata) (completing : Bool) :
    SignatureStartFramed text (signatureStart protectedSignatureCalls text outer info completing) := by
  let original := skipAt text outer.position
  let functionEnd := tokenAfter text outer.position (.word "function")
  let procedureEnd := tokenAfter text outer.position (.word "procedure")
  let first := skipAt text (if functionEnd ≠ 0 then functionEnd else procedureEnd)
  let last := nameAfter text first
  change SignatureStartFramed text (if original = 0 ∨ (functionEnd = 0 ∧ procedureEnd = 0) ∨ first = 0 ∨ last ≤ first then _ else _)
  split
  · trivial
  · rename_i accepted
    have span : ValidName text first last := by
      simp only [not_or] at accepted
      exact ⟨Nat.pos_of_ne_zero accepted.2.2.1, Nat.lt_of_not_ge accepted.2.2.2, model_name_valid text first⟩
    repeat' first
      | exact True.intro
      | exact signature_body_framed framed _ _ _ _ _ _ span
      | apply framed_if

private theorem finish_eq (text : Source) (outer : ParserState) (state : SignatureState) :
    finishSignature protectedSignatureCalls text outer false state =
      finishSignature modelSignatureCalls text outer false state := rfl

end MemberTypes

/-- Protected signature freshness changes only the entry scope. The complete
reader preserves native metadata types, including partially appended formals
on rejection, over the original parameter domain. -/
theorem readMemberSignature_typed {text : Source} (valid : ValidText text)
    (outer : ParserState) (framed : ReaderFrame text outer) (info : Metadata) (typed : info.Typed) :
    (readMemberSignature text outer info).info.Typed := by
  have started := MemberTypes.start_typed valid outer framed info typed
  have startFrame := MemberTypes.start_framed outer framed info false
  unfold readMemberSignature
  cases chosen : signatureStart protectedSignatureCalls text outer info false with
  | returned result =>
    rw [chosen] at started
    exact started
  | ready state =>
    rw [chosen] at started startFrame
    dsimp only
    rw [MemberTypes.finish_eq]
    exact SignatureSpecificationTypes.finish valid outer state started startFrame
  | loop state =>
    dsimp only
    rw [chosen] at started startFrame
    have ended := SignatureSpecificationTypes.loop valid (runSignatureLoop_exec text false state) started startFrame
    cases returned : runSignatureLoop text false state with
    | returned result =>
      rw [returned] at ended
      exact ended.1
    | ready finalState =>
      rw [returned] at ended
      dsimp only
      rw [MemberTypes.finish_eq]
      exact SignatureSpecificationTypes.finish valid outer finalState ended.1 ended.2

end Silver.Packages.ProtectedObjects.Specification
