module

public import Silver.ApplicationPackageDeclarationsExecution
public import Silver.ComposeBounds

@[expose] public section

namespace Silver.ApplicationPackageDeclarations
open Compose Compose.Expressions ApplicationPackageNames ApplicationPackageFrames

set_option backward.dsimp.instances true

/-- Signature's suffix after selecting the routine row and result type. This
factorization changes no branch or metadata update in the original model. -/
def signatureAfterType (calls : SignatureCalls) (text : Source) (outer : ParserState)
    (completing : Bool) (state : SignatureState) (item : PackageBindings.Routine)
    (mark : PackageTypeResult) : SignatureResult :=
  if item.kind = .function ∧ mark.after = 0 then rejectedSignature state.info else
  if completing && decide (item.kind = .function) &&
      decide (item.resultKind ≠ mark.kind ∨ item.resultTypeIdentity ≠ mark.identity ∨ item.resultBounds ≠ mark.bounds) then
    rejectedSignature state.info
  else
  let item := if item.kind = .function then
      if completing then {item with bodyResultName := mark.name}
      else {item with resultKind := mark.kind, resultBounds := mark.bounds, resultTypeIdentity := mark.identity, specResultName := mark.name}
    else item
  let position := if item.kind = .function then mark.after else state.header.position
  let following := calls.take text (afterBarrier text position item completing)
    (if completing then .word "is" else .symbol ";")
  let header := {state.header with position := following}
  if decide (following ≤ outer.position) || !calls.stateValid text header then rejectedSignature state.info else
  let item := if completing then item else {item with specAfter := following}
  let info := if completing then {state.info with routines := state.info.routines.set (state.routineId - 1) item}
    else {state.info with routines := state.info.routines ++ [item]}
  ⟨info,header⟩

theorem finishSignature_afterType (calls : SignatureCalls) (text : Source) (outer : ParserState)
    (completing : Bool) (state : SignatureState) :
    finishSignature calls text outer completing state =
      if completing && decide (state.formalCount ≠ state.item.count) then rejectedSignature state.info else
      let item := if completing then state.item else {state.item with count := state.formalCount, formalFirst := state.formalStart}
      let mark := if item.kind = .function then
        calls.typeAt text state.header state.info (calls.take text state.header.position (.word "return")) else {}
      signatureAfterType calls text outer completing state item mark := rfl

namespace SignatureCursor

private def Start : SignatureStart → Prop
  | .returned result => result.header.position = 0
  | .ready _ | .loop _ => True

private def Step : SignatureStep → Prop
  | .returned result => result.header.position = 0
  | .ready _ | .next _ => True

private def Exit : SignatureExit → Prop
  | .returned result => result.header.position = 0
  | .ready _ => True

private theorem start (calls : SignatureCalls) (text : Source) (outer : ParserState)
    (info : PackageBindings.Metadata) (completing : Bool) :
    Start (signatureStart calls text outer info completing) := by
  dsimp only [signatureStart, startSignatureBody]
  repeat' first | rfl | trivial | split

private theorem finish_formal (calls : SignatureCalls) (text : Source) (before : Nat)
    (state : SignatureState) : Step (finishFormal calls text before state) := by
  dsimp only [finishFormal]
  repeat' first | rfl | trivial | split

private theorem store (calls : SignatureCalls) (text : Source) (completing : Bool) (before : Nat)
    (state : SignatureState) (first last slot : Nat) (mode : ProcedureBindings.Mode)
    (mark : PackageTypeResult) :
    Step (storeFormal calls text completing before state first last slot mode mark) := by
  dsimp only [storeFormal]
  split
  · rfl
  · split
    · assumption
    · exact finish_formal _ _ _ _

private theorem step (calls : SignatureCalls) (text : Source) (completing : Bool)
    (state : SignatureState) : Step (signatureStep calls text completing state) := by
  dsimp only [signatureStep, readFormalName, readFormalType]
  repeat' first | rfl | assumption | exact store _ _ _ _ _ _ _ _ _ _ | split

private theorem loop {calls text completing state result}
    (run : SignatureLoop calls text completing state result) : Exit result := by
  induction run with
  | @returned state _ parsed =>
    have property := step calls text completing state
    rwa [parsed] at property
  | ready => trivial
  | next _ _ ih => exact ih

private theorem result_if {text : Source} (condition : Prop) [Decidable condition]
    (yes no : SignatureResult) (left : ValidCursor text yes.header.position)
    (right : ValidCursor text no.header.position) :
    ValidCursor text (if condition then yes else no).header.position := by
  split <;> assumption

private theorem after_type (text : Source) (outer : ParserState) (completing : Bool)
    (state : SignatureState) (item : PackageBindings.Routine) (mark : PackageTypeResult) :
    ValidCursor text (signatureAfterType modelSignatureCalls text outer completing state item mark).header.position := by
  dsimp only [signatureAfterType]
  apply result_if
  · exact Nat.zero_le _
  · apply result_if
    · exact Nat.zero_le _
    · apply result_if
      · exact Nat.zero_le _
      · cases completing
        · exact fixedAfter_result_bound text _ ";" false (by decide)
        · exact fixedAfter_result_bound text _ "is" true (by decide)

private theorem finish (text : Source) (outer : ParserState) (completing : Bool)
    (state : SignatureState) :
    ValidCursor text (finishSignature modelSignatureCalls text outer completing state).header.position := by
  rw [finishSignature_afterType]
  apply result_if
  · exact Nat.zero_le _
  · exact after_type text outer completing state _ _

/-- Signature-entry name scope may vary without affecting the final token or
the zero cursor returned by a failed header. -/
theorem scoped_header {fresh text outer info completing result}
    (execution : SignatureExec {modelSignatureCalls with fresh} text outer info completing result) :
    ValidCursor text result.header.position := by
  let calls := {modelSignatureCalls with fresh}
  have started := start calls text outer info completing
  change SignatureExec calls text outer info completing result at execution
  unfold SignatureExec at execution
  cases entry : signatureStart calls text outer info completing with
  | returned failed =>
    simp only [entry] at started execution
    subst result
    change failed.header.position = 0 at started
    change failed.header.position ≤ text.length + 1
    rw [started]
    exact Nat.zero_le _
  | ready state =>
    simp only [entry] at execution
    subst result
    exact finish text outer completing state
  | loop state =>
    simp only [entry] at execution
    obtain ⟨exit, ran, eq⟩ := execution
    have ended := loop ran
    cases exit with
    | returned failed =>
      subst result
      change failed.header.position = 0 at ended
      change failed.header.position ≤ text.length + 1
      rw [ended]
      exact Nat.zero_le _
    | ready last =>
      subst result
      exact finish text outer completing last

end SignatureCursor

/-- Every Signature result has a native source cursor, including partial-write
failures. The bound follows from its original failure and final-token branches;
no input-frame or metadata-validity premise is required. -/
theorem readSignature_header_cursor (text : Source) (outer : ParserState)
    (info : PackageBindings.Metadata) (completing : Bool) :
    ValidCursor text (readSignature text outer info completing).header.position :=
  SignatureCursor.scoped_header (readSignature_exec text outer info completing)

end Silver.ApplicationPackageDeclarations
