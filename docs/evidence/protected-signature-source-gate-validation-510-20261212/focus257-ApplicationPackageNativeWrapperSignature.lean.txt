module

public import Silver.ApplicationPackageSourceBridge

@[expose] public section

namespace Silver.ApplicationPackageSourceBridge.InterpretedSource
open Compose Compose.Expressions ApplicationPackageDeclarations ApplicationPackageNames

variable {specification implementation scalarSpec packageSpec : List String}
variable (source : InterpretedSource specification implementation scalarSpec packageSpec)
set_option backward.dsimp.instances true

private def signatureBase : SignatureCalls :=
  source.completion.objects.names.signatureValidity modelSignatureCalls

private def signatureWithAppend : SignatureCalls :=
  {source.signatureBase with append := source.completion.routine.appendFormal}

private theorem signatureWithAppend_calls (assertions : SignatureNative.Calls)
    (procedures : ApplicationPackageProcedure.ProcedureCalls) :
    SignatureNative.rawCalls
      (SignatureNative.Current.selected
        {assertions with base := source.completion.objects.names.signatureValidity modelSignatureCalls}
        (SignatureNative.Current.freshName source.completion.objects.names.header.names) false)
      {procedures with appendFormal := source.completion.routine.appendFormal} =
      source.signatureWithAppend := by
  simp only [SignatureNative.rawCalls, SignatureNative.Current.selected,
    signatureWithAppend, signatureBase, NameLibraries.signatureValidity,
    NameLibraries.signature, SignatureNative.Current.freshName_false]

/-- The stored formal name has already passed Valid_Name. Changing the
header's position before Append preserves its native table component types.
The in/out operation uses the routine library's actual inactive backing cells. -/
private theorem store_formal (text : Source) (valid : ValidText text) (completing : Bool)
    (before : Nat) (state : SignatureState) (framed : ReaderFrame text state.header)
    (first last slot : Nat) (span : ValidName text first last) (mode : ProcedureBindings.Mode) (mark : PackageTypeResult) :
    storeFormal source.signatureWithAppend text completing before state first last slot mode mark =
      storeFormal source.signatureBase text completing before state first last slot mode mark := by
  let frame := {state.header with position := mark.after}
  have imported := framed.imported_types valid
  have domain : ApplicationPackageRoutineFrame.AppendFrame frame :=
    ⟨framed.typed.scalarCount, framed.typed.booleanCount,
      ⟨imported.functions, imported.procedures, imported.arrays⟩⟩
  have appended : source.signatureWithAppend.append frame ⟨first,last⟩ mark mode =
      source.signatureBase.append frame ⟨first,last⟩ mark mode :=
    source.completion.routine.append_meaning frame domain ⟨first,last⟩ mark mode span.1 span.2.1
  unfold storeFormal
  rw [appended] <;> rfl

private theorem formal_type (text : Source) (valid : ValidText text) (completing : Bool)
    (before : Nat) (state : SignatureState) (framed : ReaderFrame text state.header)
    (first last slot : Nat) (span : ValidName text first last) :
    readFormalType source.signatureWithAppend text completing before state first last slot =
      readFormalType source.signatureBase text completing before state first last slot := by
  unfold readFormalType
  simp only [source.store_formal text valid completing before state framed first last slot span] <;> rfl

private theorem formal_name (text : Source) (valid : ValidText text) (completing : Bool)
    (before : Nat) (state : SignatureState) (framed : ReaderFrame text state.header)
    (first last slot : Nat) (span : ValidName text first last) :
    readFormalName source.signatureWithAppend text completing before state first last slot =
      readFormalName source.signatureBase text completing before state first last slot := by
  let hidden := source.signatureBase.hideOuter text state.header state.info ⟨first,last⟩
  have reads : hidden = ApplicationPackageFrames.hideOuter text state.header state.info ⟨first,last⟩ :=
    source.completion.objects.names.hide_outer valid framed state.info ⟨first,last⟩ span
  have duplicates : duplicateFormal source.signatureWithAppend text completing state.info
      ⟨first,last⟩ state.formalStart state.formalCount =
    duplicateFormal source.signatureBase text completing state.info ⟨first,last⟩ state.formalStart state.formalCount := rfl
  unfold readFormalName
  rw [duplicates]
  split
  · rfl
  · change (if hidden.position = 0 then _ else _) = (if hidden.position = 0 then _ else _)
    split
    · rfl
    · rename_i present
      have framedHidden : ReaderFrame text hidden := by
        rw [reads] at present ⊢
        exact framed.hide_outer state.info ⟨first,last⟩ present
      exact source.formal_type text valid completing before {state with header := hidden} framedHidden first last slot span

private theorem formal_step {text : Source} (valid : ValidText text) (completing : Bool)
    (state : SignatureState) (framed : ReaderFrame text state.header) :
    signatureStep source.signatureWithAppend text completing state =
      signatureStep source.signatureBase text completing state := by
  let first := source.signatureBase.skip text state.header.position
  let last := source.signatureBase.nameAfter text first
  let name : PackageBindings.NameSpan := ⟨first,last⟩
  let shared := source.completion.objects.names.shared
  have checked : source.signatureBase.validName text name = PackageBindings.validName (metadataText text) name :=
    PackageBindings.Native.interpreted_validName shared.packages shared.packagePrimitives shared.packageEquations
      (metadataText text) name
  unfold signatureStep
  change (if !(source.signatureBase.validName text name) then _ else _) =
    (if !(source.signatureBase.validName text name) then _ else _)
  split
  · rfl
  · rename_i passed
    have named : source.signatureBase.validName text name = true := by
      cases found : source.signatureBase.validName text name
      · exact (passed (by simp only [found, Bool.not_false])).elim
      · rfl
    have span := (ApplicationPackageNames.Native.validName_domain (checked.symm.trans named)).2
    split
    · rfl
    · let slot := if completing then state.formalStart + state.formalCount else state.info.parameters.length + 1
      let formalStart := if !completing && decide (state.formalCount = 0) then slot else state.formalStart
      exact source.formal_name text valid completing state.header.position {state with formalStart}
        framed first last slot span

private theorem formal_loop {text : Source} (valid : ValidText text) {completing : Bool}
    {state : SignatureState} {exit : SignatureExit} (run : SignatureLoop source.signatureBase text completing state exit)
    (framed : ReaderFrame text state.header) :
    SignatureLoop source.signatureWithAppend text completing state exit := by
  induction run with
  | returned step => exact .returned ((source.formal_step valid completing _ framed).trans step)
  | ready step => exact .ready ((source.formal_step valid completing _ framed).trans step)
  | @next before _ _ step _ ih =>
    have same : signatureStep source.signatureBase text completing before =
        signatureStep modelSignatureCalls text completing before :=
      source.completion.objects.names.signature_step valid completing before framed
    have after := signature_step_framed completing before framed
    rw [← same, step] at after
    exact .next ((source.formal_step valid completing _ framed).trans step) (ih after)

/-- The complete two-output Signature execution with the native full-storage
Append implementation. This includes early failures after partially writing a
formal or metadata, for every permitted caller store and assertion dictionary. -/
theorem signature_with_append (assertions : SignatureNative.Calls) (procedures : ApplicationPackageProcedure.ProcedureCalls)
    (backing : Control.Backing) (prior : ApplicationNative.Locals) {text : Source} (valid : ValidText text)
    (outer : ParserState) (framed : ReaderFrame text outer) (info : PackageBindings.Metadata)
    (completing : Bool) (result : SignatureResult) :
    SignatureNative.Current.body.Exec
      (SignatureNative.Current.functions
        ({assertions with base := source.completion.objects.names.signatureValidity modelSignatureCalls} : SignatureNative.Calls)
        (SignatureNative.Current.freshName source.completion.objects.names.header.names))
      {procedures with appendFormal := source.completion.routine.appendFormal} backing
      (SignatureNative.Current.inputLocals prior text outer info completing false) (fun after => result = SignatureNative.projectResult after) ↔
      result = source.completion.signature.call text outer info completing := by
  let base := source.signatureBase
  let value := source.completion.signature.call text outer info completing
  have original : SignatureExec base text outer info completing value :=
    source.completion.signature.execution text valid outer framed info completing
  have full : SignatureExec source.signatureWithAppend text outer info completing value := by
    have unchanged : signatureStart source.signatureWithAppend text outer info completing =
        signatureStart base text outer info completing := rfl
    have finish (state : SignatureState) :
        finishSignature source.signatureWithAppend text outer completing state =
          finishSignature base text outer completing state := rfl
    let names := source.completion.objects.names
    have start := names.signature_start
      {modelSignatureCalls with stateValid := fun text frame =>
        ApplicationPackageFrames.Native.frameCalls names.shared names.validity _ .validState text frame}
      valid outer framed info completing
    change signatureStart base text outer info completing =
      signatureStart modelSignatureCalls text outer info completing at start
    have domain := signature_start_framed outer framed info completing
    unfold SignatureExec at original ⊢
    rw [unchanged]
    cases selected : signatureStart base text outer info completing with
    | returned failed => simpa only [selected] using original
    | ready finalState =>
      change value = finishSignature source.signatureWithAppend text outer completing finalState
      rw [finish finalState]
      simpa only [selected] using original
    | loop state =>
      rw [← start, selected] at domain
      rw [selected] at original
      obtain ⟨ending, run, observed⟩ := original
      refine ⟨ending, source.formal_loop valid run domain, ?_⟩
      cases ending with
      | returned failed => exact observed
      | ready finalState =>
        change value = finishSignature source.signatureWithAppend text outer completing finalState
        rw [finish finalState]
        exact observed
  rw [SignatureNative.Current.exec_iff]
  rw [source.signatureWithAppend_calls assertions procedures]
  constructor
  · exact fun run => run.unique full
  · intro same
    exact same ▸ full

end Silver.ApplicationPackageSourceBridge.InterpretedSource
