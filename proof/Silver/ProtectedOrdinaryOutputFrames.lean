module

public import Silver.ProtectedActionPreludeFrames

@[expose] public section

namespace Silver.Packages.ProtectedObjects.OrdinarySource
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageFrames ApplicationPackageFormalStorage
open ApplicationPackageFrameLayout ApplicationPackageRoutineClosedFrames ApplicationPackageObjectRows
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

/-- Both accepted RHS branches change only the source cursor before the
output formals are appended. The getter branch retains the same frame facts. -/
theorem output_position {calls text catalog formal before after}
    (parsed : Completion.outputState calls text catalog formal before = some after) :
    after.frame = {before.frame with position := after.frame.position} ∧
      before.frame.position ≤ after.frame.position := by
  unfold Completion.outputState at parsed
  dsimp only at parsed
  split at parsed
  · cases parsed; exact ⟨rfl, Nat.le_refl _⟩
  · split at parsed
    · contradiction
    · split at parsed
      · contradiction
      · obtain ⟨value, _, rest⟩ := Option.bind_eq_some_iff.mp parsed
        split at rest
        · contradiction
        · rename_i progress
          cases rest
          exact ⟨rfl, Nat.le_of_lt (Nat.lt_of_not_ge progress)⟩

theorem output_positions {calls text catalog} {info : Metadata} (indices : List Nat) {before after}
    (parsed : indices.foldlM (fun state i => Completion.outputState calls text catalog
      (info.parameterAt i) state) before = some after) :
    after.frame = {before.frame with position := after.frame.position} ∧
      before.frame.position ≤ after.frame.position := by
  induction indices generalizing before with
  | nil => cases parsed; exact ⟨rfl, Nat.le_refl _⟩
  | cons head rest ih =>
    obtain ⟨next, first, tail⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨fields, moved⟩ := output_position first
    obtain ⟨lastFields, later⟩ := ih tail
    exact ⟨lastFields.trans (congrArg (fun q : ParserState => {q with position := after.frame.position}) fields),
      Nat.le_trans moved later⟩

/-- Current completion's output passes preserve the complete native frame
domain. No equality to the earlier scalar-only output reader is required. -/
theorem install_output_fields {file : OriginalFile} {h : PackageHeader} {before after : InitializationFrame}
    (reader : BooleanElaboration.Native.Reader) (base : CompletionCalls) {calls : Completion.Calls}
    (primitives : calls.ordinary.primitives = declarationReaders reader base)
    (prior : FrameFields file h.signature.info before.frame) (metadata : h.signature.info.Typed)
    (apart : ∀ formal ∈ chosen true h.signature.info (formalIndices h.item), ∀ state ∈ h.signature.info.states,
      formal.bodyName.first ≠ state.name.first)
    (parsed : Completion.installOutputs calls file.prefixBytes h h.catalog before = some after) :
    FrameFields file h.signature.info after.frame := by
  unfold Completion.installOutputs at parsed
  split at parsed
  · cases parsed; exact prior
  · obtain ⟨rhs, evaluated, rest⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨last, stored, result⟩ := Option.bind_eq_some_iff.mp rest
    cases result
    obtain ⟨unchanged, advanced⟩ := output_positions (info := h.signature.info) _ evaluated
    have prepared := prior.at_position rhs.frame.position advanced
    rw [← unchanged] at prepared
    rw [primitives] at stored
    have representation := ApplicationPackageCompletion.append_outputs_frame reader base file.prefixBytes h.signature.info
      (ApplicationPackageRoutineFrame.parameterBounds_of_typed metadata) _ _ _ prepared.storage stored
    have rows := outputs_stored (calls := declarationReaders reader base) rfl file.prefixBytes h.signature.info _ stored
    have closed := (appendOutputs_retains (calls := declarationReaders reader base) rfl stored).closed prepared.closed
    exact ⟨representation, closed, rows.position ▸ prepared.first, rows.state_fields prepared.fields apart,
      fun state member => rows.position ▸ prepared.earlier state member⟩

theorem reached_frame {file : OriginalFile} {length reader cells base h locals ready}
    (source : ActionSource.LocalFrames file h locals) (size : ValidText file.prefixBytes)
    (metadata : h.signature.info.Typed)
    (names : OrdinaryState.StateNames file.prefixBytes h.signature.info.states)
    (bounds : ∀ state ∈ h.signature.info.states, state.declaredBounds.isEmpty = false)
    (outputs : Completion.installOutputs (PackageReaders.completionCalls file length reader cells base)
      file.prefixBytes h h.catalog
        (begun (PackageReaders.completionCalls file length reader cells base).ordinary file.prefixBytes locals) = some ready)
    (checked : (PackageReaders.completionCalls file length reader cells base).ordinary.primitives.validState
      file.prefixBytes ready.frame = true) : Frame file h ready := by
  let calls := PackageReaders.completionCalls file length reader cells base
  have prior : FrameFields file h.signature.info locals.frame :=
    ⟨.of_reader size source.objects.reader, source.objects.closed, source.first,
      source.objects.fields, source.source.source.statesBefore⟩
  have entered : FrameFields file h.signature.info (begun calls.ordinary file.prefixBytes locals).frame :=
    prior.at_position _ (Nat.le_of_lt (fixed_window (by decide) source.begins).1)
  have after := install_output_fields reader calls.ordinary.primitives (calls := calls) rfl entered
    metadata source.source.distinctStates outputs
  exact after.checked checked metadata names bounds

end Silver.Packages.ProtectedObjects.OrdinarySource
