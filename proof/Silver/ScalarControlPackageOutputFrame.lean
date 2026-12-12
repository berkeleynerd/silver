module

public import Silver.ScalarControlPackageEntry
public import Silver.ApplicationPackageCompletionOutputDomains
public import Silver.ApplicationPackageFormalLocalScope

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Predicate Compose Packages PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageFrames ApplicationPackageFormalStorage ApplicationPackageObjectRows
open ApplicationPackageRoutineClosedFrames ApplicationPackageFrameLayout ExpressionFunctions ExpressionFunctions.PackageNative

/-- Reached representation and source fields before the completion's final
Valid_State guard. Neither output initialization nor statement checking is
assumed, and the scalar slots may contain earlier header names appended last. -/
structure FrameFields (file : OriginalFile) (info : Metadata) (state : ParserState) : Prop where
  storage : ApplicationPackageCompletion.OutputFrame state
  closed : Closed state
  first : file.first ≤ state.position
  fields : ScalarStateFields info.states state.scalarNames
  earlier : ∀ row ∈ info.states, row.name.first < state.position

theorem FrameFields.at_position {file info state} (prior : FrameFields file info state) (position : Nat)
    (advance : state.position ≤ position) : FrameFields file info {state with position} := by
  have t := prior.storage.typed
  have typed : StateType {state with position} := ⟨t.context, t.capacity, t.namesCount, t.names, t.scalarCount,
    t.scalars, t.subtypeCount, t.subtypes, t.booleanCount, t.firstParameter, t.firstProcedureParameter⟩
  have imports := prior.storage.imported
  exact ⟨⟨typed, ⟨imports.functions, imports.procedures, imports.arrays⟩⟩, ⟨⟨prior.closed.dynamicFirst, prior.closed.names, prior.closed.arrayNames⟩, prior.closed.pure⟩,
    Nat.le_trans prior.first advance, prior.fields, fun item member => Nat.lt_of_lt_of_le (prior.earlier item member) advance⟩

theorem FrameFields.checked {file h s} (prior : FrameFields file h.signature.info s.frame)
    (valid : stateValid file.prefixBytes s.frame = true) (metadata : h.signature.info.Typed)
    (declarations : OrdinaryState.StateNames file.prefixBytes h.signature.info.states)
    (bounds : ∀ item ∈ h.signature.info.states, item.declaredBounds.isEmpty = false) : Frame file h s := by
  have native := (prior.storage.checked valid).native
  exact ⟨native.base, native.ready, prior.closed, prior.first, prior.fields, prior.earlier, declarations, metadata, bounds⟩

private theorem output_position {c text catalog formal s out} (read : outputState c text catalog formal s = some out) :
    out.frame = {s.frame with position := out.frame.position} ∧ s.frame.position ≤ out.frame.position := by
  dsimp only [outputState] at read
  split at read
  · cases read; exact ⟨rfl, Nat.le_refl _⟩
  · split at read
    · contradiction
    · split at read
      · contradiction
      · split at read
        · contradiction
        · rename_i advance
          cases read
          exact ⟨rfl, Nat.le_of_lt (Nat.lt_of_not_ge advance)⟩

private theorem output_positions (c : OrdinaryCalls) (text : Source) (catalog : Visibility.Catalog) (info : Metadata)
    (indices : List Nat) (s out : InitializationFrame)
    (read : indices.foldlM (fun next i => outputState c text catalog (info.parameterAt i) next) s = some out) :
    out.frame = {s.frame with position := out.frame.position} ∧ s.frame.position ≤ out.frame.position := by
  induction indices generalizing s with
  | nil =>
    cases read
    exact ⟨rfl, Nat.le_refl _⟩
  | cons head rest ih =>
    obtain ⟨next, first, tail⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨fields, moved⟩ := output_position first
    obtain ⟨lastFields, later⟩ := ih next tail
    exact ⟨lastFields.trans (congrArg (fun q : ParserState => {q with position := out.frame.position}) fields), Nat.le_trans moved later⟩

/-- Read every output RHS against the preappend fields, then install the whole
output slice. The existing native append proof supplies representation bounds.
Only state-row identities and earlier byte positions cross the append. -/
theorem install_outputs {file : OriginalFile} {h : PackageHeader} {s out : InitializationFrame}
    (reader : BooleanElaboration.Native.Reader) (base : CompletionCalls) {c : OrdinaryCalls}
    (primitives : c.primitives = declarationReaders reader base)
    (prior : FrameFields file h.signature.info s.frame) (metadata : h.signature.info.Typed)
    (apart : ∀ formal ∈ chosen true h.signature.info (formalIndices h.item), ∀ state ∈ h.signature.info.states,
      formal.bodyName.first ≠ state.name.first)
    (read : installOutputs c file.prefixBytes h h.catalog s = some out) : FrameFields file h.signature.info out.frame := by
  unfold installOutputs at read
  split at read
  · cases read
    exact prior
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at read
    obtain ⟨rhs, evaluated, last, stored, result⟩ := read
    cases result
    obtain ⟨unchanged, advanced⟩ := output_positions c file.prefixBytes h.catalog h.signature.info (formalIndices h.item) s rhs evaluated
    have prepared := prior.at_position rhs.frame.position advanced
    rw [← unchanged] at prepared
    rw [primitives] at stored
    have representation := ApplicationPackageCompletion.append_outputs_frame reader base file.prefixBytes h.signature.info
      (ApplicationPackageRoutineFrame.parameterBounds_of_typed metadata) _ _ _ prepared.storage stored
    have rows := outputs_stored (calls := declarationReaders reader base) rfl file.prefixBytes h.signature.info _ stored
    have closed := (appendOutputs_retains (calls := declarationReaders reader base) rfl stored).closed prepared.closed
    exact ⟨representation, closed, rows.position ▸ prepared.first, rows.state_fields prepared.fields apart,
      fun state member => rows.position ▸ prepared.earlier state member⟩

/-- The header's source window and the existing declaration history separate
every appended output formal from every state row. This witness applies to
zero-formal procedures and to procedures that declare locals before outputs. -/
theorem body_frame {file : OriginalFile} {specText globals info constants} {locals ready : InitializationFrame}
    (reader : BooleanElaboration.Native.Reader) (base : CompletionCalls) {c : OrdinaryCalls}
    (primitives : c.primitives = declarationReaders reader base) (valid : Expressions.ValidText file.prefixBytes)
    (history : ApplicationPackageRoutineSources.RoutineFrameFacts specText constants file.prefixBytes globals info)
    (signed : (readSignature file.prefixBytes globals info true).header.position ≠ 0)
    (prior : FrameFields file (packageHeader file.prefixBytes globals info).signature.info locals.frame)
    (begins : fixedAfter file.prefixBytes locals.frame.position "begin" true ≠ 0)
    (outputs : let h := packageHeader file.prefixBytes globals info
      installOutputs c file.prefixBytes h h.catalog (begun c file.prefixBytes locals) = some ready)
    (checked : c.primitives.validState file.prefixBytes ready.frame = true) :
    Frame file (packageHeader file.prefixBytes globals info) ready := by
  let h := packageHeader file.prefixBytes globals info
  have entered : FrameFields file h.signature.info (begun c file.prefixBytes locals).frame := by
    change FrameFields file h.signature.info {locals.frame with position := c.primitives.takeToken file.prefixBytes locals.frame.position (.word "begin")}
    rw [primitives]
    exact prior.at_position _ (Nat.le_of_lt (fixed_window (by decide) begins).1)
  have order := readSignature_completed_order file.prefixBytes globals info signed
  have window : HeaderWindow globals.position h.signature.header.position ((formalIndices h.item).map h.signature.info.parameterAt) :=
    HeaderWindow.of_offsets order.progress order.formals.span order.formals.before
  have states : h.signature.info.states = info.states := readSignature_states file.prefixBytes globals info true
  have typed : h.signature.info.Typed := readSignature_completion_typed valid globals history.framed info history.typed
  have apart : ∀ formal ∈ chosen true h.signature.info (formalIndices h.item), ∀ state ∈ h.signature.info.states,
      formal.bodyName.first ≠ state.name.first := by
    intro formal member state declared
    have first := (window.entries formal ((chosen_sublist true h.signature.info _).subset member)).1
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (history.initial.statesBefore state (states ▸ declared)) first)
  have after := install_outputs reader base primitives entered typed apart outputs
  change Frame file h ready
  apply after.checked _ typed (OrdinaryState.StateNames.of_declarations (states ▸ history.declarations))
    (states ▸ history.bounds)
  rw [primitives] at checked
  exact checked

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
