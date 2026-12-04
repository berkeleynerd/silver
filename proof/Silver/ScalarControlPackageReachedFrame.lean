module

public import Silver.ScalarControlPackageLocalObject
public import Silver.ScalarControlPackageHistory

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackageDeclarations
open ApplicationPackageRoutineSources ApplicationPackageRoutineClosedFrames ApplicationPackageBodies
open ApplicationPackageFormalStorage ApplicationPackageObjectRows ApplicationPackageFrameLayout
open ExpressionFunctions ExpressionFunctions.PackageNative Initializers

private theorem locals_fields {file : OriginalFile} {length reader cells base h catalog state last}
    (size : ValidText file.prefixBytes)
    (walk : LocalsAt (ordinaryCalls file length reader cells base) file.prefixBytes h catalog state last)
    (before : ObjectFields file.prefixBytes h.signature.info state.frame) (first : file.first ≤ state.frame.position)
    (earlier : ∀ row ∈ h.signature.info.states, row.name.first < state.frame.position) :
    ObjectFields file.prefixBytes h.signature.info last.frame ∧ file.first ≤ last.frame.position ∧
      (∀ row ∈ h.signature.info.states, row.name.first < last.frame.position) ∧
      fixedAfter file.prefixBytes last.frame.position "begin" true ≠ 0 := by
  induction walk with
  | done state opening => exact ⟨before, first, earlier, opening⟩
  | step state last _ _ advances _ ih =>
    have present := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advances)
    exact ih (local_object_domain size before earlier present)
      (Nat.le_trans first (Nat.le_of_lt advances)) (fun row member => Nat.lt_trans (earlier row member) advances)

/-- The original local rows retain their full reader domain before the
output initializers evaluate in that frame. -/
theorem local_fields {file : OriginalFile} {specText constants info globals length reader cells base locals}
    (size : ValidText file.prefixBytes) (history : RoutineFrameFacts specText constants file.prefixBytes globals info)
    (started : file.first ≤ globals.position)
    (signed : (readSignature file.prefixBytes globals info true).header.position ≠ 0)
    (present : (packageHeader file.prefixBytes globals info).frame.position ≠ 0)
    (decls : let h := packageHeader file.prefixBytes globals info
      enteredLocals (ordinaryCalls file length reader cells base) file.prefixBytes h h.catalog {frame := h.frame} = some locals) :
    let h := packageHeader file.prefixBytes globals info
    ObjectFields file.prefixBytes h.signature.info locals.frame ∧ file.first ≤ locals.frame.position ∧
      (∀ row ∈ h.signature.info.states, row.name.first < locals.frame.position) ∧
      fixedAfter file.prefixBytes locals.frame.position "begin" true ≠ 0 := by
  let h := packageHeader file.prefixBytes globals info
  have order := readSignature_completed_order file.prefixBytes globals info signed
  have window : HeaderWindow globals.position h.signature.header.position ((formalIndices h.item).map h.signature.info.parameterAt) :=
    HeaderWindow.of_offsets order.progress order.formals.span order.formals.before
  have written : ApplicationPackageRoutineFrame.routineFrame routineFrameReaders file.prefixBytes globals
      h.signature.info h.index h.signature.header.position = h.frame := rfl
  have states : h.signature.info.states = info.states := readSignature_states file.prefixBytes globals info true
  have header := routineFrame_source rfl rfl rfl (states ▸ history.initial) window written present
  obtain ⟨_, retained, added⟩ := routineFrame_tables (calls := routineFrameReaders) rfl rfl written present
  have cursor : h.frame.position = h.signature.header.position := added.position.trans retained.position
  have entry : ObjectFields file.prefixBytes h.signature.info h.frame :=
    ⟨packageHeader_frame size history.framed history.typed, routineFrame_closed (calls := routineFrameReaders) rfl rfl history.tables present,
      header.source.scalarFields⟩
  exact locals_fields size (enteredLocals_source decls) entry
    (cursor ▸ Nat.le_trans started (Nat.le_of_lt order.progress)) header.source.statesBefore

/-- The actual signed header, original local declarations and output fold
construct the post-output frame consumed by the ranked statement reader. -/
theorem reached_frame {file : OriginalFile} {specText constants info globals length reader cells base locals ready}
    (size : ValidText file.prefixBytes) (history : RoutineFrameFacts specText constants file.prefixBytes globals info)
    (started : file.first ≤ globals.position)
    (signed : (readSignature file.prefixBytes globals info true).header.position ≠ 0)
    (present : (packageHeader file.prefixBytes globals info).frame.position ≠ 0)
    (decls : let h := packageHeader file.prefixBytes globals info
      enteredLocals (ordinaryCalls file length reader cells base) file.prefixBytes h h.catalog {frame := h.frame} = some locals)
    (outputs : let h := packageHeader file.prefixBytes globals info; let c := ordinaryCalls file length reader cells base
      installOutputs c file.prefixBytes h h.catalog (begun c file.prefixBytes locals) = some ready)
    (checked : (ordinaryCalls file length reader cells base).primitives.validState file.prefixBytes ready.frame = true) :
    Frame file (packageHeader file.prefixBytes globals info) ready := by
  let h := packageHeader file.prefixBytes globals info
  let c := ordinaryCalls file length reader cells base
  obtain ⟨localRows, first, earlier, opening⟩ := local_fields size history started signed present decls
  have fields : FrameFields file h.signature.info locals.frame :=
    ⟨.of_reader size localRows.reader, localRows.closed, first, localRows.fields, earlier⟩
  exact body_frame reader c.primitives (c := c) rfl size history signed fields opening outputs checked

/-- At an accepted ordinary row every next-history field, including the
typed stored metadata and cursor, follows from that row's physical execution. -/
theorem ordinary_source_history {file : OriginalFile} {specText constants globals info expression length reader cells base}
    (valid : file.Valid) (size : ValidText file.prefixBytes)
    (history : RoutineFrameFacts specText constants file.prefixBytes globals info) (started : file.first ≤ globals.position)
    (ordinary : ¬selected file.prefixBytes (packageHeader file.prefixBytes globals info))
    (success : (run expression (ordinaryCalls file length reader cells base) file.prefixBytes globals info).globals.position ≠ 0) :
    let out := run expression (ordinaryCalls file length reader cells base) file.prefixBytes globals info
    RoutineFrameFacts specText constants file.prefixBytes out.globals out.info := by
  obtain ⟨_, signed, _, present, _⟩ := accepted_arm success
  exact ordinary_history valid size history ordinary success
    (fun _ _ decls outputs checked => reached_frame size history started signed present decls outputs checked)

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
