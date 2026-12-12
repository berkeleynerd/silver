module

public import Silver.ProtectedActionPreludeCalls
public import Silver.ProtectedActionFrameSource
public import Silver.ScalarControlPackageLayout

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionSource
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageInitializers ApplicationPackageFrameLayout
open ApplicationPackageFormalStorage ApplicationPackageObjectRows
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

/-- Structural consequences of the actual action-local traversal. No
ordinary global-name invariant or callable execution is part of this frame. -/
structure LocalFrames (file : OriginalFile) (h : PackageHeader) (locals : InitializationFrame) : Prop where
  objects : ObjectFields file.prefixBytes h.signature.info locals.frame
  first : file.first ≤ locals.frame.position
  source : LocalFrame h.signature.info.states (chosen true h.signature.info (formalIndices h.item)) locals.frame
  begins : fixedAfter file.prefixBytes locals.frame.position "begin" true ≠ 0

theorem local_frames {file : OriginalFile} {length reader cells base h locals}
    (size : ValidText file.prefixBytes)
    (fields : ObjectFields file.prefixBytes h.signature.info h.frame)
    (source : LocalFrame h.signature.info.states (chosen true h.signature.info (formalIndices h.item)) h.frame)
    (first : file.first ≤ h.frame.position)
    (read : enteredLocals (PackageReaders.completionCalls file length reader cells base).ordinary
      file.prefixBytes h h.catalog {frame := h.frame} = some locals) : LocalFrames file h locals := by
  have walk := enteredLocals_source (current_locals.mp read)
  obtain ⟨objects, start, _, begins⟩ := PackageBody.locals_fields size walk fields first source.source.statesBefore
  exact ⟨objects, start, PackageBody.locals_layout size walk fields source, begins⟩

/-- The accepted header and its source frame provide the local reader's
initial domain, including arbitrary legal private component values. -/
theorem header_local_frames {file : OriginalFile} {length reader cells base globals info locals}
    (size : ValidText file.prefixBytes)
    (header : HeaderSource file.prefixBytes globals info)
    (framed : ReaderFrame file.prefixBytes (packageHeader file.prefixBytes globals info).frame)
    (first : file.first ≤ globals.position)
    (read : let h := packageHeader file.prefixBytes globals info
      enteredLocals (PackageReaders.completionCalls file length reader cells base).ordinary
        file.prefixBytes h h.catalog {frame := h.frame} = some locals) :
    LocalFrames file (packageHeader file.prefixBytes globals info) locals := by
  exact local_frames size ⟨framed, header.closed, header.frame.source.scalarFields⟩ header.frame
    (header.cursor ▸ Nat.le_trans first (Nat.le_of_lt header.order.progress)) read

theorem LocalFrames.output_entry {file : OriginalFile} {length reader cells base h locals}
    (source : LocalFrames file h locals)
    (metadata : h.signature.info.Typed)
    (declarations : OrdinaryState.StateNames file.prefixBytes h.signature.info.states)
    (bounds : ∀ state ∈ h.signature.info.states, state.declaredBounds.isEmpty = false) :
    Frame file h (begun (PackageBody.ordinaryCalls file length reader cells base) file.prefixBytes locals) := by
  let c := PackageBody.ordinaryCalls file length reader cells base
  let s := begun c file.prefixBytes locals
  have cursor := fixed_window (by decide) source.begins
  have current : ReaderFrame file.prefixBytes s.frame := source.objects.reader.at_position cursor.2
  exact ⟨current.native.base, current.native.ready,
    ⟨⟨source.objects.closed.dynamicFirst, source.objects.closed.names, source.objects.closed.arrayNames⟩,
      source.objects.closed.pure⟩,
    Nat.le_trans source.first (Nat.le_of_lt cursor.1), source.objects.fields,
    fun state member => Nat.lt_trans (source.source.source.statesBefore state member) cursor.1,
    declarations, metadata, bounds⟩

/-- Output rows retain all preceding source and representation facts. The
native final Valid_State guard establishes the body reader's full domain. -/
theorem LocalFrames.reached {file : OriginalFile} {length reader cells base h locals ready}
    (source : LocalFrames file h locals) (size : ValidText file.prefixBytes)
    (metadata : h.signature.info.Typed)
    (declarations : OrdinaryState.StateNames file.prefixBytes h.signature.info.states)
    (bounds : ∀ state ∈ h.signature.info.states, state.declaredBounds.isEmpty = false)
    (locked : h.inAction = true)
    (outputs : Completion.installOutputs (PackageReaders.completionCalls file length reader cells base)
      file.prefixBytes h h.catalog
        (begun (PackageReaders.completionCalls file length reader cells base).ordinary file.prefixBytes locals) = some ready)
    (checked : (PackageReaders.completionCalls file length reader cells base).ordinary.primitives.validState
      file.prefixBytes ready.frame = true) : Frame file h ready := by
  let c := PackageBody.ordinaryCalls file length reader cells base
  have prior : FrameFields file h.signature.info locals.frame :=
    ⟨.of_reader size source.objects.reader, source.objects.closed, source.first,
      source.objects.fields, source.source.source.statesBefore⟩
  have entered : FrameFields file h.signature.info (begun c file.prefixBytes locals).frame :=
    prior.at_position _ (Nat.le_of_lt (fixed_window (by decide) source.begins).1)
  rw [current_outputs _ _ _ _ _ _ _ _ locked] at outputs
  have after := install_outputs reader c.primitives (c := c) rfl entered metadata source.source.distinctStates outputs
  exact after.checked checked metadata declarations bounds

/-- Header outputs and later local names retain distinct physical addresses
after the actual two-pass output prefix. -/
theorem LocalFrames.layout {file : OriginalFile} {length reader cells base h locals ready}
    (source : LocalFrames file h locals)
    (frame : Frame file h ready) (locked : h.inAction = true)
    (outputs : Completion.installOutputs (PackageReaders.completionCalls file length reader cells base)
      file.prefixBytes h h.catalog
        (begun (PackageReaders.completionCalls file length reader cells base).ordinary file.prefixBytes locals) = some ready) :
    (layout file.prefixBytes.length h.signature.info (PackageBody.context ready)).Context
      h.signature.info.stateSchema (PackageBody.context ready).analysis := by
  let c := PackageBody.ordinaryCalls file length reader cells base
  let start := begun c file.prefixBytes locals
  have begunRows : LocalFrame h.signature.info.states (chosen true h.signature.info (formalIndices h.item)) start.frame :=
    source.source.reposition (Nat.le_of_lt (fixed_window (by decide) source.begins).1)
  let static := CatalogDeclarations.lookup h.catalog (PackageBody.context start).arrayTypes
  rw [current_outputs _ _ _ _ _ _ _ _ locked] at outputs
  obtain ⟨rows, last, sequence, stored, _, _⟩ := installed_sequence (static := static) (fun _ => rfl) outputs
  have preceding := begunRows.reposition sequence.preserves_context.2
  rw [← sequence.fields] at preceding
  exact preceding.outputs_context ⟨ready.frame, false, false⟩ file.prefixBytes.length 0 stored
    frame.valid.1 frame.valid.2.2.2.2.2.1.1

end Silver.Packages.ProtectedObjects.ActionSource
