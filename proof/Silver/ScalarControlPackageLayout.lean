module

public import Silver.ScalarControlPackageObjectOrder
public import Silver.ScalarControlPackageReachedFrame
public import Silver.ScalarControlPackageOutputSequence

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Compose Compose.Expressions Predicate Packages PackageBindings ApplicationPackageDeclarations
open ApplicationPackageBodies ApplicationPackageRoutineSources ApplicationPackageRoutineClosedFrames
open ApplicationPackageFormalStorage ApplicationPackageObjectRows ApplicationPackageFrameLayout
open ExpressionFunctions ExpressionFunctions.PackageNative Initializers

private theorem retained_rows {pos next : Nat} {rows kept : List Row} {name : NameSpan} {outputs : List Formal}
    (order : BeforeCursor pos rows) (apart : Apart rows outputs) (retained : kept.Sublist rows)
    (start : pos ≤ name.first) (finish : name.first < next)
    (earlier : ∀ formal ∈ outputs, formal.bodyName.first < pos) (add : Prop) [Decidable add] :
    let after := kept ++ (if add then [reference name] else [])
    BeforeCursor next after ∧ Apart after outputs := by
  have old := order.retain retained
  have before : ∀ row ∈ kept, row.first < (reference name).first :=
    fun row present => Nat.lt_of_lt_of_le (old.before row present) start
  by_cases selected : add
  · simp only [selected, ↓reduceIte]
    refine ⟨⟨orderedRows_append old.ordered before, ?_⟩, ?_⟩
    · intro row member
      rcases List.mem_append.mp member with prior | installed
      · exact Nat.lt_trans (before row prior) finish
      · cases List.mem_singleton.mp installed; exact finish
    · intro row member formal present
      rcases List.mem_append.mp member with prior | installed
      · exact apart row (retained.subset prior) formal present
      · cases List.mem_singleton.mp installed; exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (earlier formal present) start)
  · simp only [selected, ↓reduceIte, List.append_nil]
    exact ⟨⟨old.ordered, fun row member => Nat.lt_trans (before row member) finish⟩,
      fun row member => apart row (retained.subset member)⟩

private theorem object_layout {file : OriginalFile} {reader cells state info catalog outputs}
    (size : ValidText file.prefixBytes) (fields : ObjectFields file.prefixBytes info state) (prior : LocalFrame info.states outputs state)
    (live : (PackageObjectNative.run (PackagePhysical.calls file reader cells) file.prefixBytes state info true catalog).object.frame.position ≠ 0) :
    let next := (PackageObjectNative.run (PackagePhysical.calls file reader cells) file.prefixBytes state info true catalog).object.frame
    ObjectFields file.prefixBytes info next ∧ LocalFrame info.states outputs next := by
  let out := (PackageObjectNative.run (PackagePhysical.calls file reader cells) file.prefixBytes state info true catalog).object
  obtain ⟨rows, present, start, finish⟩ := local_storage fields.reader.cursor live
  obtain ⟨ints, flags, _⟩ := ApplicationPackageFrames.Native.hideOuter_rows present
  have scalarRows := retained_rows prior.source.order.1 prior.scalarApart (ints.map _) start finish prior.outputBefore
    (out.mark.kind = .integer)
  have bitRows := retained_rows prior.source.order.2 prior.flagApart (flags.map _) start finish prior.outputBefore
    (out.mark.kind = .boolean)
  have integers : BeforeCursor out.frame.position (integerRows out.frame) ∧ Apart (integerRows out.frame) outputs := by
    dsimp only [out]
    rw [rows.integers]; exact scalarRows
  have bits : BeforeCursor out.frame.position (flagRows out.frame) ∧ Apart (flagRows out.frame) outputs := by
    dsimp only [out]
    rw [rows.flags]; exact bitRows
  have advanced := Nat.lt_of_le_of_lt start finish
  have current := local_object_domain size fields prior.source.statesBefore live
  exact ⟨current, ⟨⟨⟨integers.1, bits.1⟩, fun row member => Nat.lt_trans (prior.source.statesBefore row member) advanced,
    current.fields⟩, fun row member => Nat.lt_trans (prior.outputBefore row member) advanced,
    integers.2, bits.2, prior.outputOrder, prior.distinctStates⟩⟩

private theorem locals_layout {file : OriginalFile} {length reader cells base h catalog state last outputs}
    (size : ValidText file.prefixBytes)
    (walk : LocalsAt (ordinaryCalls file length reader cells base) file.prefixBytes h catalog state last)
    (before : ObjectFields file.prefixBytes h.signature.info state.frame)
    (prior : LocalFrame h.signature.info.states outputs state.frame) :
    LocalFrame h.signature.info.states outputs last.frame := by
  induction walk with
  | done => exact prior
  | step state last _ _ moves _ ih =>
    have present := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) moves)
    obtain ⟨fields, next⟩ := object_layout (catalog := catalog) (reader := reader) (cells := cells) size before prior present
    exact ih fields next

theorem OutputsAt.fields {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out) :
    out.frame = {s.frame with position := out.frame.position} := by
  induction source with
  | nil => rfl
  | skip _ _ ih => exact ih
  | @add i rest s next rows out v read _ ih =>
    exact ih.trans (congrArg (fun q : ParserState => {q with position := out.frame.position}) read.fields)

/-- Recover the original signed inputs and the distinct output defining names after all local declarations. -/
theorem invocation_local_scope {file : OriginalFile} {specText constants info globals length reader cells base locals}
    (size : ValidText file.prefixBytes) (history : RoutineFrameFacts specText constants file.prefixBytes globals info)
    (signed : (readSignature file.prefixBytes globals info true).header.position ≠ 0)
    (present : (packageHeader file.prefixBytes globals info).frame.position ≠ 0)
    (decls : let h := packageHeader file.prefixBytes globals info
      enteredLocals (ordinaryCalls file length reader cells base) file.prefixBytes h h.catalog {frame := h.frame} = some locals) :
    let h := packageHeader file.prefixBytes globals info
    LocalFrame h.signature.info.states (chosen true h.signature.info (formalIndices h.item)) locals.frame := by
  let h := packageHeader file.prefixBytes globals info
  have stateEq : h.signature.info.states = info.states := readSignature_states file.prefixBytes globals info true
  have order := readSignature_completed_order file.prefixBytes globals info signed
  have window : HeaderWindow globals.position h.signature.header.position ((formalIndices h.item).map h.signature.info.parameterAt) :=
    HeaderWindow.of_offsets order.progress order.formals.span order.formals.before
  have written : ApplicationPackageRoutineFrame.routineFrame routineFrameReaders file.prefixBytes globals
      h.signature.info h.index h.signature.header.position = h.frame := rfl
  have header := routineFrame_source rfl rfl rfl (stateEq ▸ history.initial) window written present
  have fields : ObjectFields file.prefixBytes h.signature.info h.frame :=
    ⟨packageHeader_frame size history.framed history.typed, routineFrame_closed (calls := routineFrameReaders) rfl rfl history.tables present,
      header.source.scalarFields⟩
  exact locals_layout size (enteredLocals_source decls) fields header

/-- The signed input rows and the ordinary local declarations are in source
order. Output formals may be appended later at earlier defining bytes, and
their native addresses are still injective across both parts of the table. -/
theorem invocation_layout {file : OriginalFile} {specText constants info globals length reader cells base locals ready}
    (size : ValidText file.prefixBytes) (history : RoutineFrameFacts specText constants file.prefixBytes globals info)
    (started : file.first ≤ globals.position)
    (signed : (readSignature file.prefixBytes globals info true).header.position ≠ 0)
    (present : (packageHeader file.prefixBytes globals info).frame.position ≠ 0)
    (decls : let h := packageHeader file.prefixBytes globals info
      enteredLocals (ordinaryCalls file length reader cells base) file.prefixBytes h h.catalog {frame := h.frame} = some locals)
    (outputs : let h := packageHeader file.prefixBytes globals info; let c := ordinaryCalls file length reader cells base
      installOutputs c file.prefixBytes h h.catalog (begun c file.prefixBytes locals) = some ready)
    (checked : (ordinaryCalls file length reader cells base).primitives.validState file.prefixBytes ready.frame = true) :
    let h := packageHeader file.prefixBytes globals info
    (layout file.prefixBytes.length h.signature.info (context ready)).Context info.stateSchema (context ready).analysis := by
  let h := packageHeader file.prefixBytes globals info
  let c := ordinaryCalls file length reader cells base
  let init := begun c file.prefixBytes locals
  have stateEq : h.signature.info.states = info.states := readSignature_states file.prefixBytes globals info true
  have schema := state_schema_equal stateEq
  have localRows := invocation_local_scope size history signed present decls
  have opening := (local_fields size history started signed present decls).2.2.2
  have begunRows : LocalFrame h.signature.info.states (chosen true h.signature.info (formalIndices h.item)) init.frame :=
    localRows.reposition (Nat.le_of_lt (fixed_window (by decide) opening).1)
  let static := CatalogDeclarations.lookup h.catalog (context init).arrayTypes
  obtain ⟨rows, last, source, stored, _, _⟩ := installed_sequence (static := static) (fun _ => rfl) outputs
  have preceding := begunRows.reposition source.preserves_context.2
  rw [← source.fields] at preceding
  have final := reached_frame size history started signed present decls outputs checked
  dsimp only
  rw [← schema]
  exact preceding.outputs_context ⟨ready.frame, false, false⟩ file.prefixBytes.length 0 stored final.valid.1 final.valid.2.2.2.2.2.1.1

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
