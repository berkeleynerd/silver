module

public import Silver.ProtectedCompletionRows
public import Silver.ProtectedCompletionTables
public import Silver.ProtectedBodyFrameTypes
public import Silver.ProtectedBodyRejection
public import Silver.ApplicationPackageGlobalSeedRows
public import Silver.ApplicationPackageFormalLayout
public import Silver.ApplicationPackageRoutineClosedFrames
public import Silver.ScalarExpressionFunctionPackageSourceReaders

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionSource
open Compose Compose.Expressions PackageBindings ApplicationPackageDeclarations ApplicationPackageBodies
open ApplicationPackageFrameLayout ApplicationPackageObjectRows ApplicationPackageFormalStorage
open ApplicationPackageInitializers ApplicationPackageRoutineClosedFrames
open ScalarFunctions.ExpressionFunctions

/-- Structural input for initializer proofs. Scalar origins are relative to
the visible public constants and this protected object's own component rows. -/
structure FrameSource (constants : ScalarExpression.Environment)
    (states : List PackageBindings.StateDeclaration) (frame : ParserState) : Prop where
  source : StateFrame states frame
  origins : GlobalScalarOrigins constants states frame.scalarNames
  tables : Tables frame

/-- Defining bytes, rather than spelling, separate public declarations from
components and order the component installation pass. -/
structure RowsBefore (frame : ParserState) (cells : List PackageBindings.StateDeclaration) : Prop where
  integers : ∀ row ∈ integerRows frame, ∀ cell ∈ cells, row.first < cell.name.first
  flags : ∀ row ∈ flagRows frame, ∀ cell ∈ cells, row.first < cell.name.first

/-- These are specification-source premises, not facts about an executable
prefix. The body cursor is the actual accepted protected header's end. -/
structure EntrySources (text : Source) (constants : ScalarExpression.Environment)
    (outer : ParserState) (info : Metadata) : Prop where
  order : FrameOrder outer
  tables : Tables outer
  constants : ∀ row ∈ outer.scalarNames, row ∈ constants
  componentOrder : info.states.Pairwise (fun left right => left.name.first < right.name.first)
  publicBefore : RowsBefore outer info.states
  componentsBefore : ∀ cell ∈ info.states,
    cell.name.first < tokenAfter text (BodyFrame.headerName text outer.position).after (.word "is")

theorem componentRows_eq_states {info : Metadata}
    (complete : info.protectedStateCount = info.states.length) :
    BodyFrame.componentRows info = info.states := by
  change (List.range' 1 info.protectedStateCount).map
    (fun index => info.states.getD (index - 1) {}) = info.states
  rw [complete, List.range'_eq_map_range]
  exact ApplicationPackageFrames.Native.enumerateRows info.states ({} : PackageBindings.StateDeclaration)

private theorem component_identity {states : List PackageBindings.StateDeclaration}
    (ordered : states.Pairwise (fun left right => left.name.first < right.name.first))
    {left right : PackageBindings.StateDeclaration} (one : left ∈ states) (two : right ∈ states)
    (same : left.name.first = right.name.first) : left = right := by
  obtain ⟨i, iBound, atI⟩ := List.getElem_of_mem one
  obtain ⟨j, jBound, atJ⟩ := List.getElem_of_mem two
  by_cases equal : i = j
  · subst j
    exact atI.symm.trans atJ
  · rcases Nat.lt_or_gt_of_ne equal with before | after
    · have less := ordered.rel_getElem_of_lt iBound jBound before
      rw [atI, atJ] at less
      omega
    · have less := ordered.rel_getElem_of_lt jBound iBound after
      rw [atI, atJ] at less
      omega

private theorem member_retains {text info before name after}
    (read : BodyFrame.memberFrame text info before name = some after) : Retains before after := by
  unfold BodyFrame.memberFrame at read
  split at read
  · contradiction
  · dsimp only at read
    split at read
    · contradiction
    · rename_i present
      cases Option.some.inj read
      exact hideOuter_retains present

private theorem component_retains {text info before cell after}
    (read : BodyFrame.componentFrame text info before cell = some after) : Retains before after := by
  obtain ⟨hidden, entered, appended⟩ := Option.bind_eq_some_iff.mp read
  dsimp only at appended
  split at appended
  · contradiction
  · cases Option.some.inj appended
    exact (member_retains entered).trans (appendFormal_retains _ _ _ _)

private theorem member_source {text info before name after constants states}
    (prior : FrameSource constants states before)
    (read : BodyFrame.memberFrame text info before name = some after) :
    FrameSource constants states after := by
  obtain ⟨_, _, cursor, integers, flags, _⟩ := BodyFrame.memberFrame_read read
  refine ⟨⟨?_, ?_, ?_⟩, ?_, (member_retains read).tables prior.tables⟩
  · constructor
    · rw [cursor]
      exact prior.source.order.1.retain (integers.map _)
    · rw [cursor]
      exact prior.source.order.2.retain (flags.map _)
  · intro cell member
    rw [cursor]
    exact prior.source.statesBefore cell member
  · intro row member
    exact prior.source.scalarFields row (integers.subset member)
  · intro row member
    exact prior.origins row (integers.subset member)

private theorem member_before {text info before name after cells}
    (prior : RowsBefore before cells)
    (read : BodyFrame.memberFrame text info before name = some after) : RowsBefore after cells := by
  obtain ⟨_, _, _, integers, flags, _⟩ := BodyFrame.memberFrame_read read
  exact ⟨fun row member => prior.integers row ((integers.map _).subset member),
    fun row member => prior.flags row ((flags.map _).subset member)⟩

private theorem members_source {text info before names after constants states cells}
    (history : BodyFrame.Frames (BodyFrame.memberFrame text info) before names after)
    (prior : FrameSource constants states before) (earlier : RowsBefore before cells) :
    FrameSource constants states after ∧ RowsBefore after cells := by
  induction history with
  | nil => exact ⟨prior, earlier⟩
  | cons read _ ih => exact ih (member_source prior read) (member_before earlier read)

private def componentReference (cell : PackageBindings.StateDeclaration) : Row :=
  ⟨cell.name.first, cell.name.after, 0, 0⟩

private theorem append_before_cursor {cursor : Nat} {rows : List Row} {fresh : Row}
    (prior : BeforeCursor cursor rows) (earlier : ∀ row ∈ rows, row.first < fresh.first)
    (bounded : fresh.first < cursor) : BeforeCursor cursor (rows ++ [fresh]) := by
  refine ⟨orderedRows_append prior.ordered earlier, ?_⟩
  intro row member
  rcases List.mem_append.mp member with old | added
  · exact prior.before row old
  · cases List.mem_singleton.mp added
    exact bounded

private theorem append_before_cells {rows : List Row} {fresh : Row}
    {cells : List PackageBindings.StateDeclaration}
    (prior : ∀ row ∈ rows, ∀ cell ∈ cells, row.first < cell.name.first)
    (earlier : ∀ cell ∈ cells, fresh.first < cell.name.first) :
    ∀ row ∈ rows ++ [fresh], ∀ cell ∈ cells, row.first < cell.name.first := by
  intro row member
  rcases List.mem_append.mp member with old | added
  · exact prior row old
  · cases List.mem_singleton.mp added
    exact earlier

private theorem component_source {text info before cell after constants states rest}
    (prior : FrameSource constants states before)
    (ordered : states.Pairwise (fun left right => left.name.first < right.name.first))
    (included : cell ∈ states)
    (earlier : RowsBefore before (cell :: rest))
    (later : ∀ next ∈ rest, cell.name.first < next.name.first)
    (read : BodyFrame.componentFrame text info before cell = some after) :
    FrameSource constants states after ∧ RowsBefore after rest := by
  obtain ⟨hidden, entered, _⟩ := Option.bind_eq_some_iff.mp read
  have hiddenSource := member_source prior entered
  have hiddenBefore := member_before earlier entered
  obtain ⟨_, hiddenEq, hiddenCursor, _, _, _⟩ := BodyFrame.memberFrame_read entered
  obtain ⟨cursor, _, storage⟩ := BodyFrame.componentFrame_read read
  rw [← hiddenEq] at storage
  have sameCursor : after.position = hidden.position := cursor.trans hiddenCursor.symm
  have fieldOrigins : ScalarStateFields states after.scalarNames ∧
      GlobalScalarOrigins constants states after.scalarNames := by
    rcases storage with ⟨kind, integers, _⟩ | ⟨_, _, integers⟩
    · constructor
      · intro row member state declared same
        rw [integers] at member
        rcases List.mem_append.mp member with kept | added
        · exact hiddenSource.source.scalarFields row kept state declared same
        · cases List.mem_singleton.mp added
          have equal := component_identity ordered included declared same
          cases equal
          exact ⟨rfl, rfl⟩
      · intro row member
        rw [integers] at member
        rcases List.mem_append.mp member with kept | added
        · exact hiddenSource.origins row kept
        · cases List.mem_singleton.mp added
          exact Or.inr ⟨cell, included, kind, rfl, rfl, rfl⟩
    · rw [integers]
      exact ⟨hiddenSource.source.scalarFields, hiddenSource.origins⟩
  have rows :
      (integerRows after = integerRows hidden ++ [componentReference cell] ∧
        flagRows after = flagRows hidden) ∨
      (flagRows after = flagRows hidden ++ [componentReference cell] ∧
        integerRows after = integerRows hidden) := by
    rcases storage with ⟨_, integers, flags⟩ | ⟨_, flags, integers⟩
    · exact Or.inl ⟨by simp only [integerRows, integers, List.map_append, List.map_cons,
        List.map_nil, componentReference], congrArg (List.map _) flags⟩
    · exact Or.inr ⟨by simp only [flagRows, flags, List.map_append, List.map_cons,
        List.map_nil, componentReference], congrArg (List.map _) integers⟩
  have beforeInts : ∀ row ∈ integerRows hidden, row.first < (componentReference cell).first :=
    fun row member => hiddenBefore.integers row member cell List.mem_cons_self
  have beforeFlags : ∀ row ∈ flagRows hidden, row.first < (componentReference cell).first :=
    fun row member => hiddenBefore.flags row member cell List.mem_cons_self
  have restInts : ∀ row ∈ integerRows hidden, ∀ next ∈ rest, row.first < next.name.first :=
    fun row member next nextMember => hiddenBefore.integers row member next (List.mem_cons_of_mem _ nextMember)
  have restFlags : ∀ row ∈ flagRows hidden, ∀ next ∈ rest, row.first < next.name.first :=
    fun row member next nextMember => hiddenBefore.flags row member next (List.mem_cons_of_mem _ nextMember)
  have shape : FrameOrder after ∧ RowsBefore after rest := by
    rcases rows with ⟨integers, flags⟩ | ⟨flags, integers⟩
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [sameCursor, integers]
        exact append_before_cursor hiddenSource.source.order.1 beforeInts
          (hiddenSource.source.statesBefore cell included)
      · rw [sameCursor, flags]
        exact hiddenSource.source.order.2
      · rw [integers]
        exact append_before_cells restInts later
      · rw [flags]
        exact restFlags
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [sameCursor, integers]
        exact hiddenSource.source.order.1
      · rw [sameCursor, flags]
        exact append_before_cursor hiddenSource.source.order.2 beforeFlags
          (hiddenSource.source.statesBefore cell included)
      · rw [integers]
        exact restInts
      · rw [flags]
        exact append_before_cells restFlags later
  refine ⟨⟨⟨shape.1, ?_, fieldOrigins.1⟩, fieldOrigins.2,
    (component_retains read).tables prior.tables⟩, shape.2⟩
  intro state member
  rw [sameCursor]
  exact hiddenSource.source.statesBefore state member

private theorem components_source {text info before cells after constants states}
    (history : BodyFrame.Frames (BodyFrame.componentFrame text info) before cells after)
    (sourceOrder : states.Pairwise (fun left right => left.name.first < right.name.first))
    (prior : FrameSource constants states before) (earlier : RowsBefore before cells)
    (ordered : cells.Pairwise (fun left right => left.name.first < right.name.first))
    (included : ∀ cell ∈ cells, cell ∈ states) : FrameSource constants states after := by
  induction history with
  | nil => exact prior
  | @cons before cell rest middle after read _ ih =>
    obtain ⟨later, restOrder⟩ := List.pairwise_cons.mp ordered
    obtain ⟨next, beforeRest⟩ := component_source prior sourceOrder
      (included cell List.mem_cons_self) earlier later read
    exact ih next beforeRest restOrder (fun item member => included item (List.mem_cons_of_mem _ member))

/-- Actual member hiding and component installation construct the private
frame. Shadowing retains source origins; equal defining bytes identify the
same ordered component without a global uniqueness-of-spelling premise. -/
theorem entry_source {text constants outer info saved inner}
    (entry : BodyFrame.Entry text outer info saved inner)
    (sources : EntrySources text constants outer info) : FrameSource constants saved.states inner := by
  let started : ParserState :=
    {outer with position := tokenAfter text (BodyFrame.headerName text outer.position).after (.word "is")}
  have nonempty : 0 < info.states.length := by
    have count := entry.components
    omega
  have first : info.stateAt 1 ∈ info.states := info.stateAt_mem 1 (by omega) (by omega)
  have initial : FrameSource constants info.states started := by
    refine ⟨⟨?_, sources.componentsBefore, ?_⟩, ?_,
      ⟨sources.tables.dynamicFirst, sources.tables.names, sources.tables.arrayNames⟩⟩
    · constructor
      · refine ⟨sources.order.1.ordered, ?_⟩
        intro row member
        exact Nat.lt_trans (sources.publicBefore.integers row member _ first)
          (sources.componentsBefore _ first)
      · refine ⟨sources.order.2.ordered, ?_⟩
        intro row member
        exact Nat.lt_trans (sources.publicBefore.flags row member _ first)
          (sources.componentsBefore _ first)
    · intro row member state declared same
      have before := sources.publicBefore.integers _ (List.mem_map_of_mem member) state declared
      exact False.elim (Nat.ne_of_lt before same)
    · intro row member
      exact Or.inl (sources.constants row member)
  obtain ⟨hidden, members, cells⟩ := entry.frames
  have savedStates : saved.states = info.states := entry.name ▸ rfl
  have count : saved.protectedStateCount = saved.states.length := by
    rw [entry.name]
    exact entry.components.2
  have enumeration : BodyFrame.componentRows saved = info.states :=
    (componentRows_eq_states count).trans savedStates
  have before : RowsBefore started info.states := ⟨sources.publicBefore.integers, sources.publicBefore.flags⟩
  have memberFacts := members_source members initial before
  rw [enumeration] at cells
  rw [savedStates]
  exact components_source cells sources.componentOrder memberFacts.1 memberFacts.2
    sources.componentOrder (fun _ member => member)

theorem FrameSource.at_position {constants states frame position}
    (prior : FrameSource constants states frame) (advanced : frame.position ≤ position) :
    FrameSource constants states {frame with position := position} := by
  refine ⟨⟨?_, ?_, prior.source.scalarFields⟩, prior.origins,
    ⟨prior.tables.dynamicFirst, prior.tables.names, prior.tables.arrayNames⟩⟩
  · exact ⟨⟨prior.source.order.1.ordered,
      fun row member => Nat.lt_of_lt_of_le (prior.source.order.1.before row member) advanced⟩,
      ⟨prior.source.order.2.ordered,
      fun row member => Nat.lt_of_lt_of_le (prior.source.order.2.before row member) advanced⟩⟩
  · exact fun state member => Nat.lt_of_lt_of_le (prior.source.statesBefore state member) advanced

/-- The installed successor restores the incoming private bindings and only
advances their cursor. Signature/completion updates retain the component list. -/
theorem operation_frame_fields {expression calls text row}
    (operation : Completion.Operation expression calls text row) :
    row.result.globals = {row.before with position := row.result.globals.position} ∧
      row.result.info.states = row.info.states := by
  have live : (Completion.run expression calls text row.before row.info).globals.position ≠ 0 := by
    rw [← operation.selected]
    exact Nat.ne_of_gt (Nat.zero_lt_of_lt operation.progress)
  obtain ⟨room, _, _, _, result, _, installed⟩ := Completion.accepted_arm live
  constructor
  · rw [operation.selected, installed]
    rfl
  · rw [operation.selected, installed]
    exact (result.stored (text := text) (globals := row.before) room).2.1

theorem operation_frame_source {expression calls text row constants}
    (operation : Completion.Operation expression calls text row)
    (prior : FrameSource constants row.info.states row.before) :
    FrameSource constants row.result.info.states row.result.globals := by
  obtain ⟨frame, states⟩ := operation_frame_fields operation
  rw [states, frame]
  exact prior.at_position (Nat.le_of_lt operation.progress)

/-- Fold the actual current completion rows. Every operation receives the
same scoped source facts before its header, and the final private frame keeps
them. This does not assume any operation or callable prefix is executable. -/
theorem completion_frame_sources {expression calls text before info rows final constants}
    (history : BodyFrame.Completions (Completion.step expression calls) text before info rows final)
    (prior : FrameSource constants info.states before) (positive : final.globals.position ≠ 0) :
    FrameSource constants final.info.states final.globals ∧
      ∀ row ∈ rows, FrameSource constants row.info.states row.before := by
  induction history with
  | done => exact ⟨prior, by simp⟩
  | rejected => exact False.elim (positive rfl)
  | @next before info rows final inside moved _ ih =>
    have operation : Completion.Operation expression calls text
        ⟨before, info, (Completion.step expression calls).read text before info⟩ :=
      Completion.operation_of_row inside rfl moved
    have next := operation_frame_source operation prior
    obtain ⟨last, later⟩ := ih next positive
    refine ⟨last, ?_⟩
    intro row member
    rcases List.mem_cons.mp member with rfl | old
    · exact prior
    · exact later row old

/-- Native reader-domain facts can be carried alongside the structural fold.
The callback is the current reader's type/domain theorem at reached inputs. -/
theorem completion_row_domains {expression calls text before info rows final}
    (history : BodyFrame.Completions (Completion.step expression calls) text before info rows final)
    (domain : BodyFrame.CompletionDomain (Completion.step expression calls).read text)
    (framed : ReaderFrame text before) (typed : info.Typed) (positive : final.globals.position ≠ 0) :
    ∀ row ∈ rows, ReaderFrame text row.before ∧ row.info.Typed := by
  induction history with
  | done => simp
  | rejected => exact False.elim (positive rfl)
  | @next before info rows final inside moved _ ih =>
    have next := domain before info framed typed (Nat.ne_of_gt (Nat.zero_lt_of_lt moved))
    have later := ih next.1 next.2 positive
    intro row member
    rcases List.mem_cons.mp member with rfl | old
    · exact ⟨framed, typed⟩
    · exact later row old

/-- The actual completed header, with no function/procedure restriction.
Output-only formals remain absent from the routine frame until initialization. -/
structure HeaderSource (text : Source) (globals : ParserState) (info : Metadata) : Prop where
  signed : (packageHeader text globals info).signature.header.position ≠ 0
  present : (packageHeader text globals info).frame.position ≠ 0
  order : let h := packageHeader text globals info
    CompletedSignatureOrder text globals.position h.index h.signature
  window : let h := packageHeader text globals info
    HeaderWindow globals.position h.signature.header.position
      ((formalIndices h.item).map h.signature.info.parameterAt)
  cursor : let h := packageHeader text globals info
    h.frame.position = h.signature.header.position
  states : (packageHeader text globals info).signature.info.states = info.states
  frame : let h := packageHeader text globals info
    LocalFrame h.signature.info.states (chosen true h.signature.info (formalIndices h.item)) h.frame
  closed : Closed (packageHeader text globals info).frame

/-- Successful current completion supplies both positive cursors. The
original signature and routine-frame readers then derive the exact header
window, source layout and closed initializer frame for this operation. -/
theorem operation_header_source {expression calls text row constants}
    (operation : Completion.Operation expression calls text row)
    (prior : FrameSource constants row.info.states row.before) : HeaderSource text row.before row.info := by
  let h := packageHeader text row.before row.info
  have live : (Completion.run expression calls text row.before row.info).globals.position ≠ 0 := by
    rw [← operation.selected]
    exact Nat.ne_of_gt (Nat.zero_lt_of_lt operation.progress)
  obtain ⟨_, signed, _, present, _⟩ := Completion.accepted_arm live
  have order := readSignature_completed_order text row.before row.info signed
  have window : HeaderWindow row.before.position h.signature.header.position
      ((formalIndices h.item).map h.signature.info.parameterAt) :=
    HeaderWindow.of_offsets order.progress order.formals.span order.formals.before
  have written : ApplicationPackageRoutineFrame.routineFrame routineFrameReaders text row.before
      h.signature.info h.index h.signature.header.position = h.frame := rfl
  have states : h.signature.info.states = row.info.states := readSignature_states text row.before row.info true
  obtain ⟨_, retained, added⟩ := routineFrame_tables (calls := routineFrameReaders) rfl rfl written present
  exact ⟨signed, present, order, window, added.position.trans retained.position, states,
    routineFrame_source rfl rfl rfl (states ▸ prior.source) window written present,
    routineFrame_closed (calls := routineFrameReaders) rfl rfl prior.tables present⟩

/-- Reader typing is obtained from the same incoming row, separately from
source ordering. No whole-specification history is needed by the header. -/
theorem operation_header_domain {text : Source} {row : BodyFrame.OperationRow}
    (valid : ValidText text) (framed : ReaderFrame text row.before) (typed : row.info.Typed) :
    ReaderFrame text (packageHeader text row.before row.info).frame ∧
      (packageHeader text row.before row.info).signature.info.Typed :=
  ⟨packageHeader_frame valid framed typed,
    readSignature_completion_typed valid row.before framed row.info typed⟩

end Silver.Packages.ProtectedObjects.ActionSource
