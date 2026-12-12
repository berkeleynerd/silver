module

public import Silver.ApplicationPackageVisibleStateLayout
public import Silver.ApplicationPackageFormalLayout

@[expose] public section

namespace Silver.ApplicationPackageFrameLayout.OrdinaryState
open Compose Predicate ApplicationPackageDeclarations ApplicationPackageBodies
open ApplicationPackageObjectRows ApplicationPackageFormalStorage

set_option backward.dsimp.instances true

/-- Defining spans are unique across both scopes. Spelling need not be. -/
structure StateNames (text : Source) (states : List PackageBindings.StateDeclaration) : Prop where
  ordered : states.Pairwise (fun left right => left.name.first < right.name.first)
  names : ∀ state ∈ states,
    PackageBindings.validName (ApplicationPackageNames.metadataText text) state.name = true

theorem StateNames.empty (text : Source) : StateNames text [] :=
  ⟨.nil, by simp⟩

theorem StateNames.of_declarations {text states} (source : StateDeclarations text states) :
    StateNames text states := ⟨source.ordered, source.names⟩

theorem StateNames.name {text : Source} {info : PackageBindings.Metadata}
    (source : StateNames text info.states) {identity : Nat}
    (positive : 0 < identity) (active : identity ≤ info.states.length) :
    PackageBindings.validName (ApplicationPackageNames.metadataText text) (info.stateAt identity).name = true := by
  apply source.names
  have bound : identity - 1 < info.states.length := by omega
  simp only [PackageBindings.Metadata.stateAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem bound, Option.getD_some]
  exact List.getElem_mem bound

theorem StateNames.identity {text : Source} {info : PackageBindings.Metadata}
    (source : StateNames text info.states) {left right : Nat}
    (leftPositive : 0 < left) (leftActive : left ≤ info.states.length)
    (rightPositive : 0 < right) (rightActive : right ≤ info.states.length)
    (same : (info.stateAt left).name.first = (info.stateAt right).name.first) : left = right := by
  have l : left - 1 < info.states.length := by omega
  have r : right - 1 < info.states.length := by omega
  simp only [PackageBindings.Metadata.stateAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem l, List.getElem?_eq_getElem r, Option.getD_some] at same
  by_cases equal : left = right
  · exact equal
  · rcases Nat.lt_or_gt_of_ne equal with before | after
    · have less := source.ordered.rel_getElem_of_lt l r (by omega : left - 1 < right - 1)
      omega
    · have less := source.ordered.rel_getElem_of_lt r l (by omega : right - 1 < left - 1)
      omega

theorem StateNames.after_state {reader : BooleanElaboration.Native.Reader}
    {text : Source} {frame : ParserState} {info : PackageBindings.Metadata} {out : ObjectResult}
    (prior : StateNames text info.states) (source : StateFrame info.states frame)
    (parsed : objectStep (modelObjectCalls reader) text frame info false = out)
    (present : out.frame.position ≠ 0) : StateNames text (info.states ++ [stateDeclaration out]) := by
  have positions := parsed ▸ objectStep_positions reader text frame info false (parsed ▸ present)
  have valid := objectStep_rows reader text frame info false (parsed ▸ present)
  have named : PackageBindings.validName (ApplicationPackageNames.metadataText text) out.name = true := by
    rw [← parsed, valid.2.nameEq]
    exact valid.1
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨prior.ordered, by simp, ?_⟩
    intro old member added fresh
    cases List.mem_singleton.mp fresh
    exact Nat.lt_of_lt_of_le (source.statesBefore old member) positions.1
  · intro state member
    rcases List.mem_append.mp member with old | fresh
    · exact prior.names state old
    · cases List.mem_singleton.mp fresh
      exact named

/-- Only later ordinary states must have distinct spelling. A protected
component may have the same spelling as an ordinary state. -/
structure ScopedDeclarations (text : Source) (info : PackageBindings.Metadata) : Prop where
  origins : StateNames text info.states
  ordinary : ∀ left right, info.protectedStateCount < left → left < right → right ≤ info.states.length →
    Named.equalName text (info.stateAt left).name.first (info.stateAt left).name.after
      (info.stateAt right).name.first (info.stateAt right).name.after = false

theorem ScopedDeclarations.components {text : Source} {info : PackageBindings.Metadata} (source : StateNames text info.states)
    (complete : info.protectedStateCount = info.states.length) : ScopedDeclarations text info := by
  refine ⟨source, ?_⟩
  intro left right ordinary before active
  rw [complete] at ordinary
  omega

theorem ScopedDeclarations.of_declarations {text : Source} {info : PackageBindings.Metadata}
    (source : StateDeclarations text info.states) :
    ScopedDeclarations text info := by
  refine ⟨StateNames.of_declarations source, ?_⟩
  intro left right ordinary before active
  have l : left - 1 < info.states.length := by omega
  have r : right - 1 < info.states.length := by omega
  simpa only [PackageBindings.Metadata.stateAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem l, List.getElem?_eq_getElem r, Option.getD_some] using
    source.spelling.rel_getElem_of_lt l r (by omega : left - 1 < right - 1)

theorem ScopedDeclarations.retarget {text : Source} {before after : PackageBindings.Metadata}
    (source : ScopedDeclarations text before)
    (states : after.states = before.states) (scope : after.protectedStateCount = before.protectedStateCount) :
    ScopedDeclarations text after := by
  refine ⟨?_, ?_⟩
  · rw [states]
    exact source.origins
  · intro left right ordinary ordered active
    have known := source.ordinary left right (scope ▸ ordinary) ordered (states ▸ active)
    simpa only [PackageBindings.Metadata.stateAt, states] using known

private theorem stateAt_append {info : PackageBindings.Metadata} (added : List PackageBindings.StateDeclaration)
    {identity : Nat} (positive : 0 < identity) (active : identity ≤ info.states.length) :
    ({info with states := info.states ++ added} : PackageBindings.Metadata).stateAt identity = info.stateAt identity := by
  simp only [PackageBindings.Metadata.stateAt, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by omega : identity - 1 < info.states.length)]

private theorem stateAt_last (info : PackageBindings.Metadata) (added : PackageBindings.StateDeclaration) :
    ({info with states := info.states ++ [added]} : PackageBindings.Metadata).stateAt (info.states.length + 1) = added := by
  simp [PackageBindings.Metadata.stateAt, List.getD_eq_getElem?_getD]

private theorem ordinary_fresh {reader : BooleanElaboration.Native.Reader}
    {text : Source} {frame : ParserState} {info : PackageBindings.Metadata} {out : ObjectResult}
    (source : StateNames text info.states)
    (parsed : objectStep (modelObjectCalls reader) text frame info false = out)
    (present : out.frame.position ≠ 0) {identity : Nat}
    (ordinary : info.protectedStateCount < identity) (active : identity ≤ info.states.length) :
    Named.equalName text (info.stateAt identity).name.first (info.stateAt identity).name.after
      out.name.first out.name.after = false := by
  have positive : 0 < identity := by omega
  have rows := objectStep_rows reader text frame info false (parsed ▸ present)
  have named : PackageBindings.validName (ApplicationPackageNames.metadataText text) out.name = true := by
    rw [← parsed, rows.2.nameEq]
    exact rows.1
  have guards := (objectStep_name_guards (parsed ▸ present)).1
  simp only [ApplicationPackageNames.packageNameFresh, ApplicationPackageNames.scopedNameFresh,
    Bool.and_eq_true] at guards
  have missing := List.all_eq_true.mp guards.1.2 (identity - 1) (List.mem_range.mpr (by omega))
  have scope : decide (identity ≤ info.protectedStateCount) = false := by simp [Nat.not_le.mpr ordinary]
  simp only [Nat.sub_add_cancel positive, scope, ite_true, Bool.not_eq_true'] at missing
  have current : objectName text frame = out.name := (parsed ▸ rows.2.nameEq).symm
  rw [current] at missing
  have oldNamed := source.name positive active
  simp only [PackageBindings.sameName, ApplicationPackageNames.metadataText] at missing
  simp only [ApplicationPackageNames.metadataText] at named oldNamed
  simp only [named, oldNamed, Bool.true_and] at missing
  apply Bool.eq_false_iff.mpr
  intro same
  rw [equalName_symm same] at missing
  contradiction

theorem ScopedDeclarations.after_state {reader : BooleanElaboration.Native.Reader}
    {text : Source} {frame : ParserState} {info : PackageBindings.Metadata} {out : ObjectResult}
    (prior : ScopedDeclarations text info) (source : StateFrame info.states frame)
    (parsed : objectStep (modelObjectCalls reader) text frame info false = out)
    (present : out.frame.position ≠ 0) :
    ScopedDeclarations text {info with states := info.states ++ [stateDeclaration out]} := by
  refine ⟨prior.origins.after_state source parsed present, ?_⟩
  intro left right ordinary before active
  change info.protectedStateCount < left at ordinary
  change right ≤ (info.states ++ [stateDeclaration out]).length at active
  simp only [List.length_append, List.length_singleton] at active
  have leftActive : left ≤ info.states.length := by omega
  rw [stateAt_append _ (by omega : 0 < left) leftActive]
  by_cases old : right ≤ info.states.length
  · rw [stateAt_append _ (by omega : 0 < right) old]
    exact prior.ordinary left right ordinary before old
  · have last : right = info.states.length + 1 := by omega
    rw [last, stateAt_last]
    exact ordinary_fresh prior.origins parsed present ordinary leftActive

/-- The native ordinary object history supplies scoped spelling freshness;
no empty protected-prefix premise or semantic callable premise is required. -/
theorem stateHistory_scoped {reader : BooleanElaboration.Native.Reader} {calls : UnitCalls}
    {text : Source} {before after : UnitState} {rows : List StateObject}
    (history : StateObjects calls text before rows after)
    (original : ∀ row ∈ rows, calls.objectAt text row.before.globals row.before.info false =
      objectStep (modelObjectCalls reader) text row.before.globals row.before.info false)
    (initial : StateFrame before.info.states before.globals)
    (declarations : ScopedDeclarations text before.info) : ScopedDeclarations text after.info := by
  induction history with
  | finished => exact declarations
  | @added row following final phase chosen capacity parsed advances writable rest ih =>
    have object := (original row List.mem_cons_self).symm.trans parsed
    have present : row.object.frame.position ≠ 0 := by omega
    exact ih (fun seen member => original seen (List.mem_cons_of_mem _ member))
      (initial.after_state object present writable) (declarations.after_state initial object present)

/-- A native row cannot denote a hidden component merely by sharing its
spelling: the component's defining span is absent from both visible tables. -/
def RowsOutside (components : List PackageBindings.StateDeclaration) (rows : List Row) : Prop :=
  ∀ row ∈ rows, ∀ component ∈ components, row.first ≠ component.name.first

structure FrameOutside (components : List PackageBindings.StateDeclaration) (frame : ParserState) : Prop where
  integers : RowsOutside components (integerRows frame)
  flags : RowsOutside components (flagRows frame)

theorem RowsOutside.retain {components before after} (source : RowsOutside components before)
    (kept : after.Sublist before) : RowsOutside components after :=
  fun row member => source row (kept.subset member)

theorem FrameOutside.retain {components before after} (source : FrameOutside components before)
    (integers : (integerRows after).Sublist (integerRows before))
    (flags : (flagRows after).Sublist (flagRows before)) : FrameOutside components after :=
  ⟨source.integers.retain integers, source.flags.retain flags⟩

theorem FrameOutside.reposition {components frame} (source : FrameOutside components frame) (position : Nat) :
    FrameOutside components {frame with position} := ⟨source.integers, source.flags⟩

theorem FrameOutside.of_before {components frame}
    (integers : ∀ row ∈ integerRows frame, ∀ component ∈ components, row.first < component.name.first)
    (flags : ∀ row ∈ flagRows frame, ∀ component ∈ components, row.first < component.name.first) :
    FrameOutside components frame :=
  ⟨fun row member component included => Nat.ne_of_lt (integers row member component included),
    fun row member component included => Nat.ne_of_lt (flags row member component included)⟩

private theorem RowsOutside.install {components : List PackageBindings.StateDeclaration} {before kept : List Row}
    {fresh : Row} (source : RowsOutside components before) (retained : kept.Sublist before)
    (apart : ∀ component ∈ components, fresh.first ≠ component.name.first)
    (selected : Prop) [Decidable selected] : RowsOutside components (kept ++ (if selected then [fresh] else [])) := by
  intro row member component included
  rcases List.mem_append.mp member with old | added
  · exact source row (retained.subset old) component included
  · split at added
    · cases List.mem_singleton.mp added
      exact apart component included
    · contradiction

theorem FrameOutside.after_object {reader : BooleanElaboration.Native.Reader}
    {text : Source} {frame : ParserState} {info : PackageBindings.Metadata} {out : ObjectResult}
    {localObject : Bool} {components : List PackageBindings.StateDeclaration}
    (source : FrameOutside components frame)
    (earlier : ∀ component ∈ components, component.name.first < frame.position)
    (parsed : objectStep (modelObjectCalls reader) text frame info localObject = out)
    (present : out.frame.position ≠ 0) : FrameOutside components out.frame := by
  have positions := parsed ▸ objectStep_positions reader text frame info localObject (parsed ▸ present)
  obtain ⟨stored, integers, flags⟩ := objectStep_storage parsed present
  have apart : ∀ component ∈ components, (reference out.name).first ≠ component.name.first :=
    fun component included => Nat.ne_of_gt (Nat.lt_of_lt_of_le (earlier component included) positions.1)
  constructor
  · rw [stored.integers]
    exact source.integers.install (integers.map _) apart _
  · rw [stored.flags]
    exact source.flags.install (flags.map _) apart _

theorem stateHistory_outside {reader : BooleanElaboration.Native.Reader} {calls : UnitCalls}
    {text : Source} {before after : UnitState} {rows : List StateObject}
    {components : List PackageBindings.StateDeclaration}
    (history : StateObjects calls text before rows after)
    (original : ∀ row ∈ rows, calls.objectAt text row.before.globals row.before.info false =
      objectStep (modelObjectCalls reader) text row.before.globals row.before.info false)
    (initial : FrameOutside components before.globals)
    (earlier : ∀ component ∈ components, component.name.first < before.globals.position) :
    FrameOutside components after.globals ∧
      ∀ component ∈ components, component.name.first < after.globals.position := by
  induction history with
  | finished => exact ⟨initial, earlier⟩
  | @added row following final phase chosen capacity parsed advances writable rest ih =>
    have object := (original row List.mem_cons_self).symm.trans parsed
    exact ih (fun seen member => original seen (List.mem_cons_of_mem _ member))
      (initial.after_object earlier object (by omega))
      (fun component included => Nat.lt_trans (earlier component included) advances)

/-- Formal installation preserves absence of component spans when the
accepted header places its defining names after the component declarations. -/
theorem FrameOutside.stored {components : List PackageBindings.StateDeclaration} {before after : ParserState}
    {formals : List PackageBindings.Formal} (source : FrameOutside components before)
    (installed : Stored before after formals)
    (apart : ∀ formal ∈ formals, ∀ component ∈ components, formal.bodyName.first ≠ component.name.first) :
    FrameOutside components after := by
  obtain ⟨integers, flags, intRefs, flagRefs, intTable, flagTable⟩ := installed.references
  have refs : RowsOutside components (references formals) := by
    intro row member component included
    obtain ⟨formal, selected, rfl⟩ := List.mem_map.mp member
    exact apart formal selected component included
  constructor
  · intro row member component included
    rw [intTable] at member
    rcases List.mem_append.mp member with old | added
    · exact source.integers row old component included
    · exact refs row (intRefs.subset added) component included
  · intro row member component included
    rw [flagTable] at member
    rcases List.mem_append.mp member with old | added
    · exact source.flags row old component included
    · exact refs row (flagRefs.subset added) component included

private theorem FrameOutside.entryFrame {components : List PackageBindings.StateDeclaration}
    {frame : ParserState} {calls : ApplicationPackageRoutineFrame.Calls}
    (source : FrameOutside components frame)
    (body : calls.bodyEnvironment = ScalarExpression.bodyEnvironment) (position : Nat) :
    FrameOutside components (ApplicationPackageRoutineFrame.entryFrame calls frame position) := by
  have integers : integerRows (ApplicationPackageRoutineFrame.entryFrame calls frame position) = integerRows frame := by
    simp [integerRows, ApplicationPackageRoutineFrame.entryFrame, body, ScalarExpression.bodyEnvironment,
      List.map_map, Function.comp_def]
  have flags : flagRows (ApplicationPackageRoutineFrame.entryFrame calls frame position) = flagRows frame := by
    simp only [flagRows, ApplicationPackageRoutineFrame.entryFrame, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro row _
    cases mutable : row.mutable <;> simp [ApplicationPackageRoutineFrame.forgetMutable, mutable]
  constructor
  · rw [integers]
    exact source.integers
  · rw [flags]
    exact source.flags

theorem FrameOutside.routineFrame {calls : ApplicationPackageRoutineFrame.Calls}
    (body : calls.bodyEnvironment = ScalarExpression.bodyEnvironment)
    (hide : calls.hideOuter = ApplicationPackageFrames.hideOuter)
    (append : calls.appendFormal = ApplicationPackageDeclarations.appendFormal)
    {text : Source} {globals after : ParserState} {info : PackageBindings.Metadata} {routine position : Nat}
    {components : List PackageBindings.StateDeclaration} (source : FrameOutside components globals)
    (earlier : ∀ component ∈ components, component.name.first < globals.position)
    (window : HeaderWindow globals.position position ((formalIndices (info.routineAt routine)).map info.parameterAt))
    (parsed : ApplicationPackageRoutineFrame.routineFrame calls text globals info routine position = after)
    (present : after.position ≠ 0) : FrameOutside components after := by
  obtain ⟨hidden, retained, added⟩ := routineFrame_tables hide append parsed present
  have entered := source.entryFrame body position
  have kept : FrameOutside components hidden := entered.retain (retained.integers.map _) (retained.flags.map _)
  apply kept.stored added
  intro formal member component included
  exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (earlier component included)
    (window.entries formal ((chosen_sublist false info _).subset member)).1)

theorem FrameOutside.localHistory {reader : BooleanElaboration.Native.Reader} {calls : CompletionCalls}
    {text : Source} {info : PackageBindings.Metadata} {item : PackageBindings.Routine}
    {before after : InitializationFrame} {rows : List LocalObject} {components : List PackageBindings.StateDeclaration}
    (history : LocalObjects calls text info item before rows after)
    (original : ∀ row ∈ rows, calls.objectAt text row.before.frame info true =
      objectStep (modelObjectCalls reader) text row.before.frame info true)
    (initial : FrameOutside components before.frame)
    (earlier : ∀ component ∈ components, component.name.first < before.frame.position) :
    FrameOutside components after.frame := by
  induction history with
  | finished => exact initial
  | @added row final following atBegin apart parsed advanced rest ih =>
    have object := (original row List.mem_cons_self).symm.trans parsed
    exact ih (fun seen member => original seen (List.mem_cons_of_mem _ member))
      (initial.after_object earlier object (by omega))
      (fun component included => Nat.lt_trans (earlier component included) advanced)

end Silver.ApplicationPackageFrameLayout.OrdinaryState
