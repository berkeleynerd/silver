module

public import Silver.ProtectedActionEntrySources
public import Silver.ProtectedActionLocalInvocation
public import Silver.ProtectedPackageReaderTypes
public import Silver.ScalarWorkerPackageGlobalPrefix
public import Silver.ApplicationPackageRoutineResults
public import Silver.ProcedureNameIdentity

@[expose] public section
noncomputable section

/-! Structural sources for every current protected completion. The specification
supplies scoped component names and declared formal modes. The actual body
history preserves declaration fields, so final metadata validation supplies
interface domains without a callable-semantics premise. -/
namespace Silver.Packages.ProtectedObjects.Specification
open Compose Compose.Expressions PackageBindings ApplicationPackageDeclarations
open ApplicationPackageNames ApplicationPackageBodies ApplicationPackageObjectRows
open ApplicationPackageFrameLayout

private structure ComponentNames (text : Source) (states : List PackageBindings.StateDeclaration) : Prop where
  names : ∀ state ∈ states, validName (metadataText text) state.name = true
  spelling : states.Pairwise (fun left right =>
    Named.equalName text left.name.first left.name.after right.name.first right.name.after = false)

private theorem component_name_guards {reader text frame info}
    (present : (readComponent reader text frame info).frame.position ≠ 0) :
    validName (metadataText text) (readComponent reader text frame info).name = true ∧
      scopedNameFresh text info (readComponent reader text frame info).name true = true := by
  dsimp only [readComponent] at present
  split at present
  · exact False.elim (present rfl)
  · rename_i allowed
    let name := objectName text frame
    let colon := tokenAfter text name.after (.symbol ":")
    let constant := tokenAfter text colon (.word "constant")
    let seed : ObjectResult :=
      {invalidObject with name, frame := ApplicationPackageFrames.hideOuter text frame info name}
    change (objectTyped (modelObjectCalls reader) text frame info name.first name.after
      colon constant false seed).frame.position ≠ 0 at present
    have same : readComponent reader text frame info =
        objectTyped (modelObjectCalls reader) text frame info name.first name.after colon constant false seed :=
      ite_eq_right allowed
    have guards : validName (metadataText text) name = true ∧ colon ≠ 0 ∧
        scopedNameFresh text info name true = true := by
      change ¬((!PackageBindings.validName (metadataText text) name || decide (colon = 0) ||
        !scopedNameFresh text info name true) = true) at allowed
      simpa only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or,
        Bool.not_eq_false, and_assoc] using allowed
    have rows := objectTyped_rows reader text frame info name.first name.after colon constant false seed rfl present
    rw [same, rows.nameEq]
    exact ⟨guards.1, guards.2.2⟩

private theorem ComponentNames.append {reader text frame info}
    (prior : ComponentNames text info.states)
    (scope : info.states.length ≤ info.protectedStateCount)
    (present : (readComponent reader text frame info).frame.position ≠ 0) :
    ComponentNames text (info.states ++ [stateDeclaration (readComponent reader text frame info)]) := by
  let object := readComponent reader text frame info
  have guards := component_name_guards present
  constructor
  · intro state member
    rcases List.mem_append.mp member with old | fresh
    · exact prior.names state old
    · cases List.mem_singleton.mp fresh
      exact guards.1
  · apply List.pairwise_append.mpr
    refine ⟨prior.spelling, by simp, ?_⟩
    intro old member added fresh
    cases List.mem_singleton.mp fresh
    obtain ⟨offset, inside, selected⟩ := List.mem_iff_getElem.mp member
    have freshName := guards.2
    simp only [scopedNameFresh, Bool.and_eq_true] at freshName
    have absent := List.all_eq_true.mp freshName.1.2 offset (List.mem_range.mpr inside)
    have protectedIndex : decide (offset + 1 ≤ info.protectedStateCount) = true :=
      decide_eq_true (by omega)
    simp only [protectedIndex, ite_true, Bool.not_eq_true'] at absent
    have oldAt : info.stateAt (offset + 1) = old := by
      simp only [Metadata.stateAt, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem inside, Option.getD_some, selected]
    rw [oldAt] at absent
    have different : PackageBindings.sameName (metadataText text) object.name old.name = false := absent
    have currentName : PackageBindings.validName (metadataText text) object.name = true := guards.1
    have oldName := prior.names old member
    change Named.equalName text old.name.first old.name.after object.name.first object.name.after = false
    apply Bool.eq_false_iff.mpr
    intro same
    have matching : PackageBindings.sameName (metadataText text) object.name old.name = true := by
      change (PackageBindings.validName (metadataText text) object.name &&
        PackageBindings.validName (metadataText text) old.name &&
        Named.equalName text object.name.first object.name.after old.name.first old.name.after) = true
      rw [currentName, oldName]
      exact Predicate.equalName_symm same
    rw [matching] at different
    contradiction

private theorem component_names {reader text before objects result}
    (history : ComponentReads reader text before objects result)
    (prior : ComponentNames text before.info.states)
    (scope : before.info.states.length ≤ before.info.protectedStateCount)
    (accepted : result.exports.position ≠ 0) : ComponentNames text result.info.states := by
  induction history with
  | rejected => exact False.elim (accepted rfl)
  | @finished state result step =>
    dsimp only [componentStep] at step
    split at step
    · cases step
      dsimp only [finish, finishWith]
      split <;> exact prior
    · split at step <;> try contradiction
      split at step <;> contradiction
  | @next state following objects result step _ ih =>
    obtain ⟨_, _, moved, frame, _, states, count⟩ := accepted_component step
    have present : (readComponent reader text state.inner state.info).frame.position ≠ 0 := by
      have live := Nat.ne_of_gt (Nat.zero_lt_of_lt moved)
      rwa [frame] at live
    apply ih
    · rw [states]
      exact prior.append scope present
    · exact Nat.le_of_eq count.symm
    · exact accepted

private theorem declaration_entry_empty {text frame info entry}
    (entered : start text frame info = .next entry) : entry.info.states = [] := by
  dsimp only [start] at entered
  split at entered
  · contradiction
  · rename_i allowed
    cases entered
    simp only [not_or] at allowed
    have empty : info.states.length = 0 := by omega
    simpa only [List.length_eq_zero_iff] using empty

theorem DeclarationHistory.component_declarations {reader text frame info result}
    (history : DeclarationHistory reader text frame info result)
    (accepted : result.exports.position ≠ 0) : StateDeclarations text result.info.states := by
  have empty := history.members.states.trans (declaration_entry_empty history.entered)
  have names := component_names history.components
    (show ComponentNames text history.privatePart.info.states from by rw [empty]; exact ⟨by simp, by simp⟩)
    (by rw [empty]; exact Nat.zero_le _) accepted
  exact ⟨(history.positions accepted).ordered, names.names, names.spelling⟩

/-- Only components of this singleton share this spelling invariant. Public
constants remain in their own scope and may have the same spelling. -/
theorem PackageHistory.component_declarations {reader text info result}
    (history : PackageHistory reader text info result) : StateDeclarations text result.info.states := by
  cases history.origin with
  | ordinary _ empty => rw [empty]; exact StateDeclarations.empty text
  | declared witness =>
    have states := congrArg CellHistory.Fields.states witness.preserved
    change result.info.states = (read reader text witness.before.exports witness.before.info).info.states at states
    rw [states]
    exact witness.declaration.component_declarations witness.accepted

private def MemberModes : Step State State → Prop
  | .rejected info => DeclaredFormalModes info
  | .finished state | .next state => DeclaredFormalModes state.info

private def ComponentModes : Step State SpecificationResult → Prop
  | .rejected info => DeclaredFormalModes info
  | .finished result => DeclaredFormalModes result.info
  | .next state => DeclaredFormalModes state.info

private theorem component_step_modes (reader : BooleanElaboration.Native.Reader)
    (text : Source) (state : State) (known : DeclaredFormalModes state.info) :
    ComponentModes (componentStep (modelReaders reader) text state) := by
  dsimp only [componentStep, finish, finishWith]
  repeat' first | exact known | split

private theorem components_modes (reader : BooleanElaboration.Native.Reader)
    (text : Source) (state : State) (known : DeclaredFormalModes state.info) :
    DeclaredFormalModes (readComponents reader text state).info := by
  have next := component_step_modes reader text state known
  cases chosen : componentStep (modelReaders reader) text state with
  | rejected info => rw [chosen] at next; rw [readComponents, chosen]; exact next
  | finished result => rw [chosen] at next; rw [readComponents, chosen]; exact next
  | next following =>
    rw [chosen] at next
    rw [readComponents, chosen]
    exact components_modes reader text following next
termination_by text.length + 1 - state.inner.position
decreasing_by
  obtain ⟨advance, bound⟩ := component_progress (reader := reader) ‹_›
  omega

private theorem member_step_modes (reader : BooleanElaboration.Native.Reader)
    (text : Source) (state : State) (known : DeclaredFormalModes state.info) :
    MemberModes (signatureStep (modelReaders reader) text state) := by
  have signed := (readMemberSignature_exec text state.inner state.info).formal_modes known
  dsimp only [signatureStep]
  repeat' first | exact known | exact signed | split

private theorem members_modes (reader : BooleanElaboration.Native.Reader)
    (text : Source) (state : State) (known : DeclaredFormalModes state.info) :
    DeclaredFormalModes (readMembers reader text state).info := by
  have next := member_step_modes reader text state known
  cases chosen : signatureStep (modelReaders reader) text state with
  | rejected info => rw [chosen] at next; rw [readMembers, chosen]; exact next
  | finished privatePart =>
    rw [chosen] at next
    rw [readMembers, chosen]
    exact components_modes reader text privatePart next
  | next following =>
    rw [chosen] at next
    rw [readMembers, chosen]
    exact members_modes reader text following next
termination_by text.length + 1 - state.inner.position
decreasing_by
  obtain ⟨advance, bound⟩ := member_progress (reader := reader) ‹_›
  omega

private theorem protected_modes (reader : BooleanElaboration.Native.Reader)
    (text : Source) (frame : ParserState) (info : Metadata) (known : DeclaredFormalModes info) :
    DeclaredFormalModes (read reader text frame info).info := by
  have started : MemberModes (start text frame info) := by
    dsimp only [start]
    split <;> exact known
  cases chosen : start text frame info with
  | rejected partialInfo =>
    rw [chosen] at started
    rw [read, chosen]
    exact started
  | finished state =>
    rw [chosen] at started
    rw [read, chosen]
    exact members_modes reader text state started
  | next state =>
    rw [chosen] at started
    rw [read, chosen]
    exact members_modes reader text state started

private def PackageModes : SpecificationStep → Prop
  | .returned result => DeclaredFormalModes result.info
  | .ready state | .next state => DeclaredFormalModes state.info

private def PackageStartModes : SpecificationStart → Prop
  | .returned result => DeclaredFormalModes result.info
  | .loop state => DeclaredFormalModes state.info

private theorem ordinary_step_modes (reader : BooleanElaboration.Native.Reader)
    (text : Source) (state : SpecificationState) (known : DeclaredFormalModes state.info) :
    PackageModes (specificationStep (modelSpecificationCalls reader) text state) := by
  have signed := readSignature_formal_modes text state.exports state.info false known
  dsimp only [specificationStep, specificationRoutine, specificationSubtype, specificationObject,
    appendExport, continueSpecification]
  repeat' first | exact known | exact signed | split

private theorem package_step_modes (reader : BooleanElaboration.Native.Reader)
    (text : Source) (state : SpecificationState) (known : DeclaredFormalModes state.info) :
    PackageModes (packageStep reader text state) := by
  have nested := protected_modes reader text state.exports state.info known
  dsimp only [packageStep]
  split
  · exact known
  · split
    · dsimp only [protectedItem, continueSpecification]
      repeat' first | exact nested | split
    · split
      · exact known
      · exact ordinary_step_modes reader text state known

private theorem package_loop_modes (reader : BooleanElaboration.Native.Reader)
    (text : Source) (state : SpecificationState) (known : DeclaredFormalModes state.info) :
    DeclaredFormalModes (packageLoop reader text state).info := by
  have next := package_step_modes reader text state known
  cases chosen : packageStep reader text state with
  | returned result => rw [chosen] at next; rw [packageLoop, chosen]; exact next
  | ready last =>
    rw [chosen] at next
    rw [packageLoop, chosen]
    dsimp only [finishSpecification]
    split <;> exact next
  | next following =>
    rw [chosen] at next
    rw [packageLoop, chosen]
    exact package_loop_modes reader text following next
termination_by text.length + 1 - state.exports.position
decreasing_by
  obtain ⟨advance, bound⟩ := package_step_progress (reader := reader) ‹_›
  omega

private theorem package_start_modes (calls : SpecificationCalls) (text : Source)
    (info : Metadata) (known : DeclaredFormalModes info) :
    PackageStartModes (specificationStart calls text info) := by
  dsimp only [specificationStart]
  repeat' first | exact known | split

/-- The actual current specification establishes formal modes through its
protected member signatures and ordinary declarations. Final metadata alone
does not provide the input-only function-formal condition. -/
theorem readPackage_formal_modes (reader : BooleanElaboration.Native.Reader)
    (text : Source) (info : Metadata) (known : DeclaredFormalModes info) :
    DeclaredFormalModes (readPackage reader text info).info := by
  have started := package_start_modes (modelSpecificationCalls reader) text info known
  cases chosen : specificationStart (modelSpecificationCalls reader) text info with
  | returned result =>
    rw [chosen] at started
    rw [readPackage, chosen]
    exact started
  | loop state =>
    rw [chosen] at started
    rw [readPackage, chosen]
    exact package_loop_modes reader text state started

end Silver.Packages.ProtectedObjects.Specification

namespace Silver.Packages.ProtectedObjects.ActionSource
open Compose Compose.Expressions PackageBindings ApplicationPackageDeclarations ApplicationPackageBodies
open ApplicationPackageNames ApplicationPackageFrameLayout

private theorem canonical_append (text rest : Source) {first after : Nat}
    (positive : 0 < first) (ordered : first < after) (bounded : after ≤ text.length + 1) :
    Named.canonicalName (text ++ rest) first after = Named.canonicalName text first after := by
  unfold Named.canonicalName Named.span Cursor.remaining
  rw [List.drop_append_of_le_length (by omega : first - 1 ≤ text.length)]
  rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]

private theorem component_entry_names {text info before rows after}
    (history : BodyFrame.Frames (BodyFrame.componentFrame text info) before rows after) :
    ∀ cell ∈ rows, validName (metadataText text) cell.name = true := by
  induction history with
  | nil => simp
  | cons read _ ih =>
    intro cell member
    rcases List.mem_cons.mp member with rfl | old
    · obtain ⟨_, entered, _⟩ := Option.bind_eq_some_iff.mp read
      exact (BodyFrame.memberFrame_read entered).1
    · exact ih cell old

private theorem frame_positions {α : Type} {step : ParserState → α → Option ParserState}
    {before rows after} (history : BodyFrame.Frames step before rows after)
    (preserves : ∀ frame item next, step frame item = some next → next.position = frame.position) :
    after.position = before.position := by
  induction history with
  | nil => rfl
  | cons read _ ih => exact ih.trans (preserves _ _ _ read)

theorem entry_cursor {text outer info saved inner}
    (entry : BodyFrame.Entry text outer info saved inner) :
    inner.position = tokenAfter text (BodyFrame.headerName text outer.position).after (.word "is") := by
  obtain ⟨hidden, members, cells⟩ := entry.frames
  exact (frame_positions cells (fun _ _ _ read => (BodyFrame.componentFrame_read read).1)).trans
    (frame_positions members (fun _ _ _ read => (BodyFrame.memberFrame_read read).2.2.1))

/-- Component spelling is read on the specification prefix, whose bytes are
unchanged in the body. Body entry independently checks every component name. -/
theorem entry_declarations {specText text outer info saved inner}
    (entry : BodyFrame.Entry text outer info saved inner)
    (source : StateDeclarations specText info.states) (prefixOf : specText <+: text) :
    StateDeclarations text saved.states := by
  have states : saved.states = info.states := entry.name ▸ rfl
  have count : saved.protectedStateCount = saved.states.length := by rw [entry.name]; exact entry.components.2
  obtain ⟨hidden, members, cells⟩ := entry.frames
  have named := component_entry_names cells
  rw [componentRows_eq_states count] at named
  refine ⟨by simpa only [states] using source.ordered, named, ?_⟩
  rw [states]
  obtain ⟨rest, rfl⟩ := prefixOf
  apply List.Pairwise.imp_of_mem _ source.spelling
  intro left right leftMember rightMember different
  have left := (ApplicationPackageNames.Native.validName_domain (source.names left leftMember)).2
  have right := (ApplicationPackageNames.Native.validName_domain (source.names right rightMember)).2
  apply Bool.eq_false_iff.mpr
  intro same
  have longer {after : Nat} (bound : after ≤ specText.length + 1) :
      after ≤ (specText ++ rest).length + 1 := by simp only [List.length_append]; omega
  have spelling := (Named.equalName_iff _ _ _ _ _ left.1 (Nat.le_of_lt left.2.1) (longer left.2.2)
    right.1 (Nat.le_of_lt right.2.1) (longer right.2.2)).mp same
  rw [canonical_append specText rest left.1 left.2.1 left.2.2,
    canonical_append specText rest right.1 right.2.1 right.2.2] at spelling
  have old := (Named.equalName_iff _ _ _ _ _ left.1 (Nat.le_of_lt left.2.1) left.2.2
    right.1 (Nat.le_of_lt right.2.1) right.2.2).mpr spelling
  rw [different] at old
  contradiction

end Silver.Packages.ProtectedObjects.ActionSource

namespace Silver.Packages.ProtectedObjects.ActionSource
open Compose Compose.Expressions PackageBindings ApplicationPackageDeclarations ApplicationPackageBodies
open ApplicationPackageFrameLayout
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

/-- Declaration fields survive current completion. Body spans, summaries and
the appended ordinary state suffix are deliberately absent from this record. -/
structure DeclarationTables (before after : Metadata) : Prop where
  exports : after.exports = before.exports
  parameters : after.parameters.map formalDeclaration = before.parameters.map formalDeclaration
  routines : after.routines.map routineDeclaration = before.routines.map routineDeclaration

theorem DeclarationTables.refl (info : Metadata) : DeclarationTables info info := ⟨rfl, rfl, rfl⟩

theorem DeclarationTables.trans {before middle after}
    (first : DeclarationTables before middle) (second : DeclarationTables middle after) :
    DeclarationTables before after :=
  ⟨second.exports.trans first.exports, second.parameters.trans first.parameters,
    second.routines.trans first.routines⟩

private theorem completion_declarations {expression calls text frame info}
    (present : (Completion.run expression calls text frame info).globals.position ≠ 0) :
    DeclarationTables info (Completion.run expression calls text frame info).info := by
  have tables := (Completion.accepted_tables present).2.2.2.1
  refine ⟨?_, tables.declared, tables.routineDeclarations⟩
  obtain ⟨_, _, _, _, result, _, installed⟩ := Completion.accepted_arm present
  rw [installed]
  have kept := congrArg Metadata.exports (readSignature_exec text frame info true).retains_fields
  change (readSignature text frame info true).info.exports = info.exports
  simpa only [SignatureStates.unchangedFields] using kept

private theorem completions_declarations {expression calls text frame info rows result}
    (history : BodyFrame.Completions (Completion.step expression calls) text frame info rows result)
    (present : result.globals.position ≠ 0) : DeclarationTables info result.info := by
  induction history with
  | done => exact .refl _
  | rejected => exact False.elim (present rfl)
  | next inside moved _ ih =>
    have live := Nat.ne_of_gt (Nat.zero_lt_of_lt moved)
    exact (completion_declarations live).trans (ih present)

theorem body_declarations {expression calls text frame info result}
    (body : BodyFrame.BodyRead (Completion.step expression calls) text frame info result) :
    DeclarationTables info result.info := by
  obtain ⟨saved, inner, rows, ended, entry, history, live, _, _, _, metadata, _, _⟩ := body.source
  have initial : DeclarationTables info saved := by rw [entry.name]; exact ⟨rfl, rfl, rfl⟩
  have finished := initial.trans (completions_declarations history live)
  rw [metadata]
  exact ⟨finished.exports, finished.parameters, finished.routines⟩

theorem objects_declarations {calls text before rows after}
    (history : StateObjects calls text before rows after) : DeclarationTables before.info after.info := by
  induction history with
  | finished => exact .refl _
  | added _ _ _ _ _ _ _ ih => exact ⟨ih.exports, ih.parameters, ih.routines⟩

private theorem routines_declarations {base : UnitCalls} {expression : RunExpression} {calls : Completion.Calls}
    {text before rows result}
    (history : RoutineHistory {base with completionAt := Completion.run expression calls} text before rows result) :
    DeclarationTables before.info result.info := by
  induction history with
  | finished phase allRead footer =>
    dsimp only [unitStep] at footer
    cases footer
    exact .refl _
  | @added row later result phase pending parsed advanced _ ih =>
    change Completion.run expression calls text row.before.globals row.before.info = row.result at parsed
    have live : (Completion.run expression calls text row.before.globals row.before.info).globals.position ≠ 0 := by
      rw [parsed]
      exact Nat.ne_of_gt (Nat.zero_lt_of_lt advanced)
    have current := completion_declarations live
    rw [parsed] at current
    exact current.trans ih

private theorem header_declarations (calls : UnitCalls) (locals : ApplicationNative.Locals) :
    DeclarationTables (locals .metadata "info")
      ((ApplicationPackageUnit.Native.prefixStep calls
        (ApplicationPackageUnit.Native.initializedLocals calls locals)).locals .metadata "info") := by
  rw [ApplicationPackageUnit.Native.prefixStep_info]
  split <;> simp only [(ApplicationPackageUnit.Native.initializedLocals_fields calls locals).2.1] <;>
    exact ⟨rfl, rfl, rfl⟩

private theorem history_declarations {base expression completion locals result}
    (history : PackageUnit.History base expression completion locals result) :
    DeclarationTables (locals .metadata "info") result.info := by
  have suffix := (objects_declarations history.suffix.declarations).trans
    (routines_declarations history.suffix.completions)
  rcases history.route with ⟨_, ordinary⟩ | ⟨_, body, declared⟩
  · rw [ordinary] at suffix
    exact (header_declarations _ _).trans suffix
  · rw [declared] at suffix
    exact ((header_declarations _ _).trans (body_declarations body)).trans suffix

theorem start_declarations {calls text exports info state}
    (entered : startUnit calls text exports info = .continued state) : DeclarationTables info state.info := by
  dsimp only [startUnit] at entered
  split at entered
  · contradiction
  · split at entered
    · contradiction
    · cases entered
      exact ⟨rfl, rfl, rfl⟩

/-- Every actual successful operation carries the same source properties to
the next private frame. Its reader domain is the current completion contract. -/
theorem operation_routine_sources {expression calls specText constants text row}
    (operation : Completion.Operation expression calls text row)
    (domain : BodyFrame.CompletionDomain (Completion.step expression calls).read text)
    (prior : RoutineSources specText constants text row.before row.info) :
    RoutineSources specText constants text row.result.globals row.result.info := by
  have live : (Completion.run expression calls text row.before row.info).globals.position ≠ 0 := by
    rw [← operation.selected]
    exact Nat.ne_of_gt (Nat.zero_lt_of_lt operation.progress)
  have typed := domain row.before row.info prior.reader prior.typed live
  change ReaderFrame text (Completion.run expression calls text row.before row.info).globals ∧
    (Completion.run expression calls text row.before row.info).info.Typed at typed
  have tables := completion_declarations live
  rw [← operation.selected] at typed tables
  have states := (operation_frame_fields operation).2
  refine ⟨operation_frame_source operation prior.frame, typed.1, typed.2,
    Nat.lt_trans prior.separated operation.progress, ?_, ?_,
    prior.declared.of_declarations tables.parameters tables.routines,
    prior.interfaces.of_declarations tables.parameters tables.routines, ?_⟩
  · rw [states]
    exact prior.declarations
  · rw [states]
    exact prior.bounds
  · intro item member
    rw [tables.exports] at member
    exact Nat.lt_trans (prior.exports item member) operation.progress

/-- The row list is the actual protected completion history. A rejected tail
is excluded by its final cursor, and no executable-prefix premise is added. -/
theorem completion_routine_sources {expression calls specText constants text before info rows final}
    (history : BodyFrame.Completions (Completion.step expression calls) text before info rows final)
    (domain : BodyFrame.CompletionDomain (Completion.step expression calls).read text)
    (prior : RoutineSources specText constants text before info) (positive : final.globals.position ≠ 0) :
    RoutineSources specText constants text final.globals final.info ∧
      ∀ row ∈ rows, RoutineSources specText constants text row.before row.info := by
  induction history with
  | done => exact ⟨prior, by simp⟩
  | rejected => exact False.elim (positive rfl)
  | @next before info rows final inside moved _ ih =>
    have operation : Completion.Operation expression calls text
        ⟨before, info, (Completion.step expression calls).read text before info⟩ :=
      Completion.operation_of_row inside rfl moved
    have next := operation_routine_sources operation domain prior
    obtain ⟨last, later⟩ := ih next positive
    refine ⟨last, ?_⟩
    intro row member
    rcases List.mem_cons.mp member with rfl | old
    · exact prior
    · exact later row old

end Silver.Packages.ProtectedObjects.ActionSource

namespace Silver.ApplicationAdmission.Current
open Compose Compose.Expressions PackageBindings ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageFrameLayout ApplicationPackageRoutineResults
open Packages.ProtectedObjects ActionSource ScalarFunctions.Initializers

theorem ParsedPackage.native_domains {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) (valid : sources.Valid) :
    parsed.specification.info.Typed ∧ ReaderFrame (sources.prefix .packageBody) parsed.specification.exports ∧
      parsed.body.info.Typed := by
  have specification := Specification.readPackage_typed reader
    (specification_prefix_valid sources valid .packageSpecification) {units := sources.units}
    (specification_seed_typed sources valid.1)
  rw [parsed.specified] at specification
  have exports : ReaderFrame (sources.prefix .packageBody) parsed.specification.exports :=
    ⟨specification.2.typed, parsed.bodyState⟩
  have final := PackageReaders.readUnit_typed file length reader cells base ambient
    (sources.prefix .packageBody) parsed.specification.exports parsed.specification.info
    (specification_prefix_valid sources valid .packageBody) exports specification.1
    (by rw [parsed.parsed]; exact parsed.bodyAccepted)
  rw [parsed.parsed] at final
  exact ⟨specification.1, exports, final⟩

/-- The complete current body preserves the specification's declaration
tables, including across the protected pass and later ordinary state objects. -/
theorem ParsedPackage.declaration_tables {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) :
    DeclarationTables parsed.specification.info parsed.body.info :=
  ActionSource.history_declarations parsed.history

/-- All nine source fields at the actual private entry come from the Current
reader and its accepted histories. Final metadata supplies only declaration
domains and bounds; function formal modes are derived from signature reading. -/
theorem ParsedPackage.action_routine_sources {reader file length cells base ambient calls sources result saved inner}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) (valid : sources.Valid)
    (entry : BodyFrame.Entry (sources.prefix .packageBody) parsed.actionOuter.globals
      parsed.actionOuter.info saved inner) :
    RoutineSources (sources.prefix .packageSpecification) parsed.specification.exports.scalarNames
      (sources.prefix .packageBody) inner saved := by
  have domains := parsed.native_domains valid
  have bodyValid := specification_prefix_valid sources valid .packageBody
  have outerDomain := unitReaders_entry_domain reader (PackageReaders.completion file length reader cells base)
    bodyValid parsed.specification.exports domains.2.1 parsed.specification.info domains.1
    parsed.action_outer_started
  have entered := entry.domain bodyValid outerDomain.frame outerDomain.metadata
  obtain ⟨outerStates, _, separate, bounded⟩ := parsed.action_outer_source valid
  have savedStates : saved.states = parsed.specification.info.states :=
    (show saved.states = parsed.actionOuter.info.states from entry.name ▸ rfl).trans outerStates
  have initialTables := (ActionSource.start_declarations parsed.action_outer_started).trans
    (show DeclarationTables parsed.actionOuter.info saved from by rw [entry.name]; exact ⟨rfl, rfl, rfl⟩)
  have allTables := parsed.declaration_tables
  have complete := parsed.complete
  simp only [completeMetadata, Bool.and_eq_true] at complete
  have metadata := complete.1.1.1
  have finalInterfaces := InterfaceDomains.of_metadata domains.2.2 metadata
  have declared : DeclaredFormalModes parsed.specification.info := by
    rw [← parsed.specified]
    exact Specification.readPackage_formal_modes reader (sources.prefix .packageSpecification) _
      (by intro routine member; cases member)
  have header := entry_header_progress entry bounded
  have cursor : (sources.prefix .packageSpecification).length < inner.position := by
    rw [entry_cursor entry]
    exact Nat.lt_trans separate header.1
  have source : StateDeclarations (sources.prefix .packageSpecification) parsed.actionOuter.info.states := by
    rw [outerStates]
    exact parsed.specificationHistory.component_declarations
  have units : parsed.body.info.units = sources.units := by
    change parsed.body.info.units = sources.units
    have retained := parsed.history.units
    change parsed.body.info.units = parsed.specification.info.units at retained
    rw [retained, ← parsed.specified]
    exact Specification.readPackage_units reader (sources.prefix .packageSpecification) {units := sources.units}
  refine ⟨parsed.action_frame_source valid entry, entered.1, entered.2, cursor,
    OrdinaryState.StateNames.of_declarations
      (entry_declarations entry source (PackageNoCalls.specification_body_prefix valid)), ?_,
    declared.of_declarations initialTables.parameters initialTables.routines,
    finalInterfaces.of_declarations (initialTables.parameters.trans allTables.parameters.symm)
      (initialTables.routines.trans allTables.routines.symm), ?_⟩
  · intro state member
    apply state_bounds_of_metadata metadata state
    rw [parsed.states]
    exact List.mem_append_left _ (savedStates ▸ member)
  · intro item member
    have finalMember : item ∈ parsed.body.info.exports := by
      rw [allTables.exports, ← initialTables.exports]
      exact member
    have before := metadata_exports_before_body metadata item finalMember
    rw [units] at before
    have specLength := sources.prefix_length valid .packageSpecification
    have joined := valid.2.2.2.1
    have span := sources.span_bounds valid .packageSpecification
    omega

/-- Every reached protected operation receives RoutineSources from the
actual accepted package, its private entry and the current completion domain.
No ordinary specification trace, callable semantics or global spelling
restriction is an input to this construction. -/
theorem ParsedPackage.action_row_sources {reader file length cells base ambient calls sources result saved inner rows final}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) (valid : sources.Valid)
    (entry : BodyFrame.Entry (sources.prefix .packageBody) parsed.actionOuter.globals
      parsed.actionOuter.info saved inner)
    (history : BodyFrame.Completions
      (Completion.step (MainPhysical.expression file) (PackageReaders.completionCalls file length reader cells base))
      (sources.prefix .packageBody) inner saved rows final)
    (positive : final.globals.position ≠ 0) :
    ∀ row ∈ rows, RoutineSources (sources.prefix .packageSpecification) parsed.specification.exports.scalarNames
      (sources.prefix .packageBody) row.before row.info := by
  have domain := PackageReaders.completion_domain file length reader cells base
    (specification_prefix_valid sources valid .packageBody)
  exact (completion_routine_sources history domain (parsed.action_routine_sources valid entry) positive).2

end Silver.ApplicationAdmission.Current
