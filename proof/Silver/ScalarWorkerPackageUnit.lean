module

public import Silver.ScalarWorkerPackageCompletion
public import Silver.ScalarWorkerPackageGlobalAgreement
public import Silver.ScalarWorkerPackageGlobalUnits
public import Silver.ScalarInitializerPackedNativeCalls
public import Silver.ScalarExpressionFunctionPackageSpecification

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageUnit
open Compose Compose.Expressions Predicate Occurrence Occurrence.Mixed ExpressionFunctions PackageNative
open ConditionNative.Reached ApplicationUnits ApplicationAdmission ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageRoutineClosedFrames ApplicationPackageObjectRows ApplicationPackageFrameLayout
open ApplicationPackageInitializers ApplicationPackageNames ApplicationPackageExportRows
open ApplicationPackageSourceBridge (WrapperStorage)
open MainPhysical.Application

/-- Both package object loops install the selected global condition reader.
The routine loop uses the same physical workers for its completions. -/
def calls (w : PhysicalWorkers) (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength) (backing : PackageCompletion.ObjectStorage)
    (admit : PackageGlobals.BooleanReader := booleanInitializerAfter) : UnitCalls :=
  {unitReaders reader (PackageCompletion.completion w file length reader imports.cells backing imports.ordinary) with
    objectAt := fun text state info _ => (PackageGlobals.read w reader backing admit text state info).object}

def read (w : PhysicalWorkers) (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    (sources : Bundle) (represented : sources.Representable) (storage : WrapperStorage)
    (backing : PackageCompletion.ObjectStorage) (text : Source) (exports : ParserState) (info : PackageBindings.Metadata)
    (admit : PackageGlobals.BooleanReader := booleanInitializerAfter) : BodyResult :=
  let c := calls w imports reader (.packed sources .packageBody) (bodyLength represented) backing admit
  let locals := unitLocals storage.unit text exports info
  ((ApplicationPackageUnit.Native.body.eval (ApplicationPackageUnit.Native.modelFunctions c)
    (ApplicationPackageUnit.Native.modelProcedures c) ((locals .source "text").length + 2) locals).map
    ApplicationPackageUnit.Native.observed).getD ⟨info, false⟩

private theorem completion_bound (w : PhysicalWorkers) (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength) (backing : PackageCompletion.ObjectStorage)
    (text : Source) (globals : ParserState) (info : PackageBindings.Metadata) :
    ((calls w imports reader file length backing).completionAt text globals info).globals.position ≤ text.length + 1 := by
  let expression := PackageCompletion.expression w file
  let routine := PackageCompletion.ordinary w file length reader imports.cells backing imports.ordinary
  let h := ExpressionFunctions.packageHeader text globals info
  let out := run expression routine text globals info
  change out.globals.position ≤ _
  by_cases zero : out.globals.position = 0
  · rw [zero]
    exact Nat.zero_le _
  obtain ⟨_, _, _, _, arm, executed, installed⟩ := accepted_arm zero
  rw [show out = arm.install h globals from installed]
  change arm.following ≤ _
  change (if selected text h then Arm.expression else .ordinary ordinaryTree).eval expression routine text globals h = some arm at executed
  split at executed
  · change PackageNative.expressionResult globals _ = some arm at executed
    unfold PackageNative.expressionResult at executed
    split at executed
    · contradiction
    · cases executed
      dsimp only [expression, PackageCompletion.expression, NativeBody.implementation, NativeBody.Tree.eval]
      split
      · exact Nat.zero_le _
      · dsimp only [NativeBody.close]
        split
        · exact Nat.zero_le _
        · exact fixedAfter_result_bound text _ ";" false (by decide)
  · obtain ⟨_, _, _, _, _, _, _, ending⟩ := ordinary_source (c := routine)
      (show ordinaryBody routine text globals h h.catalog = some arm from executed)
    obtain ⟨_, _, written⟩ := checkedEnding_source ending
    rw [written]
    exact fixedAfter_result_bound text _ ";" false (by decide)

private theorem total (w : PhysicalWorkers) (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength) (backing : PackageCompletion.ObjectStorage)
    (locals : ApplicationNative.Locals) (admit : PackageGlobals.BooleanReader := booleanInitializerAfter) :
    let c := calls w imports reader file length backing admit
    ∃ after, ApplicationPackageUnit.Native.body.eval (ApplicationPackageUnit.Native.modelFunctions c)
      (ApplicationPackageUnit.Native.modelProcedures c) ((locals .source "text").length + 2) locals = some after := by
  apply ApplicationPackageUnit.Native.body_total
  · intro position
    exact fixedAfter_result_bound _ _ ";" false (by decide)
  · intro frame info
    let text := locals .source "text"
    exact PackageGlobals.read_bound w reader backing admit text frame info
  · exact completion_bound w imports reader file length backing _

private theorem start_count {c : UnitCalls} {text exports info entry}
    (entered : startUnit c text exports info = .continued entry) : entry.info.completed = info.completed := by
  dsimp only [startUnit] at entered
  split at entered
  · contradiction
  · split at entered
    · contradiction
    · cases entered
      rfl

private theorem initial {sources : Bundle} {imports : Imports} {reader spec entry} (valid : sources.Valid)
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = spec)
    (accepted : spec.exports.position ≠ 0)
    (checked : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) spec.exports = true)
    (entered : let file := OriginalFile.packed sources .packageBody
      startUnit (imports.unit reader file (bodyLength valid.1)) file.prefixBytes spec.exports spec.info = .continued entry) :
    PackageCompletion.Prefix (.packed sources .packageBody) entry.globals entry.info := by
  let file := OriginalFile.packed sources .packageBody
  let c := imports.unit reader file (bodyLength valid.1)
  have specType := readSpecification_typed reader (specification_prefix_valid sources valid .packageSpecification)
    {units := sources.units} (specification_seed_typed sources valid.1)
  rw [specified] at specType
  have guarded : ReaderFrame file.prefixBytes spec.exports := ⟨specType.2.typed, checked⟩
  have domain := unit_entry_domain (specification_prefix_valid sources valid .packageBody) guarded specType.1 entered
  have pos := source_state_entry_positions reader c.completionAt sources valid specified accepted entered
  have fields := source_state_entry reader c.completionAt sources valid specified accepted entered
  have tables : Tables spec.exports := specified ▸
    specification_tables (reader := reader) rfl rfl (readSpecification_exec reader (sources.prefix .packageSpecification) {units := sources.units})
  have live : (readSpecification reader (sources.prefix .packageSpecification) {units := sources.units}).exports.position ≠ 0 := specified ▸ accepted
  have zero := (specification_rows reader (sources.prefix .packageSpecification) {units := sources.units} live).1.completed
  rw [specified] at zero
  have count : entry.info.completed = 0 := (start_count entered).trans zero
  refine ⟨domain.1, domain.2, unitStart_tables tables entered, fields.frame, ?_, ?_,
    Nat.le_of_lt pos.2.2, ?_⟩
  · rw [fields.empty]
    exact StateDeclarations.empty _
  · intro row member
    rw [fields.empty] at member
    exact (List.not_mem_nil member).elim
  · intro i positive within
    rw [count] at within
    omega

private theorem boolean_mark (text : Source) (frame : ParserState) (info : PackageBindings.Metadata) (pos : Nat)
    (kind : (packageTypeAt text frame info pos).kind = .boolean) : (packageTypeAt text frame info pos).bounds = .full := by
  let first := skipAt text pos
  let last := nameAfter text first
  let value := functionTypeAt text frame pos
  let exportId := PackageBindings.lookupExport (metadataText text) info ⟨first, last⟩
  dsimp only [packageTypeAt] at kind ⊢
  by_cases rejected : (!PackageBindings.validName (metadataText text) ⟨first, last⟩ || decide (value.after ≠ last)) = true
  · rw [ite_eq_left rejected] at kind
    contradiction
  · rw [ite_eq_right rejected] at kind ⊢
    by_cases boolean : value.kind = .boolean
    · rw [ite_eq_left boolean]
    · rw [ite_eq_right boolean] at kind
      by_cases integerName : Named.nameIs text first last ("integer".toList.map Char.toNat) = true
      · rw [ite_eq_left integerName] at kind
        exact (boolean kind).elim
      · rw [ite_eq_right integerName] at kind
        by_cases subtype : exportId ≠ 0 ∧ (info.exportAt exportId).kind = .integerSubtype
        · rw [ite_eq_left subtype] at kind
          exact (boolean kind).elim
        · rw [ite_eq_right subtype] at kind
          contradiction

private theorem state_bounds (reader : BooleanElaboration.Native.Reader) (text : Source) (frame : ParserState)
    (framed : ReaderFrame text frame) (info : PackageBindings.Metadata)
    (live : (objectStep (modelObjectCalls reader) text frame info false).frame.position ≠ 0) :
    (stateDeclaration (objectStep (modelObjectCalls reader) text frame info false)).declaredBounds.isEmpty = false := by
  let out := objectStep (modelObjectCalls reader) text frame info false
  change out.mark.bounds.isEmpty = false
  cases kind : out.mark.kind with
  | integer =>
    obtain ⟨_, _, _, value, included⟩ := (object_value_calls reader text frame framed info false live).scalar kind
    simp only [Integer.Interval.included, value, Bool.false_or, decide_eq_true_eq] at included
    dsimp only [out]
    simp only [Integer.Interval.isEmpty, decide_eq_false_iff_not] at value ⊢
    omega
  | boolean =>
    let name := objectName text frame
    let base := initializerBase text frame info name false
    let colon := tokenAfter text name.after (.symbol ":")
    let constant := tokenAfter text colon (.word "constant")
    let pos := if decide (constant = 0) then colon else constant
    let mark := packageTypeAt text base info pos
    let constraint : ScalarConstraintResult := if mark.kind = .integer then scalarConstraintAt text mark.after base.scalarNames mark.bounds
      else ⟨mark.after, mark.bounds⟩
    have header := object_header_calls reader text frame framed info false live
    change ValidCursor text pos ∧ mark.after ≠ 0 ∧ ValidCursor text mark.after ∧ constraint.after ≠ 0 ∧
      out.mark = {mark with bounds := constraint.bounds} ∧ _ at header
    have written := header.2.2.2.2.1
    rw [written] at kind ⊢
    change mark.kind = .boolean at kind
    change constraint.bounds.isEmpty = false
    have concrete := boolean_mark text base info pos kind
    simp only [constraint, kind, reduceCtorEq, ↓reduceIte]
    rw [show mark.bounds = .full from concrete]
    decide

private theorem state_type {info : PackageBindings.Metadata} (typed : info.Typed)
    (item : PackageBindings.StateDeclaration) (itemTyped : item.Typed) (space : info.states.length ≠ PackageBindings.maxStates) :
    ({info with states := info.states ++ [item]} : PackageBindings.Metadata).Typed := by
  rcases typed with ⟨name, bodyName, units, exports, states, routines, completed, parameters,
    exportTypes, stateTypes, routineTypes, parameterTypes⟩
  refine ⟨name, bodyName, units, exports, ?_, routines, completed, parameters, exportTypes, ?_, routineTypes, parameterTypes⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · intro row member
    rcases List.mem_append.mp member with old | newRow
    · exact stateTypes row old
    · obtain rfl := List.mem_singleton.mp newRow
      exact itemTyped

private theorem object_prefix {file : OriginalFile} (reader : BooleanElaboration.Native.Reader) {frame info}
    (size : ValidText file.prefixBytes) (prior : PackageCompletion.Prefix file frame info)
    (capacity : info.states.length ≠ PackageBindings.maxStates)
    (adv : frame.position < (objectStep (modelObjectCalls reader) file.prefixBytes frame info false).frame.position)
    (writable : (objectStep (modelObjectCalls reader) file.prefixBytes frame info false).constantObject = false) :
    let obj := objectStep (modelObjectCalls reader) file.prefixBytes frame info false
    PackageCompletion.Prefix file obj.frame {info with states := info.states ++ [stateDeclaration obj]} := by
  let text := file.prefixBytes
  let obj := objectStep (modelObjectCalls reader) text frame info false
  have live : obj.frame.position ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt adv)
  refine ⟨objectStep_reader_frame reader size frame prior.reader info false live,
    state_type prior.typed _ (object_state_typed reader size frame prior.reader info prior.typed.2.2.2.1 false live) capacity,
    (objectStep_retains rfl live).tables prior.tables, prior.states.after_state rfl live writable,
    prior.declarations.after_state prior.states rfl live, ?_, Nat.le_trans prior.first (Nat.le_of_lt adv), prior.writes⟩
  intro row member
  rcases List.mem_append.mp member with old | newRow
  · exact prior.bounds row old
  · cases List.mem_singleton.mp newRow
    exact state_bounds reader text frame prior.reader info live

private abbrev Completion := Source → ParserState → PackageBindings.Metadata → CompletionResult

attribute [local irreducible] objectStep tokenAfter packageWord sparkPragmaAfter PackageBindings.sameName

private theorem object_step (base : UnitCalls) (object : Source → ParserState → PackageBindings.Metadata → ObjectResult)
    (text : Source) (s : UnitState) (same : s.phase = .objects →
      object text s.globals s.info = base.objectAt text s.globals s.info false) :
    unitStep {base with objectAt := fun t f i _ => object t f i} text s = unitStep base text s := by
  obtain ⟨globals, info, phase⟩ := s
  cases phase with
  | objects => exact congrArg (fun out => unitStep {base with objectAt := fun _ _ _ _ => out}
      text ⟨globals, info, .objects⟩) (same rfl)
  | routines | footer => rfl

private theorem unit_step {file : OriginalFile} (reader : BooleanElaboration.Native.Reader) (actual model : Completion)
    (size : ValidText file.prefixBytes) (s : UnitState)
    (prior : PackageCompletion.Prefix file s.globals s.info) :
    actual file.prefixBytes s.globals s.info = model file.prefixBytes s.globals s.info →
    (s.globals.position < (model file.prefixBytes s.globals s.info).globals.position →
      PackageCompletion.Prefix file (model file.prefixBytes s.globals s.info).globals (model file.prefixBytes s.globals s.info).info) →
    unitStep (unitReaders reader actual) file.prefixBytes s = unitStep (unitReaders reader model) file.prefixBytes s ∧
      ∀ next, unitStep (unitReaders reader model) file.prefixBytes s = .continued next → PackageCompletion.Prefix file next.globals next.info := by
  obtain ⟨frame, info, phase⟩ := s
  intro same advance
  cases phase with
  | objects =>
    refine ⟨rfl, ?_⟩
    intro next continued
    dsimp only [unitStep] at continued
    split at continued
    · split at continued
      · contradiction
      · rename_i capacity
        split at continued
        · contradiction
        · rename_i parsed
          cases continued
          exact object_prefix reader size prior capacity (Nat.lt_of_not_ge (fun le => parsed (.inl le)))
            (Bool.eq_false_iff.mpr (fun constant => parsed (.inr constant)))
    · cases continued
      exact prior
  | routines =>
    constructor
    · dsimp only [unitStep, unitReaders]
      rw [same]
    · intro next continued
      dsimp only [unitStep] at continued
      split at continued
      · split at continued
        · contradiction
        · rename_i progress
          cases continued
          exact advance (Nat.lt_of_not_ge progress)
      · cases continued
        exact prior
  | footer =>
    refine ⟨rfl, ?_⟩
    intro next impossible
    cases impossible

private theorem replay {actual model : UnitState → UnitStep} {domain : UnitState → Prop}
    (step : ∀ s, domain s → actual s = model s ∧ ∀ next, model s = .continued next → domain next)
    {state result} (original : UnitExecution model state result) (known : domain state) :
    UnitExecution actual state result := by
  induction original with
  | returned final => exact .returned ((step _ known).1.trans final)
  | continued next _ ih =>
    have law := step _ known
    exact .continued (law.1.trans next) (ih (law.2 _ next))

/-- A native Package_Body_At call reached by Analyze_Application has the
same returned flag and partial metadata at every exit, including early returns
from either loop and an unsuccessful footer. -/
theorem equal_using (r : PackedReaders) (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    (sources : Bundle) (valid : sources.Valid) (storage : WrapperStorage) (backing : PackageCompletion.ObjectStorage)
    {spec : ApplicationAdmission.SpecificationResult}
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = spec)
    (accepted : spec.exports.position ≠ 0)
    (guard : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) spec.exports = true)
    (admit : PackageGlobals.BooleanReader)
    (object : ∀ state, ReaderFrame (sources.prefix .packageBody) state → PackageNoCalls.GlobalScope (sources.prefix .packageBody) state →
      (sources.units .packageBody).first ≤ state.position → ∀ info,
        PackageGlobals.read r.physical.toPhysicalWorkers reader backing admit (sources.prefix .packageBody) state info =
          ⟨objectStep (modelObjectCalls reader) (sources.prefix .packageBody) state info false, PackageBindings.emptyStateSet⟩) :
    read r.physical.toPhysicalWorkers imports reader sources valid.1 storage backing (sources.prefix .packageBody) spec.exports spec.info admit =
      PackedNative.unit imports reader sources valid.1 storage (sources.prefix .packageBody) spec.exports spec.info := by
  let file := OriginalFile.packed sources .packageBody
  let text := file.prefixBytes
  let len := bodyLength valid.1
  let aRead := PackageCompletion.completion r.physical.toPhysicalWorkers file len reader imports.cells backing imports.ordinary
  let bRead := PackageNative.run (MainPhysical.expression file)
    (ControlNative.PackageBody.ordinaryCalls file len reader imports.cells imports.ordinary)
  let actual := calls r.physical.toPhysicalWorkers imports reader file len backing admit
  let model := imports.unit reader file len
  let locals := unitLocals storage.unit text spec.exports spec.info
  let a := total r.physical.toPhysicalWorkers imports reader file len backing locals admit
  let b := unit_total imports reader file len locals
  let observe := fun result : Option ApplicationNative.Locals =>
    (result.map ApplicationPackageUnit.Native.observed).getD ⟨spec.info, false⟩
  refine (congrArg observe a.choose_spec).trans (Eq.trans ?_ (congrArg observe b.choose_spec).symm)
  change ApplicationPackageUnit.Native.observed a.choose = ApplicationPackageUnit.Native.observed b.choose
  have pa := ApplicationPackageUnit.Native.body_simulation (calls := actual) (locals := locals) a.choose_spec
  have pb := ApplicationPackageUnit.Native.body_simulation (calls := model) (locals := locals) b.choose_spec
  change (match startUnit actual text spec.exports spec.info with
    | .returned v => ApplicationPackageUnit.Native.observed a.choose = v
    | .continued s => UnitExecution (unitStep actual text) s (ApplicationPackageUnit.Native.observed a.choose)) at pa
  change (match startUnit model text spec.exports spec.info with
    | .returned v => ApplicationPackageUnit.Native.observed b.choose = v
    | .continued s => UnitExecution (unitStep model text) s (ApplicationPackageUnit.Native.observed b.choose)) at pb
  rw [show startUnit actual text spec.exports spec.info = startUnit model text spec.exports spec.info from rfl] at pa
  cases started : startUnit model text spec.exports spec.info with
  | returned v =>
    rw [started] at pa pb
    exact pa.trans pb.symm
  | continued s =>
    rw [started] at pa pb
    let domain := fun state : UnitState => PackageCompletion.Prefix file state.globals state.info ∧
      (state.phase = .objects → PackageNoCalls.GlobalScope text state.globals)
    refine pa.unique (replay (domain := domain) (actual := unitStep actual text) (model := unitStep model text) ?_ pb
      ⟨initial (imports := imports) valid specified accepted guard started,
        fun _ => (PackageNoCalls.body_globals valid specified accepted).unit_start started⟩)
    intro state prior
    have size : ValidText file.prefixBytes := specification_prefix_valid sources valid .packageBody
    have step := unit_step (file := file) reader aRead bRead size state prior.1
      (PackageCompletion.equal (file := file) (reader := reader) (cells := imports.cells) (length := len)
        r backing imports.ordinary valid size prior.1)
      (PackageCompletion.advance (file := file) (reader := reader) (cells := imports.cells) (length := len)
        r backing imports.ordinary valid size prior.1)
    have bound (phase : state.phase = .objects) := congrArg PackageObjectNative.Result.object
      (object state.globals prior.1.reader (prior.2 phase) prior.1.first state.info)
    exact ⟨(object_step (unitReaders reader aRead) _ text state bound).trans step.1,
      fun next advance => ⟨step.2 next advance, PackageNoCalls.body_next bRead prior.2 advance⟩⟩

theorem equal (r : PackedReaders) (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    (sources : Bundle) (valid : sources.Valid) (storage : WrapperStorage) (backing : PackageCompletion.ObjectStorage)
    {spec : ApplicationAdmission.SpecificationResult}
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = spec)
    (accepted : spec.exports.position ≠ 0)
    (guard : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) spec.exports = true) :
    read r.physical.toPhysicalWorkers imports reader sources valid.1 storage backing (sources.prefix .packageBody) spec.exports spec.info =
      PackedNative.unit imports reader sources valid.1 storage (sources.prefix .packageBody) spec.exports spec.info := by
  apply equal_using r imports reader sources valid storage backing specified accepted guard booleanInitializerAfter
  intro state framed _ _ info
  exact PackageGlobals.integer_object r.physical reader backing (specification_prefix_valid sources valid .packageBody) state framed info

theorem selected_equal (r : PackedReaders) (imports : Imports) (known : PackageGlobals.ConditionAgreement r.physical)
    (sources : Bundle) (valid : sources.Valid) (storage : WrapperStorage) (backing : PackageCompletion.ObjectStorage)
    {spec : ApplicationAdmission.SpecificationResult}
    (specified : readSpecification r.static.condition (sources.prefix .packageSpecification) {units := sources.units} = spec)
    (accepted : spec.exports.position ≠ 0)
    (guard : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) spec.exports = true) :
    read r.physical.toPhysicalWorkers imports r.static.condition sources valid.1 storage backing (sources.prefix .packageBody)
        spec.exports spec.info (PackageGlobals.flag r.physical.toPhysicalWorkers backing) =
      PackedNative.unit imports r.static.condition sources valid.1 storage (sources.prefix .packageBody) spec.exports spec.info := by
  apply equal_using r imports r.static.condition sources valid storage backing specified accepted guard
  intro state framed scope first info
  exact PackageGlobals.selected_object (file := .packed sources .packageBody) r.physical r.static known backing valid
    (specification_prefix_valid sources valid .packageBody) state framed scope (Nat.le_trans first (Nat.le_max_right _ _)) info

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageUnit
end
