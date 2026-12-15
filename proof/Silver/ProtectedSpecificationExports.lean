module

public import Silver.ProtectedSpecificationPost
public import Silver.ProtectedPackageSpecification
public import Silver.ApplicationPackageMainExportFacts
public import Silver.ApplicationPackageMainRuntimeInitialization

@[expose] public section

/-! Structural Main entry facts from the current package specification reader.
These facts concern exported constants and empty local tables. Protected callable
semantics and the initialized private-state prefix are separate obligations. -/
namespace Silver.Packages.ProtectedObjects.Specification
open Compose PackageBindings ApplicationPackageDeclarations
open ApplicationPackageInitializers ApplicationPackageFrames ApplicationPackageMain

/-- The complete structural export contract consumed by Main. The array seed
retains its backing values and count as well as the empty name table. -/
structure Exports (frame : ParserState) : Prop extends ExportFacts.Values frame,
    ApplicationPackageRoutineClosedFrames.Tables frame, RuntimeArraySeed.Seed frame

private theorem initial_exports : Exports Compose.initialState :=
  ⟨⟨ScalarExpression.static_empty, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl⟩⟩

private theorem invalid_exports : Exports invalidState :=
  ⟨⟨ScalarExpression.static_empty, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl⟩⟩

private theorem Exports.cursor_hide {frame : ParserState} (known : Exports frame)
    (position : Nat) (hidden : HiddenMarks) :
    Exports {frame with position, «hiding» := hidden} :=
  ⟨⟨known.static, known.functions, known.procedures⟩,
    ⟨known.dynamicFirst, known.names, known.arrayNames⟩, ⟨known.arrays⟩⟩

/-- A protected declaration retains the structural export contract on every
exit, including rejection after writing partial metadata. -/
theorem read_export_facts (reader : BooleanElaboration.Native.Reader) (text : Source)
    (outer : ParserState) (info : Metadata) (known : Exports outer) :
    Exports (read reader text outer info).exports := by
  by_cases rejected : (read reader text outer info).exports.position = 0
  · rw [(read_post reader text outer info).2.1 rejected]
    exact invalid_exports
  · rw [read_exports reader text outer info rejected]
    exact known.cursor_hide _ _

private def ObjectRetains (before after : ParserState) : Prop :=
  after.functions = before.functions ∧ after.procedures = before.procedures ∧
    after.arrayNames = before.arrayNames

private theorem finish_retains {calls : ObjectCalls} {text : Source} {original : ParserState}
    {result : ObjectResult}
    (present : (finishObject calls text original result).frame.position ≠ 0) :
    ObjectRetains result.frame (finishObject calls text original result).frame := by
  dsimp only [finishObject] at present ⊢
  split at present
  · exact False.elim (present rfl)
  · rename_i advanced
    rw [ite_eq_right advanced]
    exact ⟨rfl, rfl, rfl⟩

private theorem booleanFinish_retains {calls : ObjectCalls} {text : Source} {original : ParserState}
    {first last constantEnd after : Nat} {localObject : Bool} {result : ObjectResult}
    (present : (objectBooleanFinish calls text original first last constantEnd after localObject result).frame.position ≠ 0) :
    ObjectRetains result.frame
      (objectBooleanFinish calls text original first last constantEnd after localObject result).frame :=
  finish_retains present

private theorem boolean_retains {calls : ObjectCalls} {text : Source} {original : ParserState}
    {first last constantEnd : Nat} {localObject : Bool} {result : ObjectResult}
    (present : (objectBoolean calls text original first last constantEnd localObject result).frame.position ≠ 0) :
    ObjectRetains result.frame (objectBoolean calls text original first last constantEnd localObject result).frame := by
  dsimp only [objectBoolean] at present ⊢
  split at present
  · exact False.elim (present rfl)
  · rename_i checked
    rw [ite_eq_right checked]
    split at present
    · rename_i global
      rw [ite_eq_left global]
      split at present
      · exact False.elim (present rfl)
      · rename_i same
        rw [ite_eq_right same]
        exact booleanFinish_retains present
    · rename_i localBranch
      rw [ite_eq_right localBranch]
      exact booleanFinish_retains present

private theorem scalar_retains {calls : ObjectCalls} {text : Source} {original : ParserState}
    {first last constantEnd : Nat} {localObject : Bool} {result : ObjectResult} {constraint : ScalarConstraintResult}
    (present : (objectScalar calls text original first last constantEnd localObject result constraint).frame.position ≠ 0) :
    ObjectRetains result.frame (objectScalar calls text original first last constantEnd localObject result constraint).frame := by
  dsimp only [objectScalar] at present ⊢
  split at present
  · exact False.elim (present rfl)
  · rename_i checked
    rw [ite_eq_right checked]
    exact finish_retains present

private theorem initialized_retains {calls : ObjectCalls} {text : Source} {original : ParserState}
    {first last constantEnd : Nat} {localObject : Bool} {result : ObjectResult} {constraint : ScalarConstraintResult}
    (present : (objectInitialized calls text original first last constantEnd localObject result constraint).frame.position ≠ 0) :
    ObjectRetains result.frame (objectInitialized calls text original first last constantEnd localObject result constraint).frame := by
  dsimp only [objectInitialized] at present ⊢
  split at present
  · exact False.elim (present rfl)
  · rename_i checked
    rw [ite_eq_right checked]
    split at present
    · rename_i integer
      rw [ite_eq_left integer]
      exact scalar_retains present
    · rename_i boolean
      rw [ite_eq_right boolean]
      exact boolean_retains present

private theorem typed_retains {calls : ObjectCalls} {text : Source} {original : ParserState}
    {info : PackageBindings.Metadata} {first last colonEnd constantEnd : Nat} {localObject : Bool}
    {result : ObjectResult}
    (present : (objectTyped calls text original info first last colonEnd constantEnd localObject result).frame.position ≠ 0) :
    result.frame.position ≠ 0 ∧ ObjectRetains result.frame
      (objectTyped calls text original info first last colonEnd constantEnd localObject result).frame := by
  dsimp only [objectTyped] at present ⊢
  split at present
  · exact False.elim (present rfl)
  · rename_i live
    rw [ite_eq_right live]
    refine ⟨by simpa only [decide_eq_true_eq] using live, ?_⟩
    by_cases constant : constantEnd = 0 <;>
      simp only [constant, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at present ⊢
    all_goals
      split at present
      · exact False.elim (present rfl)
      · rename_i typed
        rw [ite_eq_right typed]
        split at present
        · rename_i integer
          rw [ite_eq_left integer]
          exact initialized_retains present
        · rename_i boolean
          rw [ite_eq_right boolean]
          exact initialized_retains present


private theorem object_retains {calls : ObjectCalls} {text : Source} {frame : ParserState}
    {info : PackageBindings.Metadata}
    (present : (objectStep calls text frame info false).frame.position ≠ 0) :
    ObjectRetains frame (objectStep calls text frame info false).frame := by
  dsimp only [objectStep, objectNameStep] at present ⊢
  simp only [Bool.false_eq_true, ite_false] at present ⊢
  split at present
  · exact False.elim (present rfl)
  · rename_i named
    rw [ite_eq_right named]
    split at present
    · rename_i fresh
      rw [ite_eq_left fresh]
      exact (typed_retains present).2
    · exact False.elim (present rfl)

private def ExportStart : SpecificationStart → Prop
  | .returned result => Exports result.exports
  | .loop state => Exports state.exports

private def ExportStep : SpecificationStep → Prop
  | .returned result => Exports result.exports
  | .ready state | .next state => Exports state.exports

private theorem start_exports (calls : SpecificationCalls) (text : Source) (info : Metadata) :
    ExportStart (specificationStart calls text info) := by
  dsimp only [specificationStart]
  split
  · exact invalid_exports
  · split <;> exact ⟨⟨initial_exports.static, initial_exports.functions, initial_exports.procedures⟩,
      ⟨initial_exports.dynamicFirst, initial_exports.names, initial_exports.arrayNames⟩,
      ⟨initial_exports.arrays⟩⟩

private theorem continue_exports (calls : SpecificationCalls) (text : Source) (before : Nat)
    (state : SpecificationState) (known : Exports state.exports) :
    ExportStep (continueSpecification calls text before state) := by
  dsimp only [continueSpecification]
  split
  · exact invalid_exports
  · exact known

private theorem routine_exports (calls : SpecificationCalls) (text : Source)
    (state : SpecificationState) (known : Exports state.exports) :
    ExportStep (specificationRoutine calls text state) := by
  dsimp only [specificationRoutine]
  split
  · exact invalid_exports
  · exact continue_exports _ _ _ _ (known.cursor_hide _ _)

private theorem subtype_exports (reader : BooleanElaboration.Native.Reader) (text : Source)
    (state : SpecificationState) (known : Exports state.exports) :
    ExportStep (specificationSubtype (modelSpecificationCalls reader) text state) := by
  dsimp only [specificationSubtype, modelSpecificationCalls]
  split
  · exact invalid_exports
  · rename_i present
    split
    · exact invalid_exports
    · unfold appendExport
      apply continue_exports
      have preserved {next : ParserState} (parsed : SubtypeDeclarationAt text false state.exports next) :
          Exports next := by
        cases parsed
        exact ⟨⟨known.static, known.functions, known.procedures⟩,
          ⟨known.dynamicFirst, known.names, known.arrayNames⟩, ⟨known.arrays⟩⟩
      exact preserved (subtype_declaration_sound text state.exports false present)

private theorem object_exports (reader : BooleanElaboration.Native.Reader) (text : Source)
    (state : SpecificationState) (known : Exports state.exports) :
    ExportStep (specificationObject (modelSpecificationCalls reader) text state) := by
  dsimp only [specificationObject, modelSpecificationCalls]
  split
  · exact invalid_exports
  · rename_i accepted
    have present : (objectStep (modelObjectCalls reader) text state.exports state.info false).frame.position ≠ 0 :=
      fun zero => accepted (by simp only [zero, decide_true, Bool.true_or])
    unfold appendExport
    apply continue_exports
    have retained := object_retains present
    exact ⟨⟨object_global_elaborated reader text state.exports state.info known.static rfl present,
      retained.1.trans known.functions, retained.2.1.trans known.procedures⟩,
      (ApplicationPackageRoutineClosedFrames.objectStep_retains rfl present).tables known.toTables,
      ⟨retained.2.2.trans known.arrays⟩⟩

private theorem ordinary_exports (reader : BooleanElaboration.Native.Reader) (text : Source)
    (state : SpecificationState) (known : Exports state.exports) :
    ExportStep (specificationStep (modelSpecificationCalls reader) text state) := by
  dsimp only [specificationStep]
  split
  · exact known
  · split
    · exact routine_exports _ _ _ known
    · split
      · exact invalid_exports
      · split
        · exact subtype_exports _ _ _ known
        · exact object_exports _ _ _ known

private theorem protected_exports (reader : BooleanElaboration.Native.Reader) (text : Source)
    (state : SpecificationState) (known : Exports state.exports) :
    ExportStep (protectedItem reader text state) := by
  have retained := read_export_facts reader text state.exports state.info known
  dsimp only [protectedItem]
  split
  · exact retained
  · exact continue_exports _ _ _ _ retained

private theorem step_exports (reader : BooleanElaboration.Native.Reader) (text : Source)
    (state : SpecificationState) (known : Exports state.exports) :
    ExportStep (packageStep reader text state) := by
  dsimp only [packageStep]
  split
  · exact known
  · split
    · exact protected_exports _ _ _ known
    · split
      · exact invalid_exports
      · exact ordinary_exports _ _ _ known

private theorem finish_exports (calls : SpecificationCalls) (text : Source)
    (state : SpecificationState) (known : Exports state.exports) :
    Exports (finishSpecification calls text state).exports := by
  dsimp only [finishSpecification]
  split
  · exact invalid_exports
  · exact known.cursor_hide _ _

/-- Structural export preservation follows the actual current loop, including
both ordinary declarations and protected declarations at their original positions. -/
theorem packageLoop_exports (reader : BooleanElaboration.Native.Reader) (text : Source)
    (state : SpecificationState) (known : Exports state.exports) :
    Exports (packageLoop reader text state).exports := by
  cases step : packageStep reader text state with
  | returned result =>
    rw [packageLoop, step]
    have retained := step_exports reader text state known
    rw [step] at retained
    exact retained
  | ready finalState =>
    rw [packageLoop, step]
    have retained := step_exports reader text state known
    rw [step] at retained
    exact finish_exports _ _ _ retained
  | next following =>
    rw [packageLoop, step]
    have retained := step_exports reader text state known
    rw [step] at retained
    exact packageLoop_exports reader text following retained
termination_by text.length + 1 - state.exports.position
decreasing_by
  obtain ⟨advance, bound⟩ := package_step_progress step
  omega

/-- No acceptance, text-validity, metadata invariant or semantic callable-prefix
premise is needed: the current reader constructs these structural facts itself. -/
theorem readPackage_exports (reader : BooleanElaboration.Native.Reader) (text : Source)
    (info : Metadata) : Exports (readPackage reader text info).exports := by
  have started := start_exports (modelSpecificationCalls reader) text info
  cases entry : specificationStart (modelSpecificationCalls reader) text info with
  | returned result =>
    rw [readPackage, entry]
    rw [entry] at started
    exact started
  | loop state =>
    rw [readPackage, entry]
    rw [entry] at started
    exact packageLoop_exports reader text state started

theorem readPackage_values (reader : BooleanElaboration.Native.Reader) (text : Source)
    (info : Metadata) : ExportFacts.Values (readPackage reader text info).exports :=
  (readPackage_exports reader text info).toValues

theorem readPackage_tables (reader : BooleanElaboration.Native.Reader) (text : Source)
    (info : Metadata) : ApplicationPackageRoutineClosedFrames.Tables (readPackage reader text info).exports :=
  (readPackage_exports reader text info).toTables

theorem readPackage_seed (reader : BooleanElaboration.Native.Reader) (text : Source)
    (info : Metadata) : RuntimeArraySeed.Seed (readPackage reader text info).exports :=
  (readPackage_exports reader text info).toSeed

end Silver.Packages.ProtectedObjects.Specification
