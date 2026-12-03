module

public import Silver.ScalarWorkerPackageGlobalTables
public import Silver.ScalarWorkerPackageGlobalBooleanClassifier
public import Silver.ApplicationPackageSpecificationOriginalInventory
public import Silver.ApplicationPackageRoutineClosedFrames
import all Silver.ApplicationPackageMainRuntimeInitialization

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageNoCalls
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackageDeclarations ApplicationPackageBodies
open ApplicationPackageObjectRows ApplicationPackageInitializers ApplicationPackageRoutineClosedFrames

/-- Declaration tables actually reached by the two package-global Object
loops. The whole array environment also fixes the native type and value tables. -/
structure GlobalScope (text : Source) (s : ParserState) : Prop where
  rows : GlobalNames text s.scalarNames s.booleanNames
  strings : s.names = []
  dynamic : s.dynamicFirst = 0
  arrays : s.arrayNames = {}
  elaborated : ScalarExpression.ElaboratedEnvironment s.scalarNames

theorem GlobalScope.hidden {text : Source} {s : ParserState} (scope : GlobalScope text s) (marks : HiddenMarks) :
    GlobalScope text {s with «hiding» := marks} :=
  ⟨scope.rows, scope.strings, scope.dynamic, scope.arrays, scope.elaborated⟩

theorem GlobalScope.classifier {text : Source} {s : ParserState} (scope : GlobalScope text s) {first last : Nat}
    (fresh : newNameAllowed text s first last false = true) :
    Classifier.BooleanFrame text s (initializationContext s first last) := by
  refine ⟨rfl, rfl, scope.strings, ?_, ?_, Classifier.scalarNames_of_rows scope.rows.scalar,
    fun source found => scope.rows.boolean_hit fresh source found⟩
  · exact congrArg ArrayBindings.Env.names scope.arrays
  · exact congrArg ArrayBindings.Env.types scope.arrays

theorem GlobalScope.object {reader : BooleanElaboration.Native.Reader} {text : Source} {s : ParserState}
    {info : Metadata} {out : ObjectResult} (scope : GlobalScope text s)
    (parsed : objectStep (modelObjectCalls reader) text s info false = out) (present : out.frame.position ≠ 0) :
    GlobalScope text out.frame := by
  have live : (objectStep (modelObjectCalls reader) text s info false).frame.position ≠ 0 := parsed ▸ present
  have kept := ApplicationPackageRoutineClosedFrames.objectStep_retains (calls := modelObjectCalls reader) rfl live
  have arrays := ApplicationPackageMain.RuntimeArraySeed.object_arrays live
  rw [parsed] at kept arrays
  exact ⟨scope.rows.object parsed present, kept.2.2.1.trans scope.strings, kept.2.1.trans scope.dynamic,
    arrays.trans scope.arrays, object_global_elaborated reader text s info scope.elaborated parsed present⟩

theorem specification_scope_start {calls : SpecificationCalls} {text info state}
    (entered : specificationStart calls text info = .loop state) :
    GlobalScope text state.exports := by
  dsimp only [specificationStart] at entered
  split at entered
  · contradiction
  · split at entered
    · contradiction
    · cases entered
      exact ⟨GlobalNames.empty _, rfl, rfl, rfl, ScalarExpression.static_empty⟩

theorem GlobalScope.specification_source {reader : BooleanElaboration.Native.Reader} {text : Source}
    {before after : SpecificationState} {inventory : SpecificationSyntax}
    (scope : GlobalScope text before.exports) (source : inventory.SourceAt reader text before after) :
    GlobalScope text after.exports := by
  cases inventory with
  | routine =>
    change specificationRoutine (modelSpecificationCalls reader) text before = .next after at source
    dsimp only [specificationRoutine] at source
    split at source
    · contradiction
    · obtain ⟨rfl, _⟩ := continue_specification_next source
      exact ⟨scope.rows, scope.strings, scope.dynamic, scope.arrays, scope.elaborated⟩
  | subtype item =>
    have run := source.1
    dsimp only [specificationSubtype, modelSpecificationCalls] at run
    split at run
    · contradiction
    · rename_i present
      have retained {next : ParserState} (parsed : SubtypeDeclarationAt text false before.exports next) :
          GlobalScope text next := by
        cases parsed
        exact ⟨scope.rows, scope.strings, scope.dynamic, scope.arrays, scope.elaborated⟩
      split at run
      · contradiction
      · unfold appendExport at run
        obtain ⟨rfl, _⟩ := continue_specification_next run
        exact retained (subtype_declaration_sound text before.exports false present)
  | object out item =>
    have run := source.1
    have parsed := source.2.1
    have accepted := specification_object_present parsed run
    dsimp only [specificationObject, modelSpecificationCalls] at run
    simp only [parsed, accepted.1, accepted.2, decide_false, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ite_false] at run
    unfold appendExport at run
    obtain ⟨rfl, _⟩ := continue_specification_next run
    exact scope.object parsed accepted.1

theorem GlobalScope.specification_next {reader : BooleanElaboration.Native.Reader} {text : Source}
    {before after : SpecificationState} (scope : GlobalScope text before.exports) (valid : ValidText text)
    (domain : ReaderFrame text before.exports) (step : specificationStep (modelSpecificationCalls reader) text before = .next after) :
    GlobalScope text after.exports := by
  obtain ⟨_, source, _⟩ := specification_next_inventory reader valid domain step
  exact scope.specification_source source

private def ExitScope (text : Source) : SpecificationExit → Prop
  | .returned _ => True
  | .ready state => GlobalScope text state.exports

private theorem final_scope {reader text first rows last} (history : SpecificationInventories reader text first rows last)
    (scope : GlobalScope text first.exports) : ExitScope text last := by
  induction history with
  | returned => trivial
  | ready step =>
    cases specification_ready_same step
    exact scope
  | next _ source _ ih => exact ih (scope.specification_source source)

/-- Transfer the reached declaration invariant to the actual specification
result used to seed Package_Body_At. -/
theorem specification_scope {reader text info spec} (valid : ValidText text) (read : readSpecification reader text info = spec)
    (accepted : spec.exports.position ≠ 0) : GlobalScope text spec.exports := by
  obtain ⟨_, _, _, entered, _, _, _, _, inventory, scalars, flags, _⟩ :=
    original_specification_inventory reader text valid info read accepted
  have reached := final_scope inventory (specification_scope_start entered)
  have final := reached.rows
  have values := reached.elaborated
  rw [scalars, flags] at final
  rw [scalars] at values
  have retained := specification_tables (reader := reader) rfl rfl (readSpecification_exec reader text info)
  have arrays := ApplicationPackageMain.RuntimeArraySeed.readSpecification_seed reader text info
  rw [read] at retained arrays
  exact ⟨final, retained.names, retained.dynamicFirst, arrays.arrays, values⟩

theorem GlobalScope.unit_start {calls : UnitCalls} {text : Source} {s : ParserState} {info entry}
    (scope : GlobalScope text s) (start : startUnit calls text s info = .continued entry) :
    GlobalScope text entry.globals := by
  dsimp only [startUnit] at start
  split at start
  · contradiction
  · split at start
    · contradiction
    · cases start
      exact ⟨scope.rows, scope.strings, scope.dynamic, scope.arrays, scope.elaborated⟩

end Silver.ScalarFunctions.Initializers.PackageNoCalls
