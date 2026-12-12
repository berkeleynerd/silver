module

public import Silver.ProtectedSpecificationSeeds
public import Silver.ProtectedPackageInitializers
public import Silver.ProtectedOrderedInitialValues

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose Compose.Expressions Predicate Packages PackageBindings ApplicationPackageDeclarations
open ApplicationPackageBodies ApplicationPackageInitializers ApplicationPackageObjectRows ApplicationPackageExportRows
open ScalarFunctions (Actual Value)
open Packages.ProtectedObjects.Initialization

private theorem subtype_value_tables {text : Source} {before after : ParserState}
    (read : SubtypeDeclarationAt text false before after) :
    after.scalarNames = before.scalarNames ∧ after.booleanNames = before.booleanNames := by
  cases read
  exact ⟨rfl, rfl⟩

private theorem public_nonobject_matches
    {reader : BooleanElaboration.Native.Reader} {text : Source}
    {before after : SpecificationState} {inventory : SpecificationSyntax} {values : OrderedValues}
    (source : inventory.SourceAt reader text before after) (none : inventory.seed = none)
    (matching : values.Matches before.exports) : values.Matches after.exports := by
  cases inventory with
  | routine =>
    change specificationRoutine (modelSpecificationCalls reader) text before = .next after at source
    dsimp only [specificationRoutine] at source
    split at source
    · contradiction
    · obtain ⟨rfl, _⟩ := continue_specification_next source
      exact matching
  | subtype inventory =>
    have run := source.1
    dsimp only [specificationSubtype, modelSpecificationCalls] at run
    split at run
    · contradiction
    · rename_i present
      have tables := subtype_value_tables (subtype_declaration_sound text before.exports false present)
      split at run
      · contradiction
      · unfold appendExport at run
        obtain ⟨rfl, _⟩ := continue_specification_next run
        constructor
        · change values.integers = ScalarExpression.constants _
          rw [tables.1]
          exact matching.1
        · change values.booleans = List.map BooleanBindings.Binding.value _
          rw [tables.2]
          exact matching.2
  | object => cases none

private theorem public_object_frame
    {reader : BooleanElaboration.Native.Reader} {text : Source}
    {before after : SpecificationState} {out : ObjectResult} {inventory : ObjectSyntax}
    (source : (SpecificationSyntax.object out inventory).SourceAt reader text before after) :
    after.exports = out.frame := by
  have parsed := source.2.1
  have run := source.1
  have accepted := specification_object_present parsed run
  dsimp only [specificationObject, modelSpecificationCalls] at run
  simp only [parsed, accepted.1, accepted.2, decide_false, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ite_false] at run
  unfold appendExport at run
  obtain ⟨rfl, _⟩ := continue_specification_next run
  rfl

theorem ExportHistory.ordered_values (library : BooleanElaboration.Native.SourceImports.CheckedReaders)
    {tokens : List String} (checked : BooleanElaboration.Native.SourceChecks.Checked tokens)
    {text : Source} (textValid : ValidText text) {before : SpecificationState}
    {rows : List SpecificationItem} {last : SpecificationState}
    (history : ExportHistory library.condition text before rows last)
    (typed : SpecificationMetadataTypes.StateTyped text before) (values : OrderedValues)
    (matching : values.Matches before.exports)
    (elaborated : ScalarExpression.ElaboratedEnvironment before.exports.scalarNames)
    (strings : Bindings.Values) (input : Source) (valid : Bool) :
    ∃ readings : List (OriginalConstant text),
      readings.map OriginalConstant.seed = specificationSeeds rows ∧
      readings.map OriginalConstant.row = specificationObjectRows rows ∧
      (∀ item ∈ readings, item.row ∈ rows) ∧
      OriginalConstantsFit strings input valid values readings ∧
      (evaluateOriginalConstants strings input valid values readings).Matches last.exports ∧
      ScalarExpression.ElaboratedEnvironment last.exports.scalarNames := by
  induction history generalizing values with
  | ready step =>
    cases package_ready_same step
    exact ⟨[], rfl, rfl, by simp, trivial, matching, elaborated⟩
  | privateObject selected step rest ih =>
    have nextTyped := PackageTypes.step library.condition textValid _ typed
    rw [step] at nextTyped
    obtain ⟨_, integers, booleans⟩ := package_protected_exports selected step
    exact ih nextTyped values
      ⟨matching.1.trans (congrArg ScalarExpression.constants integers).symm,
        matching.2.trans (congrArg (List.map BooleanBindings.Binding.value) booleans).symm⟩
      (by rwa [integers])
  | @ordinary row rows last step original source rest ih =>
    have nextTyped := PackageTypes.step library.condition textValid row.before typed
    rw [step] at nextTyped
    have nextElaborated := SpecificationSyntax.elaborated source elaborated
    cases selected : row.inventory with
    | routine =>
      have none : row.inventory.seed = none := by rw [selected]; rfl
      have next := public_nonobject_matches source none matching
      obtain ⟨readings, ordered, sameRows, owned, fitting, finished⟩ := ih nextTyped values next nextElaborated
      refine ⟨readings, ?_, ?_, ?_, fitting, finished⟩
      · simpa only [specificationSeeds, List.filterMap_cons, selected, SpecificationSyntax.seed] using ordered
      · simpa [specificationObjectRows, selected, SpecificationSyntax.seed] using sameRows
      · exact fun item member => List.mem_cons_of_mem _ (owned item member)
    | subtype inventory =>
      have none : row.inventory.seed = none := by rw [selected]; rfl
      have next := public_nonobject_matches source none matching
      obtain ⟨readings, ordered, sameRows, owned, fitting, finished⟩ := ih nextTyped values next nextElaborated
      refine ⟨readings, ?_, ?_, ?_, fitting, finished⟩
      · simpa only [specificationSeeds, List.filterMap_cons, selected, SpecificationSyntax.seed] using ordered
      · simpa [specificationObjectRows, selected, SpecificationSyntax.seed] using sameRows
      · exact fun item member => List.mem_cons_of_mem _ (owned item member)
    | object out inventory =>
      have reading := source
      rw [selected] at reading
      have parsed := reading.2.1
      have present := (specification_object_present parsed reading.1).1
      obtain ⟨expression, original⟩ := object_original_value library checked text textValid
        row.before.exports typed.2 row.before.info parsed present
      let item : OriginalConstant text := ⟨row, out, inventory, expression, selected, original⟩
      have advance := original.ordered_step parsed present matching elaborated strings input valid
      have next : (values.append (expression.evaluate (values.state strings input valid))).Matches
          row.after.exports := by
        rw [public_object_frame reading]
        exact advance.2.2.1
      obtain ⟨readings, ordered, sameRows, owned, fitting, finished⟩ :=
        ih nextTyped (values.append (expression.evaluate (values.state strings input valid))) next nextElaborated
      refine ⟨item :: readings, ?_, ?_, ?_, ⟨advance.1, fitting⟩, finished⟩
      · simpa only [List.map_cons, specificationSeeds, List.filterMap_cons, selected,
          SpecificationSyntax.seed, item, OriginalConstant.seed] using
          congrArg (List.cons (objectConstantSeed out)) ordered
      · simpa [specificationObjectRows, selected, SpecificationSyntax.seed, item] using
          congrArg (List.cons row) sameRows
      · intro observed member
        rcases List.mem_cons.mp member with same | later
        · subst observed
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (owned observed later)

/-- The public raw-value fold is tied to this exact Current specification source,
including declarations on both sides of the protected object. -/
theorem ExportSource.ordered_values
    (library : BooleanElaboration.Native.SourceImports.CheckedReaders)
    {tokens : List String} (checked : BooleanElaboration.Native.SourceChecks.Checked tokens)
    {text : Source} {info : Metadata} {result : SpecificationResult}
    (source : ExportSource library.condition text info result)
    (textValid : ValidText text) (typed : info.Typed)
    (accepted : result.exports.position ≠ 0)
    (strings : Bindings.Values) (input : Source) (valid : Bool) :
    ∃ readings : List (OriginalConstant text),
      readings.map OriginalConstant.seed = source.seeds ∧
      readings.map OriginalConstant.row = specificationObjectRows source.rows ∧
      (∀ item ∈ readings, item.row ∈ source.rows) ∧
      OriginalConstantsFit strings input valid OrderedValues.empty readings ∧
      (evaluateOriginalConstants strings input valid OrderedValues.empty readings).Matches result.exports ∧
      ScalarExpression.ElaboratedEnvironment result.exports.scalarNames := by
  have initial := specification_start_values _ _ _ source.entered
  obtain ⟨readings, seeds, rows, owned, fitting, matching, elaborated⟩ :=
    source.history.ordered_values library checked textValid (source.first_typed textValid typed)
      OrderedValues.empty initial.1 initial.2 strings input valid
  have tables := source.tables accepted
  refine ⟨readings, seeds, rows, owned, fitting, ?_, ?_⟩
  · exact ⟨matching.1.trans (congrArg ScalarExpression.constants tables.1),
      matching.2.trans (congrArg (List.map BooleanBindings.Binding.value) tables.2)⟩
  · rw [← tables.1]
    exact elaborated

/-- Public loads retain every actual dispatch up to a protected declaration. -/
inductive PublicInitialPrefix (reader : BooleanElaboration.Native.Reader) (text : Source) :
    SpecificationState → List (OriginalConstant text) → SpecificationState → Prop
  | here {state} : PublicInitialPrefix reader text state [] state
  | protectedDispatch {before after readings last}
      (selected : ApplicationPackageNames.packageWord text before.exports.position "protected" ≠ 0)
      (step : packageStep reader text before = .next after)
      (rest : PublicInitialPrefix reader text after readings last) :
      PublicInitialPrefix reader text before readings last
  | skipped {row : SpecificationItem} {readings last}
      (step : packageStep reader text row.before = .next row.after)
      (source : row.inventory.SourceAt reader text row.before row.after)
      (none : row.inventory.seed = none)
      (rest : PublicInitialPrefix reader text row.after readings last) :
      PublicInitialPrefix reader text row.before readings last
  | loaded {item : OriginalConstant text} {readings last}
      (step : packageStep reader text item.row.before = .next item.row.after)
      (source : item.row.inventory.SourceAt reader text item.row.before item.row.after)
      (rest : PublicInitialPrefix reader text item.row.after readings last) :
      PublicInitialPrefix reader text item.row.before (item :: readings) last

/-- Any actual package prefix computes its public values in source order.
Protected dispatches restore those public values after their private scope. -/
theorem PackagePrefix.ordered_values
    (library : BooleanElaboration.Native.SourceImports.CheckedReaders)
    {tokens : List String} (checked : BooleanElaboration.Native.SourceChecks.Checked tokens)
    {text : Source} (textValid : ValidText text) {before last : SpecificationState}
    (path : PackagePrefix library.condition text before last)
    (typed : SpecificationMetadataTypes.StateTyped text before) (values : OrderedValues)
    (matching : values.Matches before.exports)
    (elaborated : ScalarExpression.ElaboratedEnvironment before.exports.scalarNames)
    (strings : Bindings.Values) (input : Source) (valid : Bool) :
    ∃ readings : List (OriginalConstant text),
      PublicInitialPrefix library.condition text before readings last ∧
      OriginalConstantsFit strings input valid values readings ∧
      (evaluateOriginalConstants strings input valid values readings).Matches last.exports ∧
      ScalarExpression.ElaboratedEnvironment last.exports.scalarNames := by
  induction path generalizing values with
  | here => exact ⟨[], .here, trivial, matching, elaborated⟩
  | @next before following last step rest ih =>
    have nextTyped := PackageTypes.step library.condition textValid before typed
    rw [step] at nextTyped
    by_cases selected : ApplicationPackageNames.packageWord text before.exports.position "protected" ≠ 0
    · obtain ⟨_, integers, booleans⟩ := package_protected_exports selected step
      obtain ⟨readings, source, fitting, finalMatch, finalElaborated⟩ := ih nextTyped values
        ⟨matching.1.trans (congrArg ScalarExpression.constants integers).symm,
          matching.2.trans (congrArg (List.map BooleanBindings.Binding.value) booleans).symm⟩
        (by rwa [integers])
      exact ⟨readings, .protectedDispatch selected step source, fitting, finalMatch, finalElaborated⟩
    · have ordinary := package_ordinary_next (by omega :
        ApplicationPackageNames.packageWord text before.exports.position "protected" = 0) step
      obtain ⟨syntaxTree, source, _⟩ := specification_next_inventory library.condition textValid typed.2 ordinary
      have nextElaborated := SpecificationSyntax.elaborated source elaborated
      cases syntaxTree with
      | routine =>
        obtain ⟨readings, rest, fitting, finalMatch, finalElaborated⟩ :=
          ih nextTyped values (public_nonobject_matches source rfl matching) nextElaborated
        exact ⟨readings, .skipped (row := ⟨before, following, .routine⟩) step source rfl rest,
          fitting, finalMatch, finalElaborated⟩
      | subtype syntaxTree =>
        obtain ⟨readings, rest, fitting, finalMatch, finalElaborated⟩ :=
          ih nextTyped values (public_nonobject_matches source rfl matching) nextElaborated
        exact ⟨readings, .skipped (row := ⟨before, following, .subtype syntaxTree⟩) step source rfl rest,
          fitting, finalMatch, finalElaborated⟩
      | object out syntaxTree =>
        have parsed := source.2.1
        have present := (specification_object_present parsed source.1).1
        obtain ⟨expression, original⟩ := object_original_value library checked text textValid
          before.exports typed.2 before.info parsed present
        let row : SpecificationItem := ⟨before, following, .object out syntaxTree⟩
        let item : OriginalConstant text := ⟨row, out, syntaxTree, expression, rfl, original⟩
        have advance := original.ordered_step parsed present matching elaborated strings input valid
        have next : (values.append (expression.evaluate (values.state strings input valid))).Matches
            following.exports := by
          rw [public_object_frame source]
          exact advance.2.2.1
        obtain ⟨readings, rest, fitting, finished⟩ :=
          ih nextTyped (values.append (expression.evaluate (values.state strings input valid))) next nextElaborated
        exact ⟨item :: readings, .loaded (item := item) step source rest, ⟨advance.1, fitting⟩, finished⟩

theorem ExportHistory.evaluated {reader text before rows last}
    (history : ExportHistory reader text before rows last) :
    packageLoop reader text before = finishSpecification (modelSpecificationCalls reader) text last := by
  induction history with
  | ready step => rw [packageLoop, step]
  | ordinary step _ _ _ ih | privateObject _ step _ ih =>
    rw [packageLoop, step]
    exact ih

/-- The private origin is recovered from the very same accepted ExportSource.
There is no second specification or callable environment in this bridge. -/
theorem ExportSource.origin {reader text info result}
    (source : ExportSource reader text info result)
    (owner : info.protectedObject = {}) (empty : info.states = [])
    (accepted : result.exports.position ≠ 0) :
    Nonempty (PackageOrigin reader text source.first result) := by
  have run : readPackage reader text info = result := by
    rw [readPackage, source.entered]
    change packageLoop reader text source.first = result
    rw [source.history.evaluated, source.finished]
  obtain ⟨history⟩ := readPackage_history reader text info owner empty (run ▸ accepted)
  have entry : history.entry = source.first := SpecificationStart.loop.inj (history.entered.symm.trans source.entered)
  have origin := history.origin
  rw [entry, run] at origin
  exact ⟨origin⟩

end Silver.Packages.ProtectedObjects.Specification
