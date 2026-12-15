module

public import Silver.ScalarWorkerPackageGlobalScope
public import Silver.ProtectedPackageTypes
public import Silver.ProtectedPackageCellFields
public import Silver.ProtectedSpecificationInventory

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageSpecification
open Compose Compose.Expressions ApplicationPackageDeclarations ApplicationPackageInitializers
open Packages.ProtectedObjects

/-- The ordinary value workers' domain at each original package prefix. The
private declaration preserves this public frame on its successful return. -/
def Domain (text : Source) (state : SpecificationState) : Prop :=
  ReaderFrame text state.exports ∧ PackageNoCalls.GlobalScope text state.exports

theorem domain_start {reader text info state}
    (entered : specificationStart (modelSpecificationCalls reader) text info = .loop state) :
    Domain text state := by
  have framed := specification_start_framed reader text info
  rw [entered] at framed
  exact ⟨framed, PackageNoCalls.specification_scope_start entered⟩

theorem domain_next {reader text before after} (valid : ValidText text)
    (prior : Domain text before) (step : Specification.packageStep reader text before = .next after) :
    Domain text after := by
  dsimp only [Specification.packageStep] at step
  split at step
  · cases step
  · split at step
    · dsimp only [Specification.protectedItem] at step
      split at step
      · cases step
      · rename_i accepted
        obtain ⟨rfl, _⟩ := continue_specification_next step
        have exports := Specification.read_exports reader text before.exports before.info accepted
        have bound := ((Specification.read_post reader text before.exports before.info).2.2 accepted).2.2.1
        change ReaderFrame text (Specification.read reader text before.exports before.info).exports ∧ _
        rw [exports]
        exact ⟨(prior.1.at_position bound).hidden_name
            (hideName text before.exports.hiding
              (skipAt text (ApplicationPackageNames.packageWord text before.exports.position "protected"))
              (nameAfter text (skipAt text (ApplicationPackageNames.packageWord text before.exports.position "protected")))),
          ⟨prior.2.rows, prior.2.strings, prior.2.dynamic, prior.2.arrays, prior.2.elaborated⟩⟩
    · split at step
      · cases step
      · have framed := specification_step_framed reader valid before prior.1
        rw [step] at framed
        exact ⟨framed, prior.2.specification_next valid prior.1 step⟩

private theorem finish_scope {reader text state}
    (scope : PackageNoCalls.GlobalScope text state.exports)
    (accepted : (finishSpecification (modelSpecificationCalls reader) text state).exports.position ≠ 0) :
    PackageNoCalls.GlobalScope text (finishSpecification (modelSpecificationCalls reader) text state).exports := by
  dsimp only [finishSpecification] at accepted ⊢
  split at accepted
  · exact False.elim (accepted rfl)
  · rename_i checked
    rw [ite_eq_right checked]
    exact ⟨scope.rows, scope.strings, scope.dynamic, scope.arrays, scope.elaborated⟩

private theorem loop_scope (reader : BooleanElaboration.Native.Reader) (text : Source)
    (valid : ValidText text) (state : SpecificationState) (prior : Domain text state)
    (accepted : (Specification.packageLoop reader text state).exports.position ≠ 0) :
    PackageNoCalls.GlobalScope text (Specification.packageLoop reader text state).exports := by
  cases step : Specification.packageStep reader text state with
  | returned result =>
    rw [Specification.packageLoop, step] at accepted
    have rejected := Specification.CellHistory.step_rejected reader text state
    rw [step] at rejected
    exact False.elim (accepted rejected)
  | ready final =>
    cases Specification.package_ready_same step
    rw [Specification.packageLoop, step] at accepted ⊢
    exact finish_scope prior.2 accepted
  | next following =>
    rw [Specification.packageLoop, step] at accepted ⊢
    exact loop_scope reader text valid following (domain_next valid prior step) accepted
termination_by text.length + 1 - state.exports.position
decreasing_by
  obtain ⟨advance, bound⟩ := Specification.package_step_progress (reader := reader) ‹_›
  omega

/-- Derive the actual Current package-body entry scope from the specification
read, without assuming acceptance of any later body or Main. -/
theorem selected_scope {reader text info result} (valid : ValidText text)
    (specified : Specification.readPackage reader text info = result)
    (accepted : result.exports.position ≠ 0) : PackageNoCalls.GlobalScope text result.exports := by
  subst result
  unfold Specification.readPackage at accepted ⊢
  cases entry : specificationStart (modelSpecificationCalls reader) text info with
  | returned result =>
    rw [entry] at accepted
    dsimp only [specificationStart] at entry
    split at entry
    · cases entry
      exact False.elim (accepted rfl)
    · split at entry
      · cases entry
        exact ⟨PackageNoCalls.GlobalNames.empty _, rfl, rfl, rfl, ScalarExpression.static_empty⟩
      · cases entry
  | loop state =>
    rw [entry] at accepted
    exact loop_scope reader text valid state (domain_start entry) accepted

namespace CompletedCount
open Specification

private def memberInfo : Step Specification.State Specification.State → PackageBindings.Metadata
  | .rejected info => info
  | .finished state | .next state => state.info

private def componentInfo : Step Specification.State SpecificationResult → PackageBindings.Metadata
  | .rejected info => info
  | .finished result => result.info
  | .next state => state.info

private theorem member (reader : BooleanElaboration.Native.Reader) (text : Source) (state : Specification.State) :
    (memberInfo (Specification.signatureStep (modelReaders reader) text state)).completed = state.info.completed := by
  have same := congrArg PackageBindings.Metadata.completed
    (readMemberSignature_exec text state.inner state.info).retains_fields
  change (readMemberSignature text state.inner state.info).info.completed = state.info.completed at same
  dsimp only [Specification.signatureStep]
  repeat' first | exact same | rfl | split

private theorem finish (text : Source) (state : Specification.State) :
    (Specification.finish text state).info.completed = state.info.completed := by
  dsimp only [Specification.finish, finishWith]
  split <;> rfl

private theorem component (reader : BooleanElaboration.Native.Reader) (text : Source) (state : Specification.State) :
    (componentInfo (componentStep (modelReaders reader) text state)).completed = state.info.completed := by
  dsimp only [componentStep]
  split
  · exact finish text state
  · split
    · rfl
    · split <;> rfl

private theorem components (reader : BooleanElaboration.Native.Reader) (text : Source) (state : Specification.State) :
    (readComponents reader text state).info.completed = state.info.completed := by
  have same := component reader text state
  cases selected : componentStep (modelReaders reader) text state with
  | rejected info =>
    rw [selected] at same
    rw [readComponents, selected]
    exact same
  | finished result =>
    rw [selected] at same
    rw [readComponents, selected]
    exact same
  | next following =>
    rw [selected] at same
    rw [readComponents, selected]
    exact (components reader text following).trans same
termination_by text.length + 1 - state.inner.position
decreasing_by
  obtain ⟨advance, bound⟩ := component_progress (reader := reader) ‹_›
  omega

private theorem members (reader : BooleanElaboration.Native.Reader) (text : Source) (state : Specification.State) :
    (readMembers reader text state).info.completed = state.info.completed := by
  have same := member reader text state
  cases selected : Specification.signatureStep (modelReaders reader) text state with
  | rejected info =>
    rw [selected] at same
    rw [readMembers, selected]
    exact same
  | finished privatePart =>
    rw [selected] at same
    rw [readMembers, selected]
    exact (components reader text privatePart).trans same
  | next following =>
    rw [selected] at same
    rw [readMembers, selected]
    exact (members reader text following).trans same
termination_by text.length + 1 - state.inner.position
decreasing_by
  obtain ⟨advance, bound⟩ := member_progress (reader := reader) ‹_›
  omega

private theorem declaration (reader : BooleanElaboration.Native.Reader) (text : Source)
    (outer : ParserState) (info : PackageBindings.Metadata) :
    (Specification.read reader text outer info).info.completed = info.completed := by
  unfold Specification.read
  generalize selected : Specification.start text outer info = entered
  have same : (memberInfo entered).completed = info.completed := by
    rw [← selected]
    dsimp only [Specification.start]
    split <;> rfl
  cases entered with
  | rejected partialInfo => exact same
  | finished state | next state => exact (members reader text state).trans same

private theorem ordinary (reader : BooleanElaboration.Native.Reader) (text : Source) (state : SpecificationState) :
    (CellHistory.stepInfo (specificationStep (modelSpecificationCalls reader) text state)).completed = state.info.completed := by
  have same := congrArg PackageBindings.Metadata.completed
    (readSignature_exec text state.exports state.info false).retains_fields
  change (readSignature text state.exports state.info false).info.completed = state.info.completed at same
  dsimp only [specificationStep, specificationRoutine, specificationSubtype, specificationObject,
    appendExport, continueSpecification]
  repeat' first | exact same | rfl | split

private theorem package_step (reader : BooleanElaboration.Native.Reader) (text : Source) (state : SpecificationState) :
    (CellHistory.stepInfo (packageStep reader text state)).completed = state.info.completed := by
  have same := declaration reader text state.exports state.info
  dsimp only [packageStep]
  split
  · rfl
  · split
    · dsimp only [protectedItem]
      split
      · exact same
      · dsimp only [continueSpecification]
        split <;> exact same
    · split
      · rfl
      · exact ordinary reader text state

private theorem package_finish (calls : SpecificationCalls) (text : Source) (state : SpecificationState) :
    (finishSpecification calls text state).info.completed = state.info.completed := by
  dsimp only [finishSpecification]
  split <;> rfl

private theorem package_loop (reader : BooleanElaboration.Native.Reader) (text : Source) (state : SpecificationState) :
    (packageLoop reader text state).info.completed = state.info.completed := by
  have same := package_step reader text state
  cases selected : packageStep reader text state with
  | returned result =>
    rw [selected] at same
    rw [packageLoop, selected]
    exact same
  | ready finalState =>
    rw [selected] at same
    rw [packageLoop, selected]
    exact (package_finish _ _ _).trans same
  | next following =>
    rw [selected] at same
    rw [packageLoop, selected]
    exact (package_loop reader text following).trans same
termination_by text.length + 1 - state.exports.position
decreasing_by
  obtain ⟨advance, bound⟩ := package_step_progress (reader := reader) ‹_›
  omega

private def startInfo : SpecificationStart → PackageBindings.Metadata
  | .returned result => result.info
  | .loop state => state.info

private theorem package_start (reader : BooleanElaboration.Native.Reader) (text : Source) (info : PackageBindings.Metadata) :
    (startInfo (specificationStart (modelSpecificationCalls reader) text info)).completed = info.completed := by
  dsimp only [specificationStart]
  split
  · rfl
  · split <;> rfl

end CompletedCount

/-- A specification only declares routines. Neither successful private/public
prefixes nor their partial rejection can mark a body as completed. -/
theorem readPackage_completed (reader : BooleanElaboration.Native.Reader) (text : Source) (info : PackageBindings.Metadata) :
    (Specification.readPackage reader text info).info.completed = info.completed := by
  have same := CompletedCount.package_start reader text info
  cases entered : specificationStart (modelSpecificationCalls reader) text info with
  | returned result =>
    rw [entered] at same
    rw [Specification.readPackage, entered]
    exact same
  | loop state =>
    rw [entered] at same
    rw [Specification.readPackage, entered]
    exact (CompletedCount.package_loop reader text state).trans same

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageSpecification
