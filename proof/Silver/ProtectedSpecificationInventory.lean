module

public import Silver.ProtectedPackageTypes
public import Silver.ProtectedPackageCellFields
public import Silver.ApplicationPackageSpecificationOriginalInventory
public import Silver.ApplicationPackageEntrySeedRows

@[expose] public section

/-! Public constant loads from the actual current specification traversal.
Protected dispatches retain their original reader invocation; ordinary items
retain their physical source and complete initializer obligations. -/
namespace Silver.Packages.ProtectedObjects.Specification
open Compose Compose.Expressions PackageBindings ApplicationPackageDeclarations
open ApplicationPackageNames ApplicationPackageInitializers ApplicationPackageObjectRows
open ApplicationPackageExportRows

theorem package_ready_same {reader text before after}
    (step : packageStep reader text before = .ready after) : before = after := by
  dsimp only [packageStep] at step
  split at step
  · exact SpecificationStep.ready.inj step
  · split at step
    · dsimp only [protectedItem, continueSpecification] at step
      split at step <;> (try contradiction)
      split at step <;> contradiction
    · split at step
      · contradiction
      · exact specification_ready_same step

theorem package_ordinary_next {reader text before after}
    (ordinary : packageWord text before.exports.position "protected" = 0)
    (step : packageStep reader text before = .next after) :
    specificationStep (modelSpecificationCalls reader) text before = .next after := by
  dsimp only [packageStep] at step
  split at step
  · contradiction
  · simp only [ordinary, ne_eq, not_true_eq_false, ite_false] at step
    split at step
    · contradiction
    · exact step

/-- The nested reader returns the same public binding tables; its private
components do not become constant loads in the package's public frame. -/
theorem package_protected_exports {reader text before after}
    (selected : packageWord text before.exports.position "protected" ≠ 0)
    (step : packageStep reader text before = .next after) :
    (read reader text before.exports before.info).exports.position ≠ 0 ∧
      after.exports.scalarNames = before.exports.scalarNames ∧
      after.exports.booleanNames = before.exports.booleanNames := by
  obtain ⟨notEnd, accepted, _⟩ := CellHistory.protected_next selected step
  simp only [packageStep, notEnd, ne_eq, not_true_eq_false, ite_false, selected] at step
  dsimp only [protectedItem] at step
  rw [ite_eq_right accepted] at step
  obtain ⟨same, _⟩ := continue_specification_next step
  rw [same]
  have exports := read_exports reader text before.exports before.info accepted
  refine ⟨accepted, ?_, ?_⟩
  · simpa only using congrArg ParserState.scalarNames exports
  · simpa only using congrArg ParserState.booleanNames exports

/-- The public rows occur in source order even across a protected declaration.
Every constructor records the actual current dispatch. -/
inductive ExportHistory (reader : BooleanElaboration.Native.Reader) (text : Source) :
    SpecificationState → List SpecificationItem → SpecificationState → Prop
  | ready {state} (step : packageStep reader text state = .ready state) :
      ExportHistory reader text state [] state
  | ordinary {row rows last}
      (step : packageStep reader text row.before = .next row.after)
      (original : specificationStep (modelSpecificationCalls reader) text row.before = .next row.after)
      (source : row.inventory.SourceAt reader text row.before row.after)
      (rest : ExportHistory reader text row.after rows last) :
      ExportHistory reader text row.before (row :: rows) last
  | privateObject {before after rows last}
      (selected : packageWord text before.exports.position "protected" ≠ 0)
      (step : packageStep reader text before = .next after)
      (rest : ExportHistory reader text after rows last) :
      ExportHistory reader text before rows last

theorem packageLoop_export_history (reader : BooleanElaboration.Native.Reader) {text : Source}
    (valid : ValidText text) (state : SpecificationState)
    (typed : SpecificationMetadataTypes.StateTyped text state)
    (accepted : (packageLoop reader text state).exports.position ≠ 0) :
    ∃ last rows, ExportHistory reader text state rows last ∧
      finishSpecification (modelSpecificationCalls reader) text last = packageLoop reader text state ∧
      Predicate.discharged (specificationObligations text rows) = true := by
  have nextTyped := PackageTypes.step reader valid state typed
  cases step : packageStep reader text state with
  | returned result =>
    have stopped : packageLoop reader text state = result := by rw [packageLoop, step]
    rw [stopped] at accepted
    have rejected := CellHistory.step_rejected reader text state
    rw [step] at rejected
    exact False.elim (accepted rejected)
  | ready last =>
    have same := package_ready_same step
    cases same
    refine ⟨state, [], .ready step, ?_, rfl⟩
    rw [packageLoop, step]
  | next following =>
    have continued : packageLoop reader text state = packageLoop reader text following := by
      rw [packageLoop, step]
    rw [continued] at accepted ⊢
    rw [step] at nextTyped
    obtain ⟨last, rows, rest, finished, checked⟩ :=
      packageLoop_export_history reader valid following nextTyped accepted
    by_cases selected : packageWord text state.exports.position "protected" ≠ 0
    · exact ⟨last, rows, .privateObject selected step rest, finished, checked⟩
    · have absent : packageWord text state.exports.position "protected" = 0 := by omega
      have ordinary := package_ordinary_next absent step
      obtain ⟨inventory, source, headChecked⟩ := specification_next_inventory reader valid typed.2 ordinary
      refine ⟨last, ⟨state, following, inventory⟩ :: rows,
        .ordinary (row := ⟨state, following, inventory⟩) step ordinary source rest, finished, ?_⟩
      simp only [specificationObligations, List.flatMap_cons, Predicate.discharged_append] at checked ⊢
      rw [headChecked, checked]
      rfl
termination_by text.length + 1 - state.exports.position
decreasing_by
  obtain ⟨advance, bound⟩ := package_step_progress (reader := reader) ‹_›
  omega

theorem ExportHistory.seed_bounds {reader text before rows last}
    (history : ExportHistory reader text before rows last) :
    ∀ seed ∈ specificationSeeds rows, seed.identity ≤ text.length := by
  induction history with
  | ready => simp [specificationSeeds]
  | privateObject _ _ _ ih => exact ih
  | @ordinary row rows last _ _ source _ ih =>
    intro seed member
    simp only [specificationSeeds, List.filterMap_cons] at member
    cases selected : row.inventory.seed with
    | none =>
      simp only [selected] at member
      exact ih seed member
    | some first =>
      simp only [selected, List.mem_cons] at member
      rcases member with rfl | later
      · exact SpecificationSyntax.seed_bound source selected
      · exact ih seed later

theorem ExportHistory.seeds_valid {reader text before rows last}
    (history : ExportHistory reader text before rows last) (valid : ValidText text)
    (typed : SpecificationMetadataTypes.StateTyped text before) :
    ∀ seed ∈ specificationSeeds rows, seed.Valid := by
  induction history with
  | ready => simp [specificationSeeds]
  | privateObject _ step _ ih =>
    have following := PackageTypes.step reader valid _ typed
    rw [step] at following
    exact ih following
  | @ordinary row rows last step _ source _ ih =>
    have following := PackageTypes.step reader valid _ typed
    rw [step] at following
    intro seed member
    simp only [specificationSeeds, List.filterMap_cons] at member
    cases selected : row.inventory.seed with
    | none =>
      simp only [selected] at member
      exact ih following seed member
    | some first =>
      simp only [selected, List.mem_cons] at member
      rcases member with rfl | later
      · exact SpecificationSyntax.seed_valid source typed.2 selected
      · exact ih following seed later

theorem ExportHistory.seed_rows {reader text before rows last}
    (history : ExportHistory reader text before rows last) {ranges : SharedRanges}
    (ordered : FrameOrder before.exports) (initial : ConstantRangeRows ranges before.exports.scalarNames) :
    FrameOrder last.exports ∧
      ConstantRangeRows (seedRanges ranges (specificationSeeds rows)) last.exports.scalarNames := by
  induction history generalizing ranges with
  | ready => exact ⟨ordered, initial⟩
  | privateObject selected step _ ih =>
    obtain ⟨_, integers, booleans⟩ := package_protected_exports selected step
    exact ih (reframe ordered integers booleans (Nat.le_of_lt (package_step_progress step).1))
      (by rwa [integers])
  | @ordinary row rows last _ _ source _ ih =>
    obtain ⟨nextOrder, _, nextRows⟩ := SpecificationSyntax.seed_rows source ordered initial
    have checked := ih nextOrder nextRows
    cases selected : row.inventory.seed <;>
      simpa only [specificationSeeds, List.filterMap_cons, selected, seedRanges, Option.toList,
        List.map_cons, List.map_nil, initializerDomains] using checked

structure ExportSource (reader : BooleanElaboration.Native.Reader) (text : Source)
    (info : Metadata) (result : SpecificationResult) where
  first : SpecificationState
  last : SpecificationState
  rows : List SpecificationItem
  entered : specificationStart (modelSpecificationCalls reader) text info = .loop first
  history : ExportHistory reader text first rows last
  finished : finishSpecification (modelSpecificationCalls reader) text last = result
  discharged : Predicate.discharged (specificationObligations text rows) = true

/-- Accepted Current reading constructs the source inventory before any body
or action semantics is supplied. -/
theorem readPackage_export_source (reader : BooleanElaboration.Native.Reader) {text : Source}
    (valid : ValidText text) (info : Metadata) (typed : info.Typed)
    (accepted : (readPackage reader text info).exports.position ≠ 0) :
    Nonempty (ExportSource reader text info (readPackage reader text info)) := by
  have entry := SpecificationMetadataTypes.start reader valid info typed
  have rows := start_rows (modelSpecificationCalls reader) text info
  cases started : specificationStart (modelSpecificationCalls reader) text info with
  | returned result =>
    have stopped : readPackage reader text info = result := by rw [readPackage, started]
    rw [stopped] at accepted
    rw [started] at rows
    exact False.elim (accepted rows)
  | loop state =>
    have entered : readPackage reader text info = packageLoop reader text state := by
      rw [readPackage, started]
    rw [entered] at accepted ⊢
    rw [started] at entry
    obtain ⟨last, items, history, finished, checked⟩ :=
      packageLoop_export_history reader valid state entry accepted
    exact ⟨⟨state, last, items, started, history, finished, checked⟩⟩

end Silver.Packages.ProtectedObjects.Specification
