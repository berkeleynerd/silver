module

public import Silver.ProtectedSpecificationInventory

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose Compose.Expressions PackageBindings ApplicationPackageDeclarations
open ApplicationPackageInitializers ApplicationPackageObjectRows ApplicationPackageExportRows

def ExportSource.seeds {reader text info result}
    (source : ExportSource reader text info result) : List ConstantSeed :=
  specificationSeeds source.rows

theorem ExportSource.first_order {reader text info result}
    (source : ExportSource reader text info result) : FrameOrder source.first.exports := by
  have ordered := start_rows (modelSpecificationCalls reader) text info
  rw [source.entered] at ordered
  exact ordered.order

private theorem initial_empty {calls : SpecificationCalls} {text : Source} {info : Metadata}
    {state : SpecificationState} (entered : specificationStart calls text info = .loop state) :
    state.exports.scalarNames = [] ∧ state.exports.booleanNames = [] := by
  dsimp only [specificationStart] at entered
  split at entered
  · cases entered
  · split at entered
    · cases entered
    · have same := SpecificationStart.loop.inj entered
      exact ⟨(congrArg (fun state : SpecificationState => state.exports.scalarNames) same).symm,
        (congrArg (fun state : SpecificationState => state.exports.booleanNames) same).symm⟩

theorem ExportSource.first_empty {reader text info result}
    (source : ExportSource reader text info result) :
    source.first.exports.scalarNames = [] ∧ source.first.exports.booleanNames = [] :=
  initial_empty source.entered

theorem ExportSource.first_typed {reader text info result}
    (source : ExportSource reader text info result) (valid : ValidText text) (typed : info.Typed) :
    SpecificationMetadataTypes.StateTyped text source.first := by
  have initial := SpecificationMetadataTypes.start reader valid info typed
  rwa [source.entered] at initial

private theorem finish_tables {calls : SpecificationCalls} {text : Source} {state : SpecificationState}
    (accepted : (finishSpecification calls text state).exports.position ≠ 0) :
    state.exports.scalarNames = (finishSpecification calls text state).exports.scalarNames ∧
      state.exports.booleanNames = (finishSpecification calls text state).exports.booleanNames := by
  dsimp only [finishSpecification] at accepted ⊢
  split at accepted
  · exact False.elim (accepted rfl)
  · rename_i checked
    rw [ite_eq_right checked]
    exact ⟨rfl, rfl⟩

theorem ExportSource.tables {reader text info result}
    (source : ExportSource reader text info result) (accepted : result.exports.position ≠ 0) :
    source.last.exports.scalarNames = result.exports.scalarNames ∧
      source.last.exports.booleanNames = result.exports.booleanNames := by
  have present : (finishSpecification (modelSpecificationCalls reader) text source.last).exports.position ≠ 0 := by
    rwa [source.finished]
  simpa only [source.finished] using finish_tables present

theorem ExportSource.seed_bounds {reader text info result}
    (source : ExportSource reader text info result) :
    ∀ seed ∈ source.seeds, seed.identity ≤ text.length := source.history.seed_bounds

theorem ExportSource.seeds_valid {reader text info result}
    (source : ExportSource reader text info result) (valid : ValidText text) (typed : info.Typed) :
    ∀ seed ∈ source.seeds, seed.Valid :=
  source.history.seeds_valid valid (source.first_typed valid typed)

/-- Every returned public Integer row is the original immutable constant's
singleton load, for an arbitrary initial range map. Private cells remain globals
and are not confused with these source-byte local identities. -/
theorem ExportSource.seed_rows {reader text info result}
    (source : ExportSource reader text info result) (accepted : result.exports.position ≠ 0)
    (ranges : SharedRanges) :
    ConstantRangeRows (seedRanges ranges source.seeds) result.exports.scalarNames := by
  have initial : ConstantRangeRows ranges source.first.exports.scalarNames := by
    simp only [source.first_empty.1, ConstantRangeRows, List.not_mem_nil, false_implies, implies_true]
  have rows := (source.history.seed_rows source.first_order initial).2
  simpa only [(source.tables accepted).1, ExportSource.seeds] using rows

theorem ExportSource.seeds_checked {reader text info result}
    (source : ExportSource reader text info result) (valid : ValidText text) (typed : info.Typed)
    (entry : SharedRanges) :
    checkInitializers entry (source.seeds.map ConstantSeed.initializer) =
      some (initializerDomains entry (source.seeds.map ConstantSeed.initializer)) :=
  constant_seeds_check _ entry (source.seeds_valid valid typed)

/-- The protected operations need the constants visible at their declaration.
An ordinary package supplies the complete export history. When the protected
object immediately follows the package header, its own reader establishes
an empty constant prefix before any later task declarations are consumed. -/
inductive ActionSeeds (reader : BooleanElaboration.Native.Reader) (text : Source)
    (info : Metadata) (result : SpecificationResult) where
  | package (source : ExportSource reader text info result)
  | direct (first : SpecificationState)
      (entered : specificationStart (modelSpecificationCalls reader) text info = .loop first)
      (declared : read reader text first.exports first.info = result)

namespace ActionSeeds
variable {reader text info result}

def seeds : ActionSeeds reader text info result → List ConstantSeed
  | .package source => source.seeds
  | .direct .. => []

theorem seed_bounds (source : ActionSeeds reader text info result) :
    ∀ seed ∈ source.seeds, seed.identity ≤ text.length := by
  cases source with
  | package packageSource => exact packageSource.seed_bounds
  | direct => simp [seeds]

theorem seeds_valid (source : ActionSeeds reader text info result)
    (valid : ValidText text) (typed : info.Typed) : ∀ seed ∈ source.seeds, seed.Valid := by
  cases source with
  | package packageSource => exact packageSource.seeds_valid valid typed
  | direct => simp [seeds]

theorem seed_rows (source : ActionSeeds reader text info result) (accepted : result.exports.position ≠ 0)
    (ranges : SharedRanges) :
    ConstantRangeRows (seedRanges ranges source.seeds) result.exports.scalarNames := by
  cases source with
  | package packageSource => exact packageSource.seed_rows accepted ranges
  | direct first entered declared =>
    subst result
    have empty := (initial_empty entered).1
    rw [read_exports reader text first.exports first.info accepted]
    intro row member
    change row ∈ first.exports.scalarNames at member
    rw [empty] at member
    cases member

end ActionSeeds
end Silver.Packages.ProtectedObjects.Specification
