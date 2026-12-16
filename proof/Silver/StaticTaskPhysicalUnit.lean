module

public import Silver.StaticTaskInspectNative
public import Silver.ProtectedPhysicalUnit
public import Silver.ProtectedPhysicalCompletion
public import Silver.ProtectedBodyNative
public import Silver.ScalarInitializerPackedImportModel

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.InspectNative
open Compose Compose.Expressions ApplicationUnits ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageFrameLayout ApplicationPackageObjectRows ApplicationPackageRoutineClosedFrames
open ApplicationPackageSourceBridge (WrapperStorage)
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers
open MainPhysical.Application ActionSource

variable {ctx : CurrentTools.Context} {sources : Bundle}

private theorem initial_frame {calls text info first}
    (entered : specificationStart calls text info = .loop first) :
    first.exports.scalarNames = [] ∧ first.exports.booleanNames = [] ∧ Tables first.exports := by
  dsimp only [specificationStart] at entered
  split at entered
  · contradiction
  · split at entered
    · contradiction
    · cases entered
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem header_states {calls text exports info outer}
    (started : startUnit calls text exports info = .continued outer) :
    outer.info.states = info.states := by
  dsimp only [startUnit] at started
  split at started
  · contradiction
  · split at started
    · contradiction
    · cases started
      rfl

/-- The protected declaration is the first item after the package header.
Its private components do not enter the public frame passed to the body. -/
private theorem public_frame (d : Declared ctx sources) {outer}
    (started : startUnit d.calls (sources.prefix .packageBody) d.spec.exports d.spec.info = .continued outer) :
    FrameOrder outer.globals ∧ Tables outer.globals ∧ RowsBefore outer.globals outer.info.states := by
  obtain ⟨integers, flags, tables⟩ := initial_frame d.entered
  have frame : d.spec.exports.scalarNames = [] ∧ d.spec.exports.booleanNames = [] ∧ Tables d.spec.exports := by
    rw [← d.specified, Specification.read_exports _ _ _ _ (by rw [d.specified]; exact d.present)]
    exact ⟨integers, flags, tables.dynamicFirst, tables.names, tables.arrayNames⟩
  obtain ⟨scalars, booleans⟩ := Initialization.startUnit_value_tables started
  have ints : integerRows outer.globals = [] := by simp only [integerRows, scalars, frame.1, List.map_nil]
  have bools : flagRows outer.globals = [] := by simp only [flagRows, booleans, frame.2.1, List.map_nil]
  refine ⟨?_, unitStart_tables frame.2.2 started, ?_⟩
  · unfold FrameOrder
    rw [ints, bools]
    exact ⟨⟨.nil, by simp⟩, ⟨.nil, by simp⟩⟩
  · exact ⟨by simp [ints], by simp [bools]⟩

/-- Derive the completion domain at the actual protected entry. The component
readings establish nonempty bounds before any operation or metadata check.
No completion has yet run, so the completed-function condition is vacuous. -/
theorem completion_prefix (d : Declared ctx sources) {outer saved inner}
    (guard : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) d.spec.exports = true)
    (started : startUnit d.calls (sources.prefix .packageBody) d.spec.exports d.spec.info = .continued outer)
    (entry : BodyFrame.Entry (sources.prefix .packageBody) outer.globals outer.info saved inner) :
    MainPhysical.WorkerScanner.PackageCompletion.Prefix (.packed sources .packageBody) inner saved := by
  have size := specification_prefix_valid sources d.valid .packageSpecification
  have bodySize := specification_prefix_valid sources d.valid .packageBody
  have first := SpecificationMetadataTypes.start ctx.booleans.condition size {units := sources.units}
    (specification_seed_typed sources d.valid.1)
  rw [d.entered] at first
  have spec := Specification.read_typed ctx.booleans.condition size d.first.exports first.2 d.first.info first.1
  rw [d.specified] at spec
  let step := PackageReaders.completion (.packed sources .packageBody) (bodyLength d.valid.1)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
  have domain := unitReaders_entry_domain ctx.booleans.condition step bodySize d.spec.exports
    ⟨spec.2.typed, guard⟩ d.spec.info spec.1 started
  have native := entry.domain bodySize domain.frame domain.metadata
  have cursor := unit_start_positions (reader := ctx.booleans.condition) (completion := step) started
  rw [d.units] at cursor
  have separate : (sources.prefix .packageSpecification).length < outer.globals.position := by
    rw [sources.prefix_length d.valid .packageSpecification]
    have joined := d.valid.2.2.2.1
    have span := sources.span_bounds d.valid .packageSpecification
    omega
  have advanced := entry_header_progress entry cursor.2
  have states := header_states started
  have live : (Specification.read ctx.booleans.condition (sources.prefix .packageSpecification)
      d.first.exports d.first.info).exports.position ≠ 0 := by rw [d.specified]; exact d.present
  obtain ⟨history⟩ := Specification.declaration_history _ _ _ _ live
  rw [d.specified] at history
  have positions := history.positions d.present
  obtain ⟨order, tables, before⟩ := public_frame d started
  have source : EntrySources (sources.prefix .packageBody) outer.globals.scalarNames outer.globals outer.info := by
    refine ⟨order, tables, fun _ member => member, ?_, before, ?_⟩
    · rw [states]
      exact positions.ordered
    · rw [states]
      intro cell member
      have span := positions.bounds cell member
      exact Nat.lt_trans (Nat.lt_of_lt_of_le span.2.1 span.2.2) (Nat.lt_trans separate advanced.1)
  have installed := entry_source entry source
  have declared : StateDeclarations (sources.prefix .packageSpecification) outer.info.states := by
    rw [states]
    exact history.component_declarations d.present
  refine ⟨native.1, native.2, installed.tables, installed.source,
    OrdinaryState.StateNames.of_declarations
      (entry_declarations entry declared (PackageNoCalls.specification_body_prefix d.valid)), ?_, ?_, ?_⟩
  · have savedStates : saved.states = outer.info.states := entry.name ▸ rfl
    rw [savedStates, states]
    exact history.nonempty_bounds size first.2 first.1 d.present
  · rw [entry_cursor entry]
    exact Nat.le_trans (Nat.le_of_lt cursor.1) (Nat.le_of_lt advanced.1)
  · have empty : saved.completed = 0 := by rw [entry.name]; exact entry.empty
    intro i positive within
    rw [empty] at within
    omega

open MainPhysical.WorkerScanner

/-- Install the same physical workers and backing as the finite package
reader at the direct call to Protected_Body_At. -/
def physicalStep (lib : SourceLibraries) (backing : PackageCompletion.ObjectStorage)
    (sources : Bundle) (represented : sources.Representable) : BodyFrame.Step :=
  let file := OriginalFile.packed sources .packageBody
  let workers := lib.readers.physical.toPhysicalWorkers
  let imports := lib.outer.install lib.base
  Completion.step (PackageCompletion.expression workers file)
    (PackageCompletion.completionCalls workers file (bodyLength represented)
      lib.readers.static.condition imports.cells backing imports.ordinary)

def Declared.modelStep (d : Declared ctx sources) : BodyFrame.Step :=
  let file := OriginalFile.packed sources .packageBody
  Completion.step (MainPhysical.expression file)
    (PackageReaders.completionCalls file (bodyLength d.valid.1)
      ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)

/-- Compare the whole returned state, including partial writes from a
rejected entry, failing operation or mismatched protected footer. -/
theorem physical_body (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : WrapperStorage) (backing : PackageCompletion.ObjectStorage)
    (d : Declared (lib.context ambient storage) sources) {outer}
    (guard : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) d.spec.exports = true)
    (started : startUnit d.calls (sources.prefix .packageBody) d.spec.exports d.spec.info = .continued outer) :
    BodyFrame.Native.implementation.eval (physicalStep lib backing sources d.valid.1)
      (sources.prefix .packageBody) outer.globals outer.info =
    BodyFrame.readBody d.modelStep (sources.prefix .packageBody) outer.globals outer.info := by
  rw [BodyFrame.Native.body_equation]
  let file := OriginalFile.packed sources .packageBody
  let imports := lib.outer.install lib.base
  have size := specification_prefix_valid sources d.valid .packageBody
  exact MainPhysical.WorkerScanner.PackageUnit.protected_equal (file := file)
    (length := bodyLength d.valid.1) (reader := lib.readers.static.condition) (cells := imports.cells)
    (globals := outer.globals) (info := outer.info) lib.readers.physical.toPhysicalWorkers
    backing imports.ordinary size
    (fun _ _ prior => PackageCompletion.equal lib.readers backing imports.ordinary d.valid size prior)
    (fun _ _ entry => completion_prefix d guard started entry)

end Silver.Packages.ProtectedObjects.StaticTasks.InspectNative
end
