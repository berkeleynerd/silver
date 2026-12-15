module

public import Silver.ProtectedActionLibraryHistory
public import Silver.ProtectedActionRowSources
public import Silver.ProtectedStateSchemaPrefix

@[expose] public section
noncomputable section

namespace Silver.ApplicationAdmission.Current
open Compose Compose.Expressions PackageBindings ApplicationUnits ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageRoutineSources
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open Packages.ProtectedObjects ActionSource ActionRuntime

/-- The final metadata guard validates the complete state schema. The private
entry retains its exact declaration prefix, so no additional component-domain
assumption is needed before constructing the first protected operation. -/
theorem ParsedPackage.action_schema {reader file length cells base ambient calls sources result saved inner}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) (valid : sources.Valid)
    (entry : BodyFrame.Entry (sources.prefix .packageBody) parsed.actionOuter.globals
      parsed.actionOuter.info saved inner) : saved.stateSchema.Valid := by
  have domains := parsed.native_domains valid
  have complete := parsed.complete
  simp only [completeMetadata, Bool.and_eq_true] at complete
  have final := parsed.body.info.stateSchema_valid domains.2.2 complete.1.1.1
  have outer := (parsed.action_outer_source valid).1
  have savedStates : saved.states = parsed.specification.info.states :=
    (show saved.states = parsed.actionOuter.info.states from entry.name ▸ rfl).trans outer
  apply Metadata.stateSchema_valid_of_prefix (after := parsed.body.info) _ final
  rw [savedStates, parsed.states]
  exact ⟨_, rfl⟩

theorem ParsedPackage.action_entry_first {reader file length cells base ambient calls sources result saved inner}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) (valid : sources.Valid)
    (entry : BodyFrame.Entry (sources.prefix .packageBody) parsed.actionOuter.globals
      parsed.actionOuter.info saved inner) : (sources.units .packageBody).first ≤ inner.position := by
  have cursor := ActionSource.unit_start_positions (reader := reader)
    (completion := PackageReaders.completion file length reader cells base) parsed.action_outer_started
  have units : parsed.specification.info.units = sources.units := by
    rw [← parsed.specified]
    exact Specification.readPackage_units reader (sources.prefix .packageSpecification) {units := sources.units}
  rw [units] at cursor
  have header := entry_header_progress entry (parsed.action_outer_source valid).2.2.2
  rw [entry_cursor entry]
  exact Nat.le_trans (Nat.le_of_lt cursor.1) (Nat.le_of_lt header.1)

/-- The current accepted package constructs every protected callable from
its own source, starting from the actual empty completed prefix. The retained
history contains a checked body for each operation, including unused members. -/
theorem ParsedPackage.action_library {sources : Bundle}
    {length : (OriginalFile.packed sources .packageBody).prefixBytes.length ≤ maxSourceLength}
    {reader cells base ambient calls result saved inner rows final}
    (parsed : ParsedPackage reader (.packed sources .packageBody) length cells base ambient calls sources result)
    (valid : sources.Valid)
    (entry : BodyFrame.Entry (sources.prefix .packageBody) parsed.actionOuter.globals
      parsed.actionOuter.info saved inner)
    (history : BodyFrame.Completions
      (Completion.step (MainPhysical.expression (.packed sources .packageBody))
        (PackageReaders.completionCalls (.packed sources .packageBody) length reader cells base))
      (sources.prefix .packageBody) inner saved rows final)
    (positive : final.globals.position ≠ 0) :
    ∃ specified : Specification.ExportSource reader (sources.prefix .packageSpecification)
        {units := sources.units} parsed.specification,
      ∃ p library,
        LibraryHistory (.packed sources .packageBody)
          (PackageReaders.completionCalls (.packed sources .packageBody) length reader cells base)
          (Mixed.ControlNative.PackageBody.ordinaryCalls (.packed sources .packageBody) length reader cells base)
          (sources.prefix .packageSpecification) parsed.specification specified.seeds
          {} .empty rows p library ∧
        PrefixFacts final.info p library ∧ p.locals = [] := by
  obtain ⟨specified⟩ := parsed.export_source valid
  have initial : saved.completed = 0 := entry.name ▸ entry.empty
  have starts := completion_starts history (parsed.action_entry_first valid entry)
  have rowsSource := parsed.action_row_sources valid entry history positive
  have accepted := completion_library (.package specified) parsed.specificationAccepted
    (specification_prefix_valid sources valid .packageSpecification) (specification_seed_typed sources valid.1)
    (file := .packed sources .packageBody) valid (specification_prefix_valid sources valid .packageBody)
    history positive rowsSource starts (parsed.action_schema valid entry) (PrefixFacts.initial saved initial) rfl
  exact ⟨specified, accepted⟩

end Silver.ApplicationAdmission.Current
