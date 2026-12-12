module

public import Silver.ProtectedActionInventory
public import Silver.ProtectedOrdinaryInitialLibrary

@[expose] public section
noncomputable section

namespace Silver.ApplicationAdmission.Current
open Compose PackageBindings ApplicationUnits ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageNames
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open Packages Packages.ProtectedObjects

/-- The protected prefix inventory is tied to the same source, footer and
callable library later consumed by the ordinary completion loop. -/
structure InitialInventory {sources : Bundle}
    {length : (OriginalFile.packed sources .packageBody).prefixBytes.length ≤ maxSourceLength}
    {reader cells base ambient calls result}
    (parsed : ParsedPackage reader (.packed sources .packageBody) length cells base ambient calls sources result)
    (specified : Specification.ExportSource reader (sources.prefix .packageSpecification)
      {units := sources.units} parsed.specification)
    (p : Prefix) (library : RoutineLibrary) (checks : List Predicate.Check) : Prop where
  original : InitialLibrarySource parsed specified p library
  checked :
    let file := OriginalFile.packed sources .packageBody
    let completion := PackageReaders.completionCalls file length reader cells base
    let step := Completion.step (MainPhysical.expression file) completion
    let text := sources.prefix .packageBody
    (parsed.actionOuter.info.protectedObject = {} ∧ p = {} ∧ library = .empty ∧ checks = []) ∨
      ∃ saved inner rows ended,
        BodyFrame.Entry text parsed.actionOuter.globals parsed.actionOuter.info saved inner ∧
        BodyFrame.Completions step text inner saved rows ended ∧ ended.globals.position ≠ 0 ∧
        parsed.history.before.info = {ended.info with protectedBodyEnd := BodyFrame.footerName text ended.globals.position} ∧
        ActionRuntime.Inventory file completion
          (Mixed.ControlNative.PackageBody.ordinaryCalls file length reader cells base)
          (sources.prefix .packageSpecification) parsed.specification specified.seeds
          {} .empty rows p library checks

attribute [local irreducible] BodyFrame.readBodyWith

theorem InitialLibrarySource.inventory {sources : Bundle}
    {length : (OriginalFile.packed sources .packageBody).prefixBytes.length ≤ maxSourceLength}
    {reader cells base ambient calls result}
    {parsed : ParsedPackage reader (.packed sources .packageBody) length cells base ambient calls sources result}
    {specified p library} (source : InitialLibrarySource parsed specified p library) :
    ∃ checks, InitialInventory parsed specified p library checks := by
  have route := source.route
  dsimp only at route
  rcases route with ⟨absent, _, emptyPrefix, emptyLibrary⟩ | ⟨_, before, saved, inner, rows, ended,
    entry, history, live, _, _, _, footer, _, _, installed, _⟩
  · exact ⟨[], source, .inl ⟨absent, emptyPrefix, emptyLibrary, rfl⟩⟩
  · obtain ⟨checks, inventory⟩ := installed.inventory
    have metadata : parsed.history.before.info =
        {ended.info with protectedBodyEnd := BodyFrame.footerName (sources.prefix .packageBody) ended.globals.position} :=
      (congrArg UnitState.info before).trans footer
    exact ⟨checks, source, .inr ⟨saved, inner, rows, ended, entry, history, live, metadata, inventory⟩⟩

theorem InitialInventory.fragment {sources : Bundle}
    {length : (OriginalFile.packed sources .packageBody).prefixBytes.length ≤ maxSourceLength}
    {reader cells base ambient calls result}
    {parsed : ParsedPackage reader (.packed sources .packageBody) length cells base ambient calls sources result}
    {specified p library checks} (inventory : InitialInventory parsed specified p library checks) :
    ∀ check ∈ checks, check.InFragment := by
  have checked := inventory.checked
  dsimp only at checked
  rcases checked with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, actions⟩
  · simp
  · exact actions.fragment

end Silver.ApplicationAdmission.Current
