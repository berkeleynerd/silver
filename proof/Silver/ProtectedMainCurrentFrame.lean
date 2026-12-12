module

public import Silver.ApplicationAdmissionPackageDomains
public import Silver.ProtectedApplicationExports

@[expose] public section

namespace Silver.ApplicationAdmission.Current
open Compose ApplicationUnits ApplicationPackageDeclarations ApplicationPackageFrames
open Packages.ProtectedObjects
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers ScalarFunctions.ExpressionFunctions.PackageNative

attribute [local irreducible] Specification.readPackage PackageReaders.readUnit

/-- The package history available before Main runs supplies its complete
native domains, even if Main subsequently rejects. -/
theorem ParsedPackage.mainDomains {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) (valid : sources.Valid) :
    ReaderFrame (sources.prefix .packageBody) parsed.specification.exports ∧
      ReaderFrame (sources.pool.take sources.used) parsed.specification.exports ∧
      parsed.body.info.Typed ∧ parsed.body.info.units = sources.units := by
  have specificationTyped := Specification.readPackage_typed reader
    (specification_prefix_valid sources valid .packageSpecification) {units := sources.units}
    (specification_seed_typed sources valid.1)
  rw [parsed.specified] at specificationTyped
  have bodyFramed : ReaderFrame (sources.prefix .packageBody) parsed.specification.exports :=
    ⟨specificationTyped.2.typed, parsed.bodyState⟩
  have mainFramed : ReaderFrame (sources.pool.take sources.used) parsed.specification.exports :=
    ⟨specificationTyped.2.typed, parsed.mainState⟩
  have bodyTyped : parsed.body.info.Typed := by
    have typed := PackageReaders.readUnit_typed file length reader cells base ambient
      (sources.prefix .packageBody) parsed.specification.exports parsed.specification.info
      (specification_prefix_valid sources valid .packageBody) bodyFramed specificationTyped.1
      (by rw [parsed.parsed]; exact parsed.bodyAccepted)
    rwa [parsed.parsed] at typed
  have units : parsed.body.info.units = sources.units := by
    have specified := Specification.readPackage_units reader (sources.prefix .packageSpecification) {units := sources.units}
    rw [parsed.specified] at specified
    exact parsed.history.units.trans specified
  exact ⟨bodyFramed, mainFramed, bodyTyped, units⟩

end Silver.ApplicationAdmission.Current
