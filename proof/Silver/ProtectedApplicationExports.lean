module

public import Silver.ProtectedSpecificationExports
public import Silver.ProtectedApplicationAdmissionHistory

@[expose] public section

/-! Structural export facts for the actual Current admission history. The
facts are derived from the recorded reader result; callers supply no export
certificate or semantic callable-prefix assumption. -/
namespace Silver.Packages.ProtectedObjects.Specification

theorem PackageHistory.exports {reader text info result}
    (history : PackageHistory reader text info result) : Exports result.exports := by
  have actual : readPackage reader text info = result := by
    rw [readPackage, history.entered]
    exact history.evaluated
  rw [← actual]
  exact readPackage_exports reader text info

end Silver.Packages.ProtectedObjects.Specification

namespace Silver.ApplicationAdmission.Current
open Packages.ProtectedObjects ApplicationPackageMain

/-- The complete structural contract comes from the actual specification
history retained by Current admission, for both ordinary and protected routes. -/
theorem ParsedPackage.exports {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) :
    Specification.Exports parsed.specification.exports :=
  parsed.specificationHistory.exports

theorem ParsedPackage.export_values {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) :
    ExportFacts.Values parsed.specification.exports :=
  parsed.exports.toValues

theorem ParsedPackage.export_tables {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) :
    ApplicationPackageRoutineClosedFrames.Tables parsed.specification.exports :=
  parsed.exports.toTables

theorem ParsedPackage.export_seed {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) :
    RuntimeArraySeed.Seed parsed.specification.exports :=
  parsed.exports.toSeed

end Silver.ApplicationAdmission.Current
