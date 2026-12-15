module

public import Silver.ScalarInitializerPackageMainResult

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate ApplicationPackageMain ApplicationPackages

/-- Compare the complete native Package_Main_At records. Its declaration is
reached only after its actual argument frame survives. Its application tail
receives the declaration's returned state after the begin token advances. -/
theorem packed_invocation (actual original : PackageMain.Calls) (helpers : actual.helpers = original.helpers)
    (sources : ApplicationUnits.Bundle) (exports : ParserState) (info : PackageBindings.Metadata)
    (ambient : ApplicationNative.Locals)
    (declaration : (PackageMain.argumentFrame original sources exports info).position ≠ 0 →
      PackageMain.declared actual sources exports info = PackageMain.declared original sources exports info)
    (statement : (PackageMain.argumentFrame original sources exports info).position ≠ 0 →
      (PackageMain.entered original sources exports info).position ≠ 0 →
      PackageMain.scanned actual (textOf sources) info (PackageMain.entered original sources exports info) =
        PackageMain.scanned original (textOf sources) info (PackageMain.entered original sources exports info)) :
    PackageMain.invoke actual ambient sources exports info = PackageMain.invoke original ambient sources exports info := by
  have finish (frame : ParserState) (arguments : Bool) (out : ApplicationScan) :
      PackageMain.finish actual (textOf sources) info (mainDeclaration original.helpers sources info) frame arguments out =
        PackageMain.finish original (textOf sources) info (mainDeclaration original.helpers sources info) frame arguments out := by
    cases actual with
    | mk left readLeft tailLeft =>
      cases original with
      | mk right readRight tailRight =>
        change left = right at helpers
        cases helpers
        rfl
  have arguments : PackageMain.argumentFrame actual sources exports info = PackageMain.argumentFrame original sources exports info := by
    unfold PackageMain.argumentFrame
    rw [helpers]
  rw [PackageMain.invoke_result, PackageMain.invoke_result]
  simp only [PackageMain.result, helpers, arguments]
  by_cases missing : (PackageMain.argumentFrame original sources exports info).position = 0
  · simp only [decide_eq_true missing, ↓reduceIte]
  · have entered : PackageMain.entered actual sources exports info = PackageMain.entered original sources exports info := by
      simp only [PackageMain.entered, declaration missing, helpers]
    rw [entered]
    by_cases failed : (PackageMain.entered original sources exports info).position = 0
    · simp only [decide_eq_true failed, ↓reduceIte]
    · simp only [statement missing failed, finish]

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
