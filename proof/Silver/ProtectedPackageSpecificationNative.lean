module

public import Silver.ProtectedPackageSpecification
public import Silver.ApplicationPackageDeclarationsSpecificationEquations

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification.Native
open Compose ApplicationNative ApplicationPackageDeclarations Control SpecificationNative
open ApplicationPackageProcedure (ProcedureCalls)

def protectedBranch : S := .list [
  .call (.protectedSpec text exports info),
  .choose (.eq position.expression (.number 0)) .returned .nothing ]

def allowedExportBranch : S := .list [
  rejectIf (.orElse (.nameNe (.field .protectedObject info.expression) (.function .noName))
    (.eq exportCount (.function .maxExports))),
  .choose (.ne (take position.expression (.word "subtype")) (.number 0)) subtypeBranch objectBranch,
  storeExport ]

def packageIteration : S := .list [
  .annotate (.stableUnits info.expression),
  .annotate (.invariant (call2 .validState text exports.expression)),
  .annotate (.invariant (.gt position.expression (.number 0))),
  .annotate (.increases position.expression),
  .assign before position.expression,
  .exitWhen (.ne (take position.expression (.word "end")) (.number 0)),
  .choose (.ne (call3 .word text position.expression (.word "protected")) (.number 0)) protectedBranch
    (.choose (.orElse (.ne (take position.expression (.word "function")) (.number 0))
      (.ne (take position.expression (.word "procedure")) (.number 0))) signatureBranch allowedExportBranch),
  progressCheck ]

def packageBody : Body Function := {SpecificationNative.body with iteration := packageIteration}

theorem packageTree :
    packageBody.wellFormed functionNames = true ∧
    packageBody.scoped scope ["info","exports"] = true ∧
    packageBody.namedCorrect (fun _ => []) = true := by
  constructor <;> first | decide +kernel | constructor <;> decide +kernel

/-- The caller sees both in-out writes, including partial metadata when the
protected declaration returns the invalid frame. -/
theorem branch_result (calls : SpecificationCalls) (procedures : ProcedureCalls) (backing : Backing)
    (locals : Locals) (next returned : SpecificationResult → α) (exited : Locals → α) :
    protectedBranch.eval (functions calls) procedures backing locals
      (fun store => next (projectResult store)) (fun store => returned (projectResult store)) exited =
    let result := procedures.protectedSpec (locals .source "text") (locals .state "exports") (locals .metadata "info")
    if result.exports.position = 0 then returned result else next result := by
  unfold protectedBranch
  spec_values
  spec_lookups
  simp only [decide_eq_true_eq]

end Silver.Packages.ProtectedObjects.Specification.Native
