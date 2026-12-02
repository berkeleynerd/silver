module

public import Silver.ScalarExpressionFunctionPackageObjectDomain
public import Silver.ApplicationPackageSpecificationMetadataTypes
public import Silver.ApplicationPackageSpecificationOriginalInventory

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Compose.Expressions Predicate Packages ApplicationPackageDeclarations ApplicationPackageBodies ApplicationPackageInitializers
open ApplicationPackageObjectRows ApplicationPackageExportRows

/-- The native wrapper's actual Valid_State guard transports the specification
representation into the longer package-body prefix. Every later private-state
row preserves this frame and the metadata subtypes before routine completion. -/
theorem UnitHistory.original_domains {reader expression routines sources specification result}
    (history : UnitHistory reader expression routines sources specification result)
    (valid : sources.Valid)
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = specification)
    (guard : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) specification.exports = true) :
    specification.info.Typed ∧ ReaderFrame (sources.prefix .packageBody) specification.exports ∧
      ReaderFrame (sources.prefix .packageBody) history.routinesStart.globals ∧ history.routinesStart.info.Typed := by
  have metadata := readSpecification_typed reader (specification_prefix_valid sources valid .packageSpecification)
    {units := sources.units} (specification_seed_typed sources valid.1)
  rw [specified] at metadata
  have imported : ReaderFrame (sources.prefix .packageBody) specification.exports := ⟨metadata.2.typed, guard⟩
  exact ⟨metadata.1, imported, history.routines_domain (specification_prefix_valid sources valid .packageBody) imported metadata.1⟩

/-- Both the source inventory and every specification initializer check are
recovered from the original positive specification result. -/
theorem UnitHistory.specification_inventory {reader expression routines sources specification result}
    (_history : UnitHistory reader expression routines sources specification result)
    (valid : sources.Valid)
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = specification)
    (accepted : specification.exports.position ≠ 0) :
    ∃ first last rows,
      specificationStart (modelSpecificationCalls reader) (sources.prefix .packageSpecification) {units := sources.units} = .loop first ∧
      ReaderFrame (sources.prefix .packageSpecification) first.exports ∧ FrameOrder first.exports ∧
      first.exports.scalarNames = [] ∧ first.exports.booleanNames = [] ∧
      SpecificationInventories reader (sources.prefix .packageSpecification) first rows (.ready last) ∧
      last.exports.scalarNames = specification.exports.scalarNames ∧
      last.exports.booleanNames = specification.exports.booleanNames ∧
      discharged (specificationObligations (sources.prefix .packageSpecification) rows) = true :=
  original_specification_inventory reader _ (specification_prefix_valid sources valid .packageSpecification)
    _ specified accepted

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
