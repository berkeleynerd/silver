module

public import Silver.ScalarExpressionFunctionPackageOrdinaryNative
public import Silver.ApplicationPackageMainModel
public import Silver.ApplicationNativeCore
public import Silver.ScalarInitializerCellIntervals

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Compose.Expressions Predicate ScalarFunctions.ExpressionFunctions Occurrence
open ApplicationAdmission ApplicationPackages ApplicationPackageBodies

/-- Callbacks shared by the package-unit and Main readers. The specification
reader is a separate parameter so the original Boolean interpretation can be
used for ordered package elaboration. -/
structure Imports where
  cells : ArrayBindings.InitializerCells.Storage
  ordinary : PackageNative.OrdinaryCalls
  main : ApplicationPackageMain.Calls
  allowedSource : Source → Bool
  chargeUnit : Source → Nat → ChargeResult

theorem bodyLength {sources : ApplicationUnits.Bundle} (represented : sources.Representable) :
    (OriginalFile.packed sources .packageBody).prefixBytes.length ≤ maxSourceLength := by
  change (sources.pool.take _).length ≤ maxSourceLength
  rw [List.length_take, represented.1]
  exact Nat.min_le_right _ _

def unitLocals (ambient : ApplicationNative.Locals) (text : Source)
    (exports : ParserState) (info : PackageBindings.Metadata) : ApplicationNative.Locals :=
  ((ambient.set .source "text" text).set .state "exports" exports).set .metadata "info" info

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
