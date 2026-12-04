module

public import Silver.ScalarWorkerPackageGlobalScope
public import Silver.ScalarWorkerPackageGlobalPrefix
public import Silver.ApplicationPackageBodyEntry
public import Silver.ApplicationPackageSpecificationMetadataTypes

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageNoCalls
open Compose ApplicationPackageDeclarations ApplicationPackageBodies ApplicationPackageObjectRows
open ApplicationPackageInitializers ApplicationPackageFrameLayout ApplicationUnits

/-- The specification/body boundary retains its original global slots, while
the longer source prefix still identifies each declaration's spelling. -/
theorem body_globals {sources : Bundle} (valid : sources.Valid) {reader spec}
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = spec)
    (accepted : spec.exports.position ≠ 0) : GlobalScope (sources.prefix .packageBody) spec.exports := by
  have size := specification_prefix_valid sources valid .packageSpecification
  have scope := specification_scope size specified accepted
  have domain := (readSpecification_typed reader size {units := sources.units}
    (specification_seed_typed sources valid.1)).2
  rw [specified] at domain
  exact ⟨scope.rows.extend domain (specification_body_prefix valid), scope.strings, scope.dynamic,
    scope.arrays, scope.elaborated⟩

/-- Scope is only required before the Unit selects Object. A completion
interpreted by another library never returns to the state-declaration phase. -/
theorem body_next {reader : BooleanElaboration.Native.Reader} (completion) {text : Source} {before after : UnitState}
    (scope : before.phase = .objects → GlobalScope text before.globals)
    (step : unitStep (unitReaders reader completion) text before = .continued after) (objectPhase : after.phase = .objects) :
    GlobalScope text after.globals := by
  obtain ⟨globals, info, phase⟩ := before
  cases phase with
  | objects =>
    have prior := scope rfl
    dsimp only [unitStep] at step
    split at step
    · split at step
      · contradiction
      · split at step
        · contradiction
        · rename_i kept
          cases step
          exact prior.object rfl (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _)
            (Nat.lt_of_not_ge (fun le => kept (.inl le)))))
    · cases step
      contradiction
  | routines =>
    dsimp only [unitStep] at step
    split at step
    · split at step
      · contradiction
      · cases step
        contradiction
    · cases step
      contradiction
  | footer => contradiction

end Silver.ScalarFunctions.Initializers.PackageNoCalls
