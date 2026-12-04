module

public import Silver.ScalarExpressionFunctionPackageExpressionDomain
public import Silver.ApplicationPackageRoutineFrameFacts

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Compose.Expressions Predicate Packages Occurrence ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageRoutineSources ApplicationPackageInitializers ApplicationPackageObjectRows
open ApplicationPackageFrameLayout ApplicationPackageExportRows

/-- Both completion arms preserve the source declaration history once their
native representation contract is established. This step needs no routine
execution, safety, semantic-prefix, or expression-result premise. -/
theorem accepted_history {specText constants text globals info expression calls}
    (known : RoutineFrameFacts specText constants text globals info)
    (present : (run expression calls text globals info).globals.position ≠ 0)
    (typed : (run expression calls text globals info).info.Typed)
    (bounded : (run expression calls text globals info).globals.position ≤ text.length + 1) :
    let out := run expression calls text globals info
    RoutineFrameFacts specText constants text out.globals out.info := by
  let h := packageHeader text globals info
  obtain ⟨_, _, _, _, arm, parsed, installed⟩ := accepted_arm present
  obtain ⟨_, _, sameStates, tables, _⟩ := accepted_tables present
  have forward := (arm_progress parsed).1
  rw [installed] at typed bounded sameStates tables ⊢
  let out := arm.install h globals
  have retained := congrArg PackageBindings.Metadata.exports (readSignature_exec text globals info true).retains_fields
  have sameExports : out.info.exports = info.exports := retained
  refine ⟨known.framed.at_position bounded, typed,
    ⟨known.tables.dynamicFirst, known.tables.names, known.tables.arrayNames⟩, ?_, ?_,
    Nat.lt_trans known.separated forward, ?_, ?_, ?_,
    known.declared.of_declarations tables.declared tables.routineDeclarations,
    known.interfaces.of_declarations tables.declared tables.routineDeclarations, ?_⟩
  · rw [sameStates]
    exact ⟨reframe known.initial.order rfl rfl (Nat.le_of_lt forward),
      fun state member => Nat.lt_trans (known.initial.statesBefore state member) forward, known.initial.scalarFields⟩
  · change GlobalScalarOrigins _ out.info.states globals.scalarNames
    rw [sameStates]
    exact known.origin
  · rw [sameStates]
    exact known.declarations
  · change GlobalRowsClear text out.info.states (integerRows globals)
    rw [sameStates]
    exact known.clear
  · rw [sameStates]
    exact known.bounds
  · change ∀ item ∈ out.info.exports, item.name.first < out.globals.position
    rw [sameExports]
    exact fun item member => Nat.lt_trans (known.exports item member) forward

/-- On the physical expression arm, the bounded reader and fixed-size masks
establish representation preservation before any semantic prefix is built. -/
theorem expression_native_history {file : OriginalFile} {specText constants globals info calls}
    (valid : ValidText file.prefixBytes)
    (known : RoutineFrameFacts specText constants file.prefixBytes globals info)
    (chosen : selected file.prefixBytes (packageHeader file.prefixBytes globals info))
    (present : (run (Initializers.MainPhysical.expression file) calls file.prefixBytes globals info).globals.position ≠ 0) :
    let out := run (Initializers.MainPhysical.expression file) calls file.prefixBytes globals info
    RoutineFrameFacts specText constants file.prefixBytes out.globals out.info := by
  have domain := expression_installed_domain valid known.framed known.typed calls chosen present
  exact accepted_history known present domain.2 domain.1.cursor

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
