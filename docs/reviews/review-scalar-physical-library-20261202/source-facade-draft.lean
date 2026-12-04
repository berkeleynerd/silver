module

public import Silver.ScalarCallPhysicalSource
public import Silver.PredicateSourceChecks
public import Silver.ScalarCallConditionNativeLowerSourceChecks

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached.PhysicalSource

/-- The positions, bodies and forward contracts in this library are selected
from the same complete Output_Profile file as the declaration/statement
readers. No local fragment selects an alternative routine. -/
theorem actualSources : Sources Silver.Source.outputBodyTokens := by
  let integers := ScalarExpression.SourceChecks.checked_source
  let predicate := Predicate.SourceChecks.actualSource
  let functions := predicate.functions
  let native := predicate.profile.native
  exact {
    arithmetic := integers.output, grouping := integers.groups, signed := integers.signed,
    atom := integers.atom, index := integers.arrayAtom, integerContracts := integers.contracts,
    integerLoops := integers.workers,
    arguments := ⟨functions.catalogs, functions.head, functions.formals, functions.input, functions.step, functions.loop⟩,
    user := functions.calls, callContracts := functions.contracts,
    leaf := ConditionNative.actual_boolean_leaf,
    relations := ⟨predicate.classifier, native.character, predicate.helpers.textAtoms, predicate.helpers.literal,
      native.scalarHelpers⟩,
    models := native.conditionModels, tail := native.conditionTail, modelContracts := native.modelContracts,
    conditions := native.workers, strings := predicate.helpers.textWorkers }

/-- Instantiate the shared workers from the restricted Ada execution and the
native contract interpretation on this source. Both program shells retain
these workers while the reached tables change from invocation to invocation. -/
def actualLibrary (w : PhysicalWorkers) (exec : Execution Silver.Source.outputBodyTokens w)
    (native : NativeContracts Silver.Source.outputBodyTokens w) : PhysicalLibrary :=
  library actualSources exec native

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached.PhysicalSource
