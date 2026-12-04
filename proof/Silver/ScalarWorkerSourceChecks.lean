module

public import Silver.ScalarWorkerSource
public import Silver.PredicateSourceChecks
public import Silver.ScalarCallPhysicalSourceChecks
public import Silver.ScalarOutputConsumerSourceChecks
public import Silver.ScalarControlOrdinarySourceChecks
public import Silver.ScalarWorkerOrdinaryLoopSourceChecks
public import Silver.ScalarWorkerOrdinaryTailSourceChecks
public import Silver.ScalarWorkerApplicationStatementSourceChecks
public import Silver.ScalarInitializerMainSourceChecks
public import Silver.ScalarInitializerSingleSourceChecks

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerSource
open Occurrence.Mixed ConditionNative.Reached ControlNative

/-- The authoritative token stream supplies all of the current scanner trees.
The full predicate source aggregate remains a required imported gate. -/
theorem actual_sources : Sources Silver.Source.outputBodyTokens where
  dispatch := MainDispatch.actual_checked
  assignments := {
    integer := Predicate.SourceChecks.actualSource.profile.scalarBodies
    boolean := Predicate.SourceChecks.actualSource.profile.booleanBodies
    integerArray := Predicate.SourceChecks.actualSource.profile.array_helpers
    booleanArray := Predicate.SourceChecks.actualSource.profile.booleanArrayBodies
    component := PhysicalSource.actualSources.leaf.toComponentChecked }
  basic := Basic.actual_checked
  ordinary := Ordinary.actual_checked
  loopBody := Ordinary.LoopSource.actual_checked
  ordinaryTail := WorkerScanner.OrdinaryTailSource.actual_checked
  applicationStatement := ControlNative.Application.StatementSource.actual_checked
  applicationTail := ApplicationTail.actual_checked
  singleAdapter := Single.actual_checked

/-- Source and denotation are tied to this exact physical library. This is
constructed evidence, not another hypothesis on a Silver author's program. -/
theorem actual_interpreted (lib : PhysicalLibrary) :
    Interpreted Silver.Source.outputBodyTokens lib := actual_sources.interpreted lib

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerSource
