module

public import Silver.ScalarInitializerPackedObjectWalk

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Packages Predicate Occurrence Occurrence.Mixed ExpressionFunctions ExpressionFunctions.PackageNative
open ConditionNative.Reached ApplicationPackageBodies ApplicationPackageRoutineSources ControlNative.PackageBody

/-- Each ordinary routine uses the declarations installed by the preceding
steps of this package's completion chain. Its checked trace follows the
specific body and optional return on every reading of that row. -/
inductive RoutineBodyWalk (w : PhysicalWorkers) {s : RoutineSources} :
    {rows : List RoutineRead} → {p : Prefix} → {library : Packages.RoutineLibrary} →
    {final : Prefix} → {finalLibrary : Packages.RoutineLibrary} → {checks : List Predicate.Check} →
    RoutineChain s rows p library final finalLibrary checks → Prop
  | done {p library} : RoutineBodyWalk w (RoutineChain.finished (s := s) p library)
  | added {row later p library next nextLibrary final finalLibrary checks rest}
      {head : RoutineRow s row p library next nextLibrary checks}
      {tail : RoutineChain s later next nextLibrary final finalLibrary rest} :
      (∀ i, OriginalCallee s row p library (.ordinary i) →
        InstalledBodyWorkers w s.file (ExpressionFunctions.packageHeader s.file.prefixBytes row.before.globals row.before.info)
          i (p.bodies (Packages.initialState row.before.info.stateSchema))) →
      RoutineBodyWalk w tail → RoutineBodyWalk w (RoutineChain.added head tail)

private theorem routineBodyWalk {s rows p library final finalLibrary checks}
    (w : PhysicalWorkers) (chain : RoutineChain s rows p library final finalLibrary checks)
    (checked : ∀ row ∈ rows, ∀ previous lib i, PrefixFacts row.before.info previous lib → previous.locals = [] →
      OriginalCallee s row previous lib (.ordinary i) →
      InstalledBodyWorkers w s.file (ExpressionFunctions.packageHeader s.file.prefixBytes row.before.globals row.before.info)
        i (previous.bodies (Packages.initialState row.before.info.stateSchema))) : RoutineBodyWalk w chain := by
  induction chain with
  | finished => exact .done
  | added head _ ih =>
    exact .added (head := head) (fun i source => checked _ List.mem_cons_self _ _ i head.prior head.noLocals source)
      (ih (fun row member => checked row (List.mem_cons_of_mem _ member)))

theorem Program.routineBodyWorkers {imports reader sources represented ambient answer}
    (p : Program imports reader sources represented ambient answer) (physical : PhysicalLibrary) :
    RoutineBodyWalk physical.toPhysicalWorkers p.routineSource.chain := by
  apply routineBodyWalk
  intro row member previous lib i prior locals source
  exact (p.installationWorkers physical member source.2).2 prior locals

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
