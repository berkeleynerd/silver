module

public import Silver.ScalarControlApplicationFullSourceTrace
public import Silver.ScalarControlApplicationWorkerRange

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose ApplicationPackages ControlBlocks Initializers.MainPhysical ConditionNative.Reached
open Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary (OriginalBody Scope)

/-- Native worker facts annotate the same full source tree used for semantic
composition. The property is checked at every reached scanner invocation. -/
abbrev FullCheckedTrace {file} (w : PhysicalWorkers) (p : OriginalBody file)
    (site : SourceSite) (code : Block) : Prop :=
  SourceTree.CheckedTrace (fullSourceStep p) (WorkerSite w p) site code

abbrev FullCheckedSourceTrace {file} (w : PhysicalWorkers) (p : OriginalBody file)
    (scope : Scope) (before after : ApplicationScan) (code : Block) : Prop :=
  FullCheckedTrace w p (.range scope before after.scan.position) code

theorem FullCheckedSourceTrace.empty {file} (w : PhysicalWorkers) (p : OriginalBody file)
    (scope : Scope) (before : ApplicationScan)
    (workers : WorkerSite w p (.range scope before before.scan.position)) :
    FullCheckedSourceTrace w p scope before before .empty :=
  .leaf workers (by change fullSourceRange p scope before before.scan.position = _; simp [fullSourceRange])

theorem FullCheckedSourceTrace.prepend {file w} {p : OriginalBody file} {scope before next finish one rest}
    (workers : WorkerSite w p (.range scope before finish.scan.position))
    (head : FullCheckedTrace w p (.statement scope before) one)
    (found : fullScan p ⟨.statement, scope, before⟩ = next) (advanced : before.scan.position < next.scan.position)
    (forward : next.scan.position ≤ finish.scan.position)
    (tail : FullCheckedSourceTrace w p scope next finish rest) :
    FullCheckedSourceTrace w p scope before finish (one.append rest) := by
  apply SourceTree.CheckedTrace.sequence workers _ head tail
  change fullSourceRange p scope before finish.scan.position = _
  have moved := Nat.ne_of_lt (Nat.lt_of_lt_of_le advanced forward)
  simp only [fullSourceRange, ite_eq_right moved, found, ite_eq_left (And.intro advanced forward)]

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
