module

public import Silver.ScalarControlApplicationFullScan
public import Silver.ScalarControlApplicationTailEquation

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose Packages ApplicationPackages ApplicationPackageBodies
open Initializers.MainPhysical ConditionNative.Reached
open Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary (OriginalBody Scope)

/-- Every reached statement in the full tail lies below its parent rank.
Successful advances retain the complete physical reader domain; rejected,
stalled, empty and final iterations keep their original results. -/
theorem full_body_equation {file} (lib : PhysicalLibrary) (p : OriginalBody file) {scope before stop required}
    (lengths : Ordinary.PhysicalLengths p) (s : PhysicalEntry lib.toPhysicalWorkers p scope before) :
    fullBody p scope before stop required = tail (stepOf (fullScan p)) scope before stop required := by
  let site : Invocation := ⟨.tail stop required, scope, before⟩
  let frame := tailFrame scope
  let small := stepOf (below file site (fullScan p))
  let full := stepOf (fullScan p)
  let legal := fun current : ApplicationScan =>
    PhysicalEntry lib.toPhysicalWorkers p scope current ∧ before.scan.position ≤ current.scan.position
  have reads (current : ApplicationScan) (ok : legal current) :
      frame.statement (reader small) current = frame.statement (reader full) current :=
    ite_eq_left (tail_statement_rank (scope := scope) ok.2 ok.1.entry.bounded)
  have advances (current : ApplicationScan) (ok : legal current)
      (advance : current.scan.position < (frame.statement (reader full) current).scan.position) :
      legal (frame.statement (reader full) current) := by
    have found := fullScan_result lib p ⟨.statement, scope, current⟩ lengths p.layout ok.1
      (Nat.ne_of_gt (Nat.zero_lt_of_lt advance))
    exact ⟨found.1.ready, Nat.le_trans ok.2 found.1.forward⟩
  have equal := tail_run_at (input := before) (stop := stop) (required := required) (legal := legal)
    ⟨s, Nat.le_refl _⟩ reads advances
  change fullScan p site = _
  rw [fullScan_eq]
  change tail small scope before stop required = tail full scope before stop required
  unfold tail
  rw [show (tailFrame scope).run (reader small) before stop required = _ from equal]

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
