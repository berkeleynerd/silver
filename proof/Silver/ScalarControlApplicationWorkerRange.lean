module

public import Silver.ScalarControlApplicationSourceBody
public import Silver.ScalarControlOrdinaryPhysicalEntry

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose ApplicationPackages ApplicationPackageBodies ControlBlocks Initializers.MainPhysical ConditionNative.Reached
open Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary (OriginalBody Scope)

def SourceSite.scope : SourceSite → Scope
  | .range s .. | .statement s .. | .arms s .. | .alternative s .. => s

def SourceSite.before : SourceSite → ApplicationScan
  | .range _ s _ | .statement _ s => s
  | .arms _ state | .alternative _ state => state.value

def WorkerSite {file} (w : PhysicalWorkers) (p : OriginalBody file) (site : SourceSite) : Prop :=
  BodyWorkerFrame w file (p.native site.scope) site.scope.catalog (p.sources.bodies site.scope.catalog) site.before.scan.facts

def ReturnedWorkers {file} (w : PhysicalWorkers) (p : OriginalBody file) (site : SourceSite) (after : ApplicationScan) : Prop :=
  Predicate.Native.ValidFlow (p.native site.scope) after.scan.facts ∧ SourceTree.CheckedFrom (sourceStep p) (WorkerSite w p) site

/-- Entry at an original application scan, including the complete native
flow as well as the existing statement and package-effect domains. -/
structure PhysicalEntry {file} (w : PhysicalWorkers) (p : OriginalBody file) (scope : Scope) (before : ApplicationScan) : Prop where
  place : Family p scope
  entry : p.Entry scope before
  states : PriorStates scope before
  family : BodyWorkerFamily w file p.root scope.catalog (p.sources.bodies scope.catalog)
  context : Predicate.Native.ValidContext file.prefixBytes (p.native scope)
  flow : Predicate.Native.ValidFlow (p.native scope) before.scan.facts

theorem PhysicalEntry.workers {file w p scope before} (s : PhysicalEntry (file := file) w p scope before) :
    BodyWorkerFrame w file (p.native scope) scope.catalog (p.sources.bodies scope.catalog) before.scan.facts :=
  s.family scope.ctx.scalarNames before.scan.facts s.context s.flow

def StatementWorkersFrom {file} (w : PhysicalWorkers) (p : OriginalBody file) (scope : Scope) (first : Nat) : Prop :=
  ∀ before, first ≤ before.scan.position → PhysicalEntry w p scope before →
    let next := scan p ⟨.statement, scope, before⟩
    next.scan.position ≠ 0 → ReturnedWorkers w p (.statement scope before) next

private theorem range_workers {file : OriginalFile} {w} {p : OriginalBody file} {scope stop required state items out}
    (steps : ApplicationTail.Reading (ApplicationTail.fileFrame file scope.ctx scope.catalog scope.procedures)
      (reader (stepOf (scan p))) stop required state items out)
    {first} (heads : StatementWorkersFrom w p scope first) :
    first ≤ state.value.scan.position → PhysicalEntry w p scope state.value →
    ReturnedWorkers w p (.range scope state.value out.scan.position) out ∧ state.value.scan.position ≤ out.scan.position := by
  induction steps with
  | done state _ _ _ =>
    intro _ s
    exact ⟨⟨s.flow, SourceTree.check_node (step := sourceStep p) (key := .range scope state.value state.value.scan.position) s.workers
      (show sourceRange p scope state.value state.value.scan.position = _ from ite_eq_left rfl) trivial⟩, Nat.le_refl _⟩
  | @cons state next _ final _ _ scanned advance _ ih =>
    intro earlier s
    have called : scan p ⟨.statement, scope, state.value⟩ = next := by
      change scan p ⟨.statement, ⟨file.prefixBytes, scope.ctx, scope.catalog, scope.procedures⟩, state.value⟩ = next at scanned
      rwa [← s.entry.text] at scanned
    have live : (scan p ⟨.statement, scope, state.value⟩).scan.position ≠ 0 := called ▸ Nat.ne_of_gt (Nat.zero_lt_of_lt advance)
    obtain ⟨flow, head⟩ := heads state.value earlier s live
    have moved := (scan_result p ⟨.statement, scope, state.value⟩ p.layout s.place s.entry s.states live).1
    rw [called] at flow moved
    have advanced := Nat.le_of_lt advance
    have nextEntry : PhysicalEntry w p scope next :=
      {s with entry := moved.entry, states := s.states.forward advanced, flow}
    obtain ⟨⟨last, rest⟩, upper⟩ := ih (Nat.le_trans earlier advanced) nextEntry
    have node : sourceStep p (.range scope state.value final.scan.position) =
        some (.sequence (.statement scope state.value) (.range scope next final.scan.position)) := by
      change sourceRange p scope state.value final.scan.position = _
      rw [sourceRange, ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le advance upper)), called, ite_eq_left ⟨advance, upper⟩]
    exact ⟨⟨last, SourceTree.check_node (step := sourceStep p) s.workers node ⟨head, rest⟩⟩, Nat.le_trans advanced upper⟩

theorem worker_tail {file w p scope before stop required}
    (s : PhysicalEntry (file := file) w p scope before) (heads : StatementWorkersFrom w p scope before.scan.position)
    (accepted : (body p scope before stop required).scan.position ≠ 0) :
    ReturnedWorkers w p (.range scope before (body p scope before stop required).scan.position) (body p scope before stop required) := by
  let step := stepOf (scan p)
  let frame := ApplicationTail.fileFrame file scope.ctx scope.catalog scope.procedures
  have same : tailFrame scope = frame := by simp only [tailFrame, frame, ApplicationTail.fileFrame, s.entry.text]
  have model := body_equation p s.place s.entry s.states (stop := stop) (required := required)
  have ran : frame.run (reader step) before stop required = body p scope before stop required :=
    (same ▸ (tail_success (model ▸ accepted)).symm).trans model.symm
  obtain ⟨⟨items, steps, _⟩, _, _, _⟩ := frame.original (reader step) before stop required ran accepted
  exact (range_workers steps heads (Nat.le_refl _) s).1

theorem worker_basic {file w p scope before} (s : PhysicalEntry (file := file) w p scope before)
    (selected : select scope before = .basic) (accepted : (basic p scope before).scan.position ≠ 0) :
    ReturnedWorkers w p (.statement scope before) (basic p scope before) := by
  have live : (p.site scope before).read.scan.position ≠ 0 := accepted
  obtain ⟨code, found, _⟩ := source_leaf s.entry live
  have node : sourceStep p (.statement scope before) = some (.leaf code) := by
    change sourceStatement p scope before = _
    rw [sourceStatement, selected, found]; rfl
  exact ⟨Ordinary.basicNativeFlow s.entry s.context s.flow live, SourceTree.check_node (step := sourceStep p) s.workers node trivial⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
