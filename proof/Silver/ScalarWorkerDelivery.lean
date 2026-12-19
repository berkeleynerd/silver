module

public import Silver.ScalarWorkerPublication
public import Silver.ScalarWorkerPolicyPrinted
public import Silver.ScalarWorkerPolicyIdentity

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission.Driver
open ApplicationUnits
open ScalarFunctions.Initializers.MainPhysical.Application
open CurrentTools (Context)
open CurrentTools.Protected
open CurrentTools.Protected.Driver
open StaticTasks
open StaticTasks.Tool.Driver (ReportsMatch)

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

variable {ctx : Context} {sources : Bundle} {bounded : sources.Representable}
  {host : Host} {a : Inventory ctx sources} {Artifact : Type}

/-- The physical producer controls the original report rows, both phases
of each ALI and the translation of Why checks. Its description does not
require a positive verdict from the driver or either of the readers. -/
structure Issuance (host : Host) (a : Inventory ctx sources) (output : Generated) (o : Observation) where
  library : Observation.printed a true (o.library host a)
  main : Observation.printed a false (o.main host a)
  paths : Graph.Paths (a.taskInput host) o.validPath
  files : Ali.Files
  observed : ∀ f : Graph.File, o.lookup (f.path (a.taskInput host)) = some (f.read files)
  mainRows : List Ali.Line
  libraryRows : List Ali.Line
  graph : Report.Graph.Printed (a.job host) a.reportSource files mainRows libraryRows
  work : (o.orders.map Order.obligation).Perm output.scalar
  rows : ((o.library host a).rows.arithmetic.map Report.Record.key).Perm (o.orders.map Order.key)
  diagnostics : ((o.library host a).rows.arithmetic.map Report.Record.key).Perm o.sarif
  runtime : o.libraries = (a.job host).libraries

variable {output : Generated} {o : Observation}

theorem Issuance.reconcile (e : Issuance host a output o) :
    o.Reconciled host a output ∧
    ∃ layout : o.Layout host a, o.consistent host a layout := by
  refine ⟨⟨e.work, List.all_eq_true.mpr ?_, e.rows, e.diagnostics⟩,
    ⟨e.paths, e.files, e.observed, e.mainRows, e.libraryRows,
      e.graph.mainLayout, e.graph.libraryLayout⟩, e.library, a.printed host e.graph, e.main⟩
  exact e.library.2.arithmetic

/-- A reported order has the same normalized source schema as the
actual solver work, including duplicated locations. Conversely every
generated occurrence has a reported key. A valid elimination creates
no positive record requirement for that occurrence. -/
theorem accounted {tools : Tools Artifact} (cover : Coverage tools host a output)
    (receipt : o.Reconciled host a output) :
    (∀ order ∈ o.orders, ∃ schema,
      a.checks[order.obligation.2]? = some schema ∧ order.obligation.1.Refines schema ∧
      order.obligation.1.Valid ∧ order.key.located a.reportSource = true ∧
      order.key ∈ (o.library host a).rows.arithmetic.map Report.Record.key ∧
      order.key ∈ o.sarif) ∧
    ∀ i schema, a.checks[i]? = some schema →
      tools.eliminated (a.job host) i schema ∨
      ∃ order ∈ o.orders, order.obligation.2 = i ∧ order.obligation.1.Refines schema := by
  constructor
  · intro order present
    have emitted := receipt.generated.mem_iff.mp
      (List.mem_map_of_mem (f := Order.obligation) present)
    obtain ⟨schema, atIndex, refines⟩ := cover.source _ _ emitted
    have why := List.mem_map_of_mem (f := Order.key) present
    have report := receipt.checks.generated.mem_iff.mpr why
    exact ⟨schema, atIndex, refines,
      Predicate.Check.fragment_valid (Predicate.Check.fragment_of_refines refines
        (a.fragment schema (List.mem_iff_getElem?.mpr ⟨_, atIndex⟩))),
      ((Report.arithmetic_coverage receipt.checks _).2.2 why).1, report,
      receipt.checks.diagnostic.mem_iff.mp report⟩
  · intro i schema atIndex
    rcases cover.complete i schema atIndex with eliminated | ⟨check, emitted, refines⟩
    · exact .inl eliminated
    · obtain ⟨order, present, same⟩ := List.mem_map.mp (receipt.generated.mem_iff.mpr emitted)
      exact .inr ⟨order, present, by rw [same], by rw [same]; exact refines⟩

structure Producer (host : Host) (a : Inventory ctx sources) (tools : Tools Artifact)
    (issued : Job → Generated → Nat → Observation → Prop) : Prop where
  produces : ∀ output v, tools.prove (a.job host) output v → ∃ o, issued (a.job host) output v o
  faithful : ∀ output v o, issued (a.job host) output v o → Nonempty (Issuance host a output o)

/-- The same source, generated obligations, proof invocation, observation,
artifact and cost occur throughout. This trace ends at Publish. Actual
publication and later execution require the documented environment. -/
structure Delivery (host : Host) (a : Inventory ctx sources) (tools : Tools Artifact)
    (issued : Job → Generated → Nat → Observation → Prop) (workspace : Workspace)
    (artifact : Artifact) (steps : Nat) : Prop where
  prepared : Prepared host a (a.job host)
  execution : Execution host tools a artifact steps
  invocation :
    let unit := a.job host
    let workers := a.topology.shared.workers
    ∃ output p g v l b o,
      Run tools host a output artifact steps ∧ Coverage tools host a output ∧
      tools.parse unit p ∧ tools.generate unit output g ∧ tools.prove unit output v ∧
      tools.verifyFixedLibrary unit l ∧ tools.build unit artifact b ∧ steps = p + g + v + l + b ∧
      issued unit output v o ∧ o.Reconciled host a output ∧
      (∃ layout : o.Layout host a, o.consistent host a layout) ∧
      ReportsMatch (o.responses host a) unit workers ∧ o.libraries = unit.libraries ∧
      (∀ i : Fin 2, (∀ k, Duty.worker i k ∈ output.extra ∧ Duty.Valid a (.worker i k)) ∧
        ∀ rule, ((o.library host a).rows.tasks.filter (Policy.pair i.val rule)).length = 1) ∧
      .publish ∈ run ((phases tools output artifact).accepts workspace workers
        (o.responses host a) o.libraries) (routeWith unit workers)

theorem delivered {tools : Tools Artifact} {issued} {workspace : Workspace}
    (declined : (ctx.answer sources bounded).accepted = false)
    (admitted : dispatch ctx sources bounded = some (.inr a))
    (contract : Contract host tools a)
    (stable : Stable (a.job host) workspace)
    (producer : Producer host a tools issued) :
    Budget ctx sources bounded ∧ (inspection ctx sources bounded).workers = a.original.workers ∧
    Gate.Original (ctx.answer sources bounded) (inspection ctx sources bounded).shared
      (a.job host) a.topology.shared.workers ∧
    (∀ cmd, command ctx sources bounded host cmd =
      if cmd = .check then .checked else .compile (a.job host) a.topology.shared.workers (cmd == .run)) ∧
    ∃ artifact steps, Delivery host a tools issued workspace artifact steps := by
  obtain ⟨budget, recovered, original, selected⟩ := worker declined admitted host
  obtain ⟨artifact, steps, execution⟩ := automatic_pipeline contract
  obtain ⟨output, ran, cover, _, _, duties⟩ := execution.generated
  obtain ⟨p, g, v, l, b, parsed, generated, proved, libraries, built, total⟩ := ran.phases
  obtain ⟨o, issued⟩ := producer.produces output v proved
  obtain ⟨e⟩ := producer.faithful output v o issued
  obtain ⟨receipt, layout, consistent⟩ := e.reconcile
  have matched := (o.matches_iff host a layout).mpr consistent
  refine ⟨budget, recovered, original, selected, artifact, steps, prepared host a, execution,
    output, p, g, v, l, b, o, ran, cover, parsed, generated, proved, libraries, built, total, issued,
    receipt, ⟨layout, consistent⟩, matched, e.runtime, ?_,
    (publication_iff ran stable o layout).mpr ⟨consistent, e.runtime⟩⟩
  intro i
  have tasks := consistent.1.2.tasks
  simp only [↓reduceIte] at tasks
  exact ⟨fun k => duties (.worker i k), tasks.2 i⟩

end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission.Driver
