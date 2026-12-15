module

public import Silver.ScalarControlApplicationArms
public import Silver.ScalarControlPackageHidden

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages ApplicationPackages
open Ordinary (OriginalBody Scope)

private theorem procedure_not_action {file sources site id payload after}
    (source : ProcedureCall.Original (file := file) sources site id payload after) :
    site.catalog.role ≠ .protectedAction := by
  cases source with
  | statement trace => exact trace.header.not_protectedAction trace.originBound

private theorem returned_frame {file} {s : BasicStatement.Site file} {after layout}
    (source : BasicStatement.Original s after) (context : ProcedureCallNative.Context s.sources s.procedure)
    (caller : ProcedureCallNative.CallerFrame s.procedure layout)
    (readers : Statements.ReaderFacts file s.ctx.model s.catalog s.text.static s.text.lengths) :
    ProcedureCallNative.CallerFrame {s.procedure with before := after} layout := by
  cases caller with
  | main first role names earlier => exact .main first role names earlier
  | closed role => exact .closed role
  | packageBody bound role declarations fields hidden =>
    refine .packageBody bound role declarations fields ?_
    cases source with
    | basic step => exact step_hidden step readers declarations hidden
    | procedure call => exact procedure_hidden (site := s.procedure) (after := after) call context role declarations fields hidden
  | protectedAction bound role declarations fields hidden =>
    refine .protectedAction bound role declarations fields ?_
    cases source with
    | basic step => exact step_hidden step readers declarations hidden
    | procedure call => exact False.elim (procedure_not_action call role)

/-- A successful Application_Basic returns the actual Basic_Body scan. The
new cursor retains the package's hidden ranges for the next physical statement. -/
theorem basic_result {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    (accepted : (basic p scope before).scan.position ≠ 0) :
    let out := basic p scope before
    p.Reading scope before.allowProcedureCalls before out ∧ p.Entry scope out ∧
      out.allowProcedureCalls = before.allowProcedureCalls ∧ before.scan.position < out.scan.position := by
  let site := p.site scope before
  have ok : site.read.scan.position ≠ 0 := accepted
  obtain ⟨source, context⟩ := entry.basicSource ok
  obtain ⟨reading, flag, forward⟩ := entry.basicReading ok
  have raw : basic p scope before = site.read := by
    change {site.read with allowProcedureCalls := before.allowProcedureCalls} = site.read
    rw [← flag]
  rw [raw]
  refine ⟨reading, ?_, flag, forward⟩
  have model : site.ctx.model = scope.ctx := entry.model
  have readers : Statements.ReaderFacts file site.ctx.model site.catalog site.text.static site.text.lengths := by
    change Statements.ReaderFacts file site.ctx.model scope.catalog (p.sources.bodies scope.catalog) (p.sources.lengths [] site.ctx.model)
    rw [model]
    exact entry.readers
  have successor := returned_frame source context entry.caller readers
  have legal : site.read.scan.position ≤ file.prefixBytes.length + 1 ∧ ReaderDomain site.ctx.model site.read.scan.facts := by
    cases source with
    | basic step => exact basic_domain step ⟨context.compatible, context.within⟩
    | procedure call => exact procedure_domain call context entry.caller
  rw [model] at legal
  exact {entry with
    started := Nat.le_trans entry.started (Nat.le_of_lt forward)
    bounded := legal.1
    compatible := legal.2.cells
    path := legal.2.path
    caller := successor}

private theorem move_position {site layout} (caller : ProcedureCallNative.CallerFrame site layout) (position : Nat) :
    ProcedureCallNative.CallerFrame {site with before := atPosition site.before position} layout := by
  cases caller with
  | main first role names earlier => exact .main first role names earlier
  | closed role => exact .closed role
  | packageBody bound role declarations fields hidden => exact .packageBody bound role declarations fields hidden
  | protectedAction bound role declarations fields hidden => exact .protectedAction bound role declarations fields hidden

/-- Changing only the physical cursor preserves the caller's source tables and
the exact incoming ranges, including every hidden package slot. -/
theorem at_position_entry {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    (position : Nat) (first : file.first ≤ position) (limit : position ≤ file.prefixBytes.length + 1) :
    p.Entry scope (atPosition before position) := by
  exact {entry with started := first, bounded := limit, caller := move_position entry.caller position}

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
