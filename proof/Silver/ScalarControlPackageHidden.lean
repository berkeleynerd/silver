module

public import Silver.ScalarControlPackageLoop
public import Silver.ApplicationPackageInheritedHidden

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose Packages PackageBindings ApplicationPackages
open ApplicationPackageFrameLayout ApplicationPackageEffects ApplicationPackageObjectRows

def Hidden (text : Source) (ctx : ParseContext) (frame : FrameLayout) (flow : Flow) : Prop :=
  ∀ slot identity, frame.integers slot = .global identity → ¬OriginalLookup text ctx (.integer slot) →
    flow.scalars slot = ctx.analysis.declared slot

private def writesOther (slot : Nat) : Statements.Statement → Prop
  | .assignment target _ => ScalarProcedures.targetCell target ≠ .integer slot
  | _ => True

private theorem checked_other {ctx static before item after} {slot : Nat}
    (checked : Statements.Statement.check ctx static before item = some after)
    (other : writesOther slot item) : after.flow.scalars slot = before.scalars slot := by
  cases item with
  | «null» | reject =>
    exact congrArg (fun r : Statements.CheckResult => r.flow.scalars slot) (Option.some.inj checked).symm
  | assignment target rhs =>
    simp only [Statements.Statement.check] at checked
    split at checked
    · exact (congrArg (fun r : Statements.CheckResult => r.flow.scalars slot) (Option.some.inj checked).symm).trans
        (target.after_other_integer other ..)
    · contradiction
  | arrayAssignment _ | textAssignment _ | output _ =>
    obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp checked
    exact congrArg (fun r : Statements.CheckResult => r.flow.scalars slot) same.symm

theorem step_hidden {file ctx catalog static lengths before item after bound}
    (source : Statements.StepAt file ctx catalog static lengths before item after)
    (readers : Statements.ReaderFacts file ctx catalog static lengths)
    (decls : OrdinaryState.StateNames file.prefixBytes catalog.library.states)
    (prior : Hidden file.prefixBytes ctx (layout bound catalog.library ctx) (ctx.flow before.scan.facts)) :
    Hidden file.prefixBytes ctx (layout bound catalog.library ctx) (ctx.flow after.scan.facts) := by
  intro slot id global missing
  obtain ⟨_, checked, _⟩ := source.checked readers
  have other : writesOther slot item := by
    cases source with
    | assignment =>
      exact ApplicationPackageBodies.SourceSyntax.function_target_hidden (OrdinaryState.global_integer_original decls global) missing
    | null | reject | arrayAssignment | textAssignment | output => trivial
  exact (checked_other checked other).trans (prior slot id global missing)

theorem call_hidden {file} {s : ProcedureCallNative.Sources file} {c out bound}
    (trace : ProcedureCallNative.CallTrace s c out) (context : ProcedureCallNative.Context s c.site)
    (role : c.site.catalog.role = .packageRoutine) (decls : OrdinaryState.StateNames c.site.text.bytes c.site.catalog.library.states)
    (fields : ScalarStateFields c.site.catalog.library.states c.site.ctx.scalarNames)
    (prior : Hidden c.site.text.bytes c.site.ctx (layout bound c.site.catalog.library c.site.ctx)
      (c.site.ctx.flow c.site.before.scan.facts)) :
    Hidden c.site.text.bytes c.site.ctx (layout bound c.site.catalog.library c.site.ctx)
      (c.site.ctx.flow out.scan.facts) := by
  intro slot identity global missing
  let p := c.payload s trace.parsed.rows
  let frame := layout bound c.site.catalog.library c.site.ctx
  let flow := c.site.ctx.flow c.site.before.scan.facts
  have args := (ProcedureCallNative.checked_payload s context trace.headStart trace.headBound trace.call).1
  have kept : (p.afterLocal flow).scalars slot = c.site.ctx.analysis.declared slot :=
    (ScalarProcedures.afterTargets_other_integer
      (args.hidden (OrdinaryState.global_integer_original decls global) missing) p.outputTypes flow).trans (prior slot identity global missing)
  rw [trace.flow context (.packageBody bound role decls fields prior)]
  cases selected : c.id with
  | localProcedure => exact kept
  | libraryProcedure i =>
    let writes := p.allWrites frame ((c.site.catalog.library.routineAt i).effects c.site.catalog.library).writes
    change resetGlobalRanges c.site.ctx.analysis.declared (p.afterLocal flow).scalars frame writes slot = _
    change frame.integers slot = .global identity at global
    simp only [resetGlobalRanges, global]
    split
    · rfl
    · exact kept

theorem procedure_hidden {file} {s : ProcedureCallNative.Sources file} {site id payload after bound}
    (source : ProcedureCall.Original s site id payload after) (context : ProcedureCallNative.Context s site)
    (role : site.catalog.role = .packageRoutine) (decls : OrdinaryState.StateNames site.text.bytes site.catalog.library.states)
    (fields : ScalarStateFields site.catalog.library.states site.ctx.scalarNames)
    (prior : Hidden site.text.bytes site.ctx (layout bound site.catalog.library site.ctx) (site.ctx.flow site.before.scan.facts)) :
    Hidden site.text.bytes site.ctx (layout bound site.catalog.library site.ctx) (site.ctx.flow after.scan.facts) := by
  cases source with
  | statement trace => exact call_hidden trace.callTrace context role decls fields prior

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
