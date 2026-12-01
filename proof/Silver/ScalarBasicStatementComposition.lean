module

public import Silver.ScalarBasicStatementSuccessor
public import Silver.ScalarControlScope

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.BasicStatement
open Predicate ApplicationPackages

/-- Application_Basic copies the scan returned by this same Basic_Body call
into the input application record. Its nonzero result recovers the original
leaf, including a procedure call that returned before the common semicolon. -/
theorem of_application_success {file} (s : Site file) (ready : s.text.Ready)
    (flow : s.sources.model [] s.ctx.model = s.ctx.model.flow) (arrays : s.ctx.model.ArraysReady file.prefixBytes)
    (body : Source → ParseContext → ApplicationScan → Visibility.Catalog → ProcedureBindings.Metadata → Bool → ApplicationScan)
    (selected : body file.prefixBytes s.ctx.model s.before s.catalog s.locals s.before.allowProcedureCalls = s.read)
    (accepted : (Basic.ApplicationAction.basic.run body file.prefixBytes s.ctx.model s.before s.catalog s.locals).scan.position ≠ 0) :
    Original s (Basic.ApplicationAction.basic.run body file.prefixBytes s.ctx.model s.before s.catalog s.locals) := by
  have positive : s.read.scan.position ≠ 0 := by simpa only [Basic.ApplicationAction.run, selected] using accepted
  have original := of_success s ready flow arrays positive
  rwa [original.application body selected]

/-- The procedure case retains the resolved identity and source payload after
installing the containing body's actual layout. -/
theorem Original.leaf {file} {s : Site file} {after layout} (original : Original s after)
    (context : ProcedureCallNative.Context s.sources s.procedure) (frame : ProcedureCallNative.CallerFrame s.procedure layout) :
    (∃ item, Statements.StepAt file s.ctx.model s.catalog s.text.static s.text.lengths s.before item after) ∨
    (∃ id payload, ProcedureCall.Original s.sources s.procedure id payload after ∧
      ProcedureCall.At file s.ctx.model s.catalog s.text.static layout s.before
        (ProcedureCall.originalStatement s.procedure payload id) after) := by
  cases original with
  | basic step => exact .inl ⟨_, step⟩
  | procedure call => exact .inr ⟨_, _, call, .native call context frame rfl⟩

theorem Original.composition {file} {s : Site file} {after layout} (original : Original s after)
    (context : ProcedureCallNative.Context s.sources s.procedure) (frame : ProcedureCallNative.CallerFrame s.procedure layout) :
    ∃ block : ControlBlocks.Block,
      ControlBlocks.Composition file s.ctx.model s.catalog s.text.static layout s.text.lengths s.before block after ∧
      block.LoopScopes s.ctx.model ∧ block.LocalBinders layout ∧
      ((s.before.allowProcedureCalls = false ∨ (s.catalog.role = .closedLocal ∧ s.locals.items = [])) → block.NoProcedures) := by
  rcases original.leaf context frame with ⟨item, step⟩ | ⟨id, payload, source, call⟩
  · exact ⟨.basic item .empty, .basic step .empty, trivial, trivial, fun _ => trivial⟩
  · exact ⟨.procedure _ .empty, .procedure call .empty, trivial, trivial, fun disabled => (source.impossible disabled).elim⟩

end Silver.ScalarFunctions.Occurrence.Mixed.BasicStatement
