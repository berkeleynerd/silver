module

public import Silver.ApplicationPackageBodiesCompletion
public import Silver.ProcedurePrefixReadings
public import Silver.ScalarExpressionFunctionPackage
public import Silver.ScalarCallStatementRuntime

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Compose Predicate ApplicationPackages ApplicationPackageBodies ExpressionFunctions

/-- Local declarations and leading output initializers use the closed frame. -/
def context (s : InitializationFrame) : ParseContext := procedurePrefixContext s.frame 0

/-- Package_Completion_At enables procedure effects only in ordinary procedure
statements, after all local declarations and output formals are ready. -/
def bodyContext (h : PackageHeader) (s : InitializationFrame) : ParseContext :=
  {context s with procedureEffects := decide (h.item.kind = .procedure)}

def input (h : PackageHeader) (s : InitializationFrame) : ApplicationScan :=
  {scan := bodyFor ⟨s.frame, s.initialized, false⟩ (decide (h.item.kind = .procedure))
   allowProcedureCalls := decide (h.item.kind = .procedure)
   reads := s.reads
   directCallees := PackageBindings.unionCallees s.frame.directCallees s.prefixCallees
   acquiresProtected := s.prefixAcquires}

theorem bodyContext_function {h : PackageHeader} (s : InitializationFrame) (kind : h.item.kind = .function) :
    bodyContext h s = context s := by
  simp only [bodyContext, kind]
  rfl

theorem bodyFlow_function {h : PackageHeader} (s : InitializationFrame) (kind : h.item.kind = .function) :
    (bodyContext h s).flow (input h s).scan.facts = initialFlow (context s) := by
  rw [bodyContext_function s kind]
  simp only [input, bodyFor, kind, reduceCtorEq, decide_false, Bool.or_false]
  rfl

theorem bodyFlow_procedure {h : PackageHeader} (s : InitializationFrame) (kind : h.item.kind = .procedure) :
    (bodyContext h s).flow (input h s).scan.facts =
      {initialFlow (context s) with path := PathFacts.Context.initial maxSourceLength} := by
  apply congrArg (fun path => (⟨path, (initialFlow (context s)).scalars⟩ : Flow))
  change initialFacts (decide (s.frame.dynamicFirst ≠ 0) || decide (h.item.kind = .procedure)) = _
  simp [kind, initialFacts]

theorem enterProcedure_fits {h : PackageHeader} {s : InitializationFrame} {state : Statements.Runtime}
    {layout schema} (start : state.Fits (context s) layout schema (initialFlow (context s)))
    (empty : s.frame.names = []) (kind : h.item.kind = .procedure)
    {world : ScalarProcedures.World} (permitted : world.Fits) :
    (state.enterProcedure world).Fits (bodyContext h s) layout schema ((bodyContext h s).flow (input h s).scan.facts) := by
  rw [bodyFlow_procedure s kind]
  have entered := start.enterProcedure empty permitted
  exact ⟨entered.globals, entered.declared, entered.strings, entered.allowed, entered.effects⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
