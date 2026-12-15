module

public import Silver.ProtectedApplicationGetterStatement
public import Silver.ProtectedApplicationProcedureStatement
public import Silver.ProtectedProcedureCallFacts

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ApplicationBasic
open Compose Predicate PackageBindings ApplicationPackages ScalarReadEffects ScalarFunctions
open ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed ProcedureCallNative

set_option maxRecDepth 4096

attribute [local irreducible] originalCalls ProcedureCallNative.run ReadEffects.complete

/-- The accepted getter carries the complete effect of its exact root and
nested occurrence table into the native result, without dropping any field. -/
theorem GetterReading.readEffect {file site call} (read : GetterReading (file := file) site call) :
    (getterResult site).readEffect = unionReads site.before.readEffect
      (ReadEffects.complete ⟨site.ctx.model, site.catalog, none⟩
        (getterRhs site call).expression.term (getterRhs site call).expression.nested) := by
  change unionReads site.before.readEffect
    ((originalCalls site).getter (frame site).rhs (frame site).kind).reads = _
  rw [read.value, getterRhs, Getter.assignmentRhs_expression]
  rfl

/-- The write mask comes from the same scalar-or-Boolean target lookup as
the assignment instruction. This is equality of the entire native mask. -/
theorem GetterReading.writes {file site call} (_read : GetterReading (file := file) site call) :
    (getterResult site).writes = stateUnion site.before.writes
      (Assignments.writeReads file.prefixBytes ⟨site.ctx.model, site.catalog, none⟩
        site.before.scan.position (getterRhs site call)).stateReads := by
  change stateUnion site.before.writes
    (ReadEffects.bindingRead ⟨site.ctx.model, site.catalog, none⟩
      (frame site).definition (frame site).kind false).stateReads = _
  unfold getterRhs Getter.assignmentRhs Frame.definition Frame.kind
  split <;> rfl

/-- The protected wrapper changes only its acquisition and permission
fields around the common call result, so all native mask equations survive. -/
theorem ProcedureReading.effects {file site layout id after trace}
    (_read : ProcedureReading (file := file) site layout id after trace) :
    (procedureResult site id after).reads = stateUnion
      (trace.entries.foldl (fun prior r => stateUnion prior r.actual.reads) site.before.reads)
      (id.hiddenReads site.catalog.library) ∧
    (procedureResult site id after).writes = stateUnion site.before.writes trace.parsed.writes :=
  trace.effects

/-- Every explicit argument contributes its own direct-callee bits before
the resolved outer procedure identity is set. Hidden summaries are not used
as substitutes for the actual source call graph. -/
theorem ProcedureReading.callees {file site layout id after trace}
    (_read : ProcedureReading (file := file) site layout id after trace) :
    let actuals := trace.entries.foldl (fun prior r => unionCallees prior r.actual.directCallees)
      site.before.directCallees
    (procedureResult site id after).directCallees = match id with
      | .localProcedure _ => actuals
      | .libraryProcedure i => actuals.set (i - 1) true := by
  cases id <;> exact trace.callees

end Silver.Packages.ProtectedObjects.ApplicationBasic
