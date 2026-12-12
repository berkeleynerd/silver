module

public import Silver.ProtectedGetterAssignment

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ApplicationBasic
open Compose Predicate PackageBindings ApplicationPackages ScalarFunctions
open ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarExpression.Native

/-- One accepted protected getter arm with its actual native arguments,
target guards and semicolon. The reached reader frame supplies declaration
facts; no independent assumption about checking an actual is admitted. -/
structure GetterReading {file : OriginalFile} (site : BasicStatement.Site file)
    (call : WrittenCall ReadExpression) : Prop where
  context : ProcedureCallNative.Context site.sources site.procedure
  valid : file.Valid
  start : file.first ≤ site.before.scan.position
  bound : site.before.scan.position ≤ file.prefixBytes.length + 1
  enabled : (frame site).enabled = true
  assignment : (frame site).rhs ≠ 0
  target : (frame site).scalar ≠ 0 ∨ (frame site).flag ≠ 0
  completed : site.catalog.library.completed ≤ site.catalog.library.routines.length
  declarations : SameDeclarations (CatalogDeclarations.lookup site.catalog site.ctx.model.arrayTypes)
    (site.sources.bodies site.catalog)
  source : Getter.At file site.ctx.model site.catalog (inputs site) (frame site).rhs (frame site).kind call
  value : (originalCalls site).getter (frame site).rhs (frame site).kind =
    UserCall.parsedCall file site.ctx.model site.catalog NativeInput.ordinary.watch
      (frame site).rhs (frame site).kind call
  allowed : getter.rejected (frame site) ((originalCalls site).getter (frame site).rhs (frame site).kind) = false
  progress : site.before.scan.position <
    (assigned (frame site) ((originalCalls site).getter (frame site).rhs (frame site).kind)).scan.position
  validBody : (originalCalls site).validBody
    (assigned (frame site) ((originalCalls site).getter (frame site).rhs (frame site).kind)).scan = true

def getterRhs {file} (site : BasicStatement.Site file) (call : WrittenCall ReadExpression) : Assignments.Rhs :=
  Getter.assignmentRhs file site.catalog site.before.scan.facts (frame site).rhs (frame site).kind call

def getterStatement {file} (site : BasicStatement.Site file) (call : WrittenCall ReadExpression) : Statements.Statement :=
  .assignment (functionAssignmentTarget file.prefixBytes site.ctx.model site.before.scan) (getterRhs site call)

noncomputable def getterResult {file} (site : BasicStatement.Site file) : ApplicationScan :=
  assigned (frame site) ((originalCalls site).getter (frame site).rhs (frame site).kind)

theorem GetterReading.rhs_checked {file site call} (read : GetterReading (file := file) site call) :
    Statements.checkedRhs site.ctx.model (site.sources.bodies site.catalog)
      (site.ctx.model.flow site.before.scan.facts) (getterRhs site call) = true := by
  have range := rhs_range site read.start read.bound read.assignment
  have checked := read.source.check_bodies range.1 range.2 read.valid read.completed read.declarations _
    (fun _ _ _ later bound source => input_checked site read.context (Nat.le_trans range.1 (Nat.le_of_lt later)) bound source)
  apply Getter.assignmentRhs_checked read.source.header.result.1
    (read.source.header.result_bounded read.context.library read.completed) _ checked
  intro kind
  have scalar : (frame site).scalar ≠ 0 := by
    by_cases present : (frame site).scalar ≠ 0
    · exact present
    · simp only [Frame.kind, present, ↓reduceIte] at kind
      cases kind
  have nonempty := (getter_scalar_guards scalar read.allowed).2.1
  rw [read.value] at nonempty
  exact nonempty

theorem GetterReading.target_checked {file site call} (read : GetterReading (file := file) site call) :
    let target := functionAssignmentTarget file.prefixBytes site.ctx.model site.before.scan
    target.check site.ctx.model.analysis (callerAt site.ctx.model).booleans (getterRhs site call).domain = true ∧
      target.after (getterRhs site call).domain (site.ctx.model.flow site.before.scan.facts) =
        site.ctx.model.flow (getterResult site).scan.facts := by
  have result := getter_target_checks (frame site) _ read.target read.allowed read.progress
    read.context.base read.context.flags read.context.count read.context.body
  have domain : ApplicationPackageBodies.Basic.callResultDomain
      ⟨((originalCalls site).getter (frame site).rhs (frame site).kind).after, (frame site).kind,
        ((originalCalls site).getter (frame site).rhs (frame site).kind).bounds⟩ = (getterRhs site call).domain := by
    rw [read.value]
    unfold getterRhs Getter.assignmentRhs
    cases (frame site).kind <;> rfl
  rw [domain] at result
  exact result

theorem GetterReading.checked {file site call} (read : GetterReading (file := file) site call) :
    ∃ checks, (getterStatement site call).check site.ctx.model (site.sources.bodies site.catalog)
      (site.ctx.model.flow site.before.scan.facts) =
        some ⟨site.ctx.model.flow (getterResult site).scan.facts, checks⟩ ∧ discharged checks = true := by
  let target := functionAssignmentTarget file.prefixBytes site.ctx.model site.before.scan
  let rhs := getterRhs site call
  have guards := read.target_checked
  refine ⟨rhs.obligations (callerAt site.ctx.model) (site.sources.bodies site.catalog)
    (site.ctx.model.flow site.before.scan.facts) target, ?_,
    Getter.assignmentRhs_obligations read.rhs_checked guards.1⟩
  simp only [getterStatement, Statements.Statement.check, read.rhs_checked, guards.1,
    Bool.and_self, ↓reduceIte, guards.2]
  rfl

/-- The original getter reads the runtime at this invocation. Its existing
assignment instruction writes only the selected target and preserves the
already accumulated event trace. -/
theorem GetterReading.executed {file site call} (read : GetterReading (file := file) site call)
    {env : Statements.Environment} {reference : ScalarFunctions.Frame} {layout : FrameLayout} {schema : StateSchema}
    (same : site.sources.bodies site.catalog = env.functions.bodies reference)
    (functions : env.functions.Valid schema) (valid : schema.Valid)
    (frame : layout.Context schema site.ctx.model.analysis) {state : Statements.Runtime}
    (fits : state.Fits site.ctx.model layout schema (site.ctx.model.flow site.before.scan.facts)) :
    ∃ out, (getterStatement site call).run site.ctx.model env layout state = some out ∧
      out.Fits site.ctx.model layout schema (site.ctx.model.flow (getterResult site).scan.facts) ∧
      out.effects = state.effects := by
  let target := functionAssignmentTarget file.prefixBytes site.ctx.model site.before.scan
  let rhs := getterRhs site call
  have range := rhs_range site read.start read.bound read.assignment
  have permission : (callerAt site.ctx.model).Allows (site.ctx.model.flow site.before.scan.facts) (state.state layout) :=
    ⟨trivial, fits.strings, state.effects.contains .reject, fits.allowed⟩
  have declarations : SameDeclarations (site.sources.bodies site.catalog) (env.functions.bodies state.shared.globals) := by
    rw [same]
    exact env.functions.bodies_declarations reference state.shared.globals
  obtain ⟨value, evaluated, contained⟩ := read.source.execute_bodies range.1 range.2 read.valid
    read.completed read.declarations
    (fun _ _ _ later bound source => input_checked site read.context (Nat.le_trans range.1 (Nat.le_of_lt later)) bound source)
    declarations (fun _ _ selected _ => (ExpressionFunctions.Prefix.ready functions).sound fits.globals selected _) _ permission
  have rhsValue : rhs.evaluate site.ctx.model (env.functions.bodies state.shared.globals) (state.state layout) = some value :=
    Getter.assignmentRhs_evaluate read.source.header.result.1
      (read.source.header.result_bounded read.context.library read.completed) evaluated contained
  have contains : rhs.domain.Contains value := by
    rw [show rhs.domain = resultType (sourceSignature site.catalog call.header.callee) from
      Getter.assignmentRhs_domain read.source.header.result.1]
    exact contained
  have guards := read.target_checked
  have write := Target.checkedWrite_agrees (state := state.state layout) guards.1 contains
  have updated := sharedTarget_fits frame valid fits.globals fits.declared fits.allowed.2 guards.1 contains
  have final : (state.write layout target value).Fits site.ctx.model layout schema
      (target.after rhs.domain (site.ctx.model.flow site.before.scan.facts)) :=
    ⟨updated.1, updated.2.1, fits.strings,
      ⟨by simpa only [Target.after_path, Statements.Runtime.write] using fits.allowed.1, updated.2.2⟩, fits.effects⟩
  refine ⟨state.write layout target value, ?_, guards.2 ▸ final, rfl⟩
  change (Statements.Statement.assignment target rhs).run site.ctx.model env layout state = some _
  simp only [Statements.Statement.run, rhsValue, bind, Option.bind_some]
  rw [show target.checkedWrite value (state.state layout) = some (target.write value (state.state layout)) from write]
  rfl

/-- A checked getter assignment preserves every immutable scalar, including
an enclosing loop index, as well as the invocation's input and event state. -/
theorem GetterReading.runtimeProgress {file site call} (read : GetterReading (file := file) site call)
    {env : Statements.Environment} {layout : FrameLayout} {state out : Statements.Runtime}
    (unique : layout.Injective) (ran : (getterStatement site call).run site.ctx.model env layout state = some out) :
    Loops.Progress site.ctx.model.analysis layout state out := by
  obtain ⟨value, _, next⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, _, done⟩ := Option.bind_eq_some_iff.mp next
  cases done
  exact Statements.Runtime.write_progress value unique read.target_checked.1

theorem GetterReading.executedWithEffects {file site call} (read : GetterReading (file := file) site call)
    {env : Statements.Environment} {reference : ScalarFunctions.Frame} {layout : FrameLayout} {schema : StateSchema}
    (same : site.sources.bodies site.catalog = env.functions.bodies reference)
    (functions : env.functions.Valid schema) (valid : schema.Valid)
    (frame : layout.Context schema site.ctx.model.analysis) {state : Statements.Runtime}
    (fits : state.Fits site.ctx.model layout schema (site.ctx.model.flow site.before.scan.facts))
    (possibleOutput : Bool) :
    ∃ out, (getterStatement site call).run site.ctx.model env layout state = some out ∧
      out.Fits site.ctx.model layout schema (site.ctx.model.flow (getterResult site).scan.facts) ∧
      Loops.Progress site.ctx.model.analysis layout state out possibleOutput := by
  obtain ⟨out, ran, fit, effects⟩ := read.executed same functions valid frame fits
  have raw := read.runtimeProgress frame.unique ran
  refine ⟨out, ran, fit, raw.input, raw.inputValid, ?_, raw.readonly⟩
  rw [effects]
  exact (ProcedureEffects.Extension.same state.inputValid state.effects).weaken (fun _ => rfl)

end Silver.Packages.ProtectedObjects.ApplicationBasic
