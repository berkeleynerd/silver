module

public import Silver.ScalarInitializerCurrentTools
public import Silver.ProtectedPackageUnitSourceChecks
public import Silver.ApplicationPackageMainSourceChecks

@[expose] public section

namespace Silver.Packages.ProtectedObjects
open Compose PackageBindings ApplicationNative ApplicationPackageBodies ApplicationPackageDeclarations
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

namespace Completion

theorem accepted_ioLoaded {text globals info expression calls}
    (present : (run expression calls text globals info).globals.position ≠ 0) :
    (run expression calls text globals info).info.ioLoaded = info.ioLoaded := by
  obtain ⟨_, _, _, _, result, _, installed⟩ := accepted_arm present
  rw [installed]
  change (readSignature text globals info true).info.ioLoaded = info.ioLoaded
  simpa only [SignatureStates.unchangedFields] using
    congrArg Metadata.ioLoaded (readSignature_exec text globals info true).retains_fields

end Completion

namespace BodyFrame

theorem Completions.ioLoaded {expression completion text inner info rows result}
    (history : Completions (Completion.step expression completion) text inner info rows result)
    (present : result.globals.position ≠ 0) : result.info.ioLoaded = info.ioLoaded := by
  induction history with
  | done => rfl
  | rejected => exact False.elim (present rfl)
  | next inside moved rest ih =>
    exact (ih present).trans (Completion.accepted_ioLoaded
      (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) moved)))

theorem BodyRead.ioLoaded {expression completion text outer info result}
    (body : BodyRead (Completion.step expression completion) text outer info result) :
    result.info.ioLoaded = info.ioLoaded := by
  obtain ⟨saved, inner, rows, ended, entry, completed, positive, _, _, _, metadata, _, _⟩ := body.source
  rw [metadata]
  have savedFlag : saved.ioLoaded = info.ioLoaded := by rw [entry.name]
  exact (completed.ioLoaded positive).trans savedFlag

end BodyFrame

namespace PackageUnit

private theorem objects_ioLoaded {calls text before rows after}
    (history : StateObjects calls text before rows after) : after.info.ioLoaded = before.info.ioLoaded := by
  induction history with
  | finished => rfl
  | added _ _ _ _ _ _ _ ih => exact ih

private theorem routines_ioLoaded {base : UnitCalls} {expression : RunExpression} {completion : Completion.Calls}
    {text before rows result}
    (history : RoutineHistory {base with completionAt := Completion.run expression completion} text before rows result) :
    result.info.ioLoaded = before.info.ioLoaded := by
  induction history with
  | finished phase allRead footer =>
    dsimp only [unitStep] at footer
    cases footer
    rfl
  | @added row later result phase pending parsed advanced rest ih =>
    change Completion.run expression completion text row.before.globals row.before.info = row.result at parsed
    have present : (Completion.run expression completion text row.before.globals row.before.info).globals.position ≠ 0 := by
      rw [parsed]
      exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advanced)
    have same := Completion.accepted_ioLoaded present
    rw [parsed] at same
    exact ih.trans same

/-- Both actual completion loops and the protected footer retain the I/O
flag computed by this package body's own context clauses. -/
theorem History.ioLoaded {base expression completion locals result}
    (history : History base expression completion locals result) :
    let calls := {base with completionAt := (Completion.step expression completion).read}
    result.info.ioLoaded =
      ((ApplicationPackageUnit.Native.prefixStep calls
        (ApplicationPackageUnit.Native.initializedLocals calls locals)).locals .metadata "info").ioLoaded := by
  have suffix := (routines_ioLoaded history.suffix.completions).trans
    (objects_ioLoaded history.suffix.declarations)
  rcases history.route with ⟨_, ordinary⟩ | ⟨_, body, declared⟩
  · rw [ordinary] at suffix
    exact suffix
  · rw [declared] at suffix
    exact suffix.trans body.ioLoaded

end PackageUnit
end Silver.Packages.ProtectedObjects

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
open Compose Predicate Occurrence ApplicationPackageBodies ApplicationPackageDeclarations
open Packages.ProtectedObjects

/-- The original Main tree and metadata footer receive the complete Current tail. -/
theorem original_main_call (imports : Imports) (sources : ApplicationUnits.Bundle)
    (exports : ParserState) (info : PackageBindings.Metadata) :
    ApplicationPackageMain.Native.SourceChecks.Meaning Source.outputBodyTokens
      (CurrentMain.calls imports.main sources exports info) :=
  ApplicationPackageMain.Native.SourceChecks.actual_meaning _

/-- The original Current package-unit tree returns this reading's exact
metadata and accepted flag, with its own source-selected I/O context. The
native unit scratch store is the one retained by the public Context. -/
def Reading.OriginalUnitIOLoaded {ctx : Context} {sources : ApplicationUnits.Bundle}
    (reading : Reading ctx sources) : Prop :=
  let file := OriginalFile.packed sources .packageBody
  let text := sources.prefix .packageBody
  let calls := PackageReaders.unitCalls file (bodyLength reading.represented)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
  let locals := unitLocals ctx.unitAmbient text reading.program.specification.exports reading.program.specification.info
  let clauses := Names.readContext text (sources.units .packageBody).first 0 0
  SourceChecks.ordinaryProcedure "package_body_at" Source.outputBodyTokens =
    some (ApplicationPackageUnit.Native.currentBody.render ApplicationPackageUnit.Native.functionNames) ∧
    ∃ out, ApplicationPackageUnit.Native.currentBody.eval (ApplicationPackageUnit.Native.modelFunctions calls)
      (ApplicationPackageUnit.Native.modelProcedures calls) ((locals .source "text").length + 2) locals = some out ∧
      ApplicationPackageUnit.Native.observed out = reading.program.body ∧
      (ApplicationPackageUnit.Native.observed out).info.ioLoaded = (clauses.ioWith || clauses.argumentsWith)

theorem Reading.original_unit_ioLoaded {ctx : Context} {sources : ApplicationUnits.Bundle}
    (reading : Reading ctx sources) : reading.OriginalUnitIOLoaded := by
  have accepted : (PackageReaders.readUnit (.packed sources .packageBody) (bodyLength reading.represented)
      ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary ctx.unitAmbient (sources.prefix .packageBody)
      reading.program.specification.exports reading.program.specification.info).accepted = true := by
    rw [reading.program.parsed]
    exact reading.program.bodyAccepted
  obtain ⟨out, ran, observed, _⟩ := PackageUnit.read_accepted accepted
  refine ⟨PackageUnit.actual_checked.code, out, ran, observed.trans reading.program.parsed, ?_⟩
  rw [show ApplicationPackageUnit.Native.observed out = reading.program.body from
    observed.trans reading.program.parsed]
  have flag := reading.program.history.ioLoaded
  have header := reading.program.action_outer_started
  have entry := (startUnit_context header).2
  have units : reading.program.specification.info.units = sources.units := by
    rw [← reading.program.specified]
    exact Specification.readPackage_units _ _ _
  rw [units] at entry
  exact flag.trans entry

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
