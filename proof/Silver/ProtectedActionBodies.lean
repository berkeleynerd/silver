module

public import Silver.ProtectedActionHistory
public import Silver.ProtectedActionSyntax
public import Silver.ScalarControlPackageInventory

@[expose] public section

namespace Silver.Packages.ProtectedObjects
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlBlocks
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open Compose PackageBindings ApplicationPackageDeclarations ApplicationPackageRoutineSources

def actionCode (code : RoutineCode) : Bool :=
  code.init.declarations.all (fun d => d.scope.entries.isEmpty && actionInitializer d.target d.rhs) &&
    code.init.outputs.all (fun row => actionExpression row.input.value) &&
    actionBlock code.statements &&
    match code.result with | none => true | some value => actionExpression value.value

/-- Assemble the action from the original package installation. The validation
performed by the completion reader supplies the empty write mask for a function. The read/write
sets, interpreter, checked statements, initializers and return all come from
this same completion. -/
theorem original_action {i : Installation} {file calls globals info specText specEnd seeds env out}
    (original : i.Original file calls globals info specText specEnd seeds env out)
    (closed : actionCode i.code = true)
    (valid : info.stateSchema.Valid) (prefixValid : env.functions.Valid info.stateSchema)
    (callable : ProcedureCall.Callable env info.stateSchema)
    {expression : RunExpression} (selected : out = run expression calls file.prefixBytes globals info)
    (progress : out.globals.position ≠ 0) :
    let h := packageHeader file.prefixBytes globals info
    let body := i.body file calls h seeds env out
    CheckedAction info.stateSchema body ∧
      ∃ checks, i.checks file calls globals info specText specEnd seeds env = some checks ∧
        ∀ check ∈ checks, check.InFragment := by
  let h := packageHeader file.prefixBytes globals info
  let body := i.body file calls h seeds env out
  have statements := actionBlock_closed (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp closed).1).2
  have facts := accepted_tables (selected ▸ progress)
  rw [← selected] at facts
  obtain ⟨advance, active, states, _, pure⟩ := facts
  have sameStates := state_schema_equal states
  have covered : body.effects.CoveredBy info.stateSchema := by
    rw [← sameStates]
    exact (out.info.routineAt out.info.completed).effects_covered out.info
  refine ⟨⟨original.source.sound prefixValid callable valid, original.source.writes callable.packageProcedures,
    original.source.localOn prefixValid callable valid, covered, ?_, ?_⟩, original.checks_complete⟩
  · intro world frame args result returned ran
    exact i.code.silent_events statements.1 statements.2 ran
  · intro signature getter
    apply pure
    have slot : h.index - 1 < h.signature.info.routines.length := by
      have tables := readSignature_tables file.prefixBytes globals info
      have room := (accepted_arm (selected ▸ progress)).1
      change info.completed + 1 - 1 < (readSignature file.prefixBytes globals info true).info.routines.length
      rw [Nat.add_one_sub_one, tables.lengths.2]
      exact room
    rw [original.installed, i.arm.installed_routine h globals slot]
    change h.item.kind = .function
    cases physical : h.item.kind with
    | function => rfl
    | procedure =>
      change h.item.signature h.signature.info = .function signature at getter
      simp only [PackageBindings.Routine.signature, physical, reduceCtorEq] at getter

end Silver.Packages.ProtectedObjects
