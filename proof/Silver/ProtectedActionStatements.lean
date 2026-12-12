module

public import Silver.ProtectedActionExpressions
public import Silver.ProtectedActionSyntax
public import Silver.ProtectedActionControl
public import Silver.ScalarControlApplicationMaskTrace

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionStatements
open Compose Predicate ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlBlocks
open ScalarFunctions.Occurrence.Mixed.ControlNative

/-- The statement's scalar reader supplies the original term and its empty
call table. Array and text destinations are excluded by the actual closed
context, and the separate effect guard excludes output and rejection. -/
theorem basic {file ctx catalog bodies lengths before item after}
    (source : Statements.StepAt file ctx catalog bodies lengths before item after)
    (closed : ClosedFunctionContext ctx) (locked : catalog.role = .protectedAction)
    (effects : ctx.argumentEffectsAllowed = false) (lengthOnly : ActionExpressions.ConditionOnly lengths)
    (silent : item.Silent) : actionStatement item = true := by
  cases source with
  | null => rfl
  | reject | output => contradiction
  | arrayAssignment _ _ original _ _ _ =>
    have named := original.present
    simp [arrayTarget, closed.noArrays, ArrayBindings.lookup, ArrayBindings.lookupFrom] at named
  | textAssignment original _ =>
    obtain ⟨_, checked, _⟩ := original.checked
    obtain ⟨_, _, _, _, impure, _⟩ := TextAssignment.Payload.checked checked
    exact False.elim (Bool.false_ne_true (impure.symm.trans closed.pure))
  | assignment _ _ original _ _ _ _ _ _ =>
    have readers := ActionExpressions.source (file := file) (mask := ⟨0, 0⟩)
      (model := fun facts => ctx.flow facts) (bodies := bodies)
      locked closed.noArrays closed.pure effects lengthOnly
    cases original with
    | integer _ parsed _ =>
      have allowed := readers.integer _ _ parsed
      simpa only [actionStatement, actionExpression, Assignments.Rhs.expression, Parsed.input,
        allowed.2, List.isEmpty_nil, Bool.true_and] using allowed.1
    | boolean _ _ _ parsed =>
      have allowed := readers.condition _ parsed
      simpa only [actionStatement, actionExpression, Assignments.Rhs.expression, Parsed.input,
        allowed.2, List.isEmpty_nil, Bool.true_and] using allowed.1

/-- The native source traversal checks every arm. Combining its exact scalar
readings with the executed loop, procedure and effect guards derives the
complete action-body restriction without assuming it for the resulting code. -/
theorem block {file ctx catalog bodies lengths initial code final}
    (trace : Application.MaskTrace file ctx catalog bodies lengths initial code final)
    (closed : ClosedFunctionContext ctx) (locked : catalog.role = .protectedAction)
    (effects : ctx.argumentEffectsAllowed = false) (lengthOnly : ActionExpressions.ConditionOnly (lengths ctx))
    (loops : ActionControl.LoopFree code) (procedures : code.NoProcedures) (silent : code.Silent) :
    actionBlock code = true := by
  induction trace with
  | empty => rfl
  | basic source _ _ ih =>
    exact Bool.and_eq_true_iff.mpr
      ⟨basic source closed locked effects lengthOnly silent.1,
        ih closed locked effects lengthOnly loops procedures silent.2⟩
  | procedure => exact False.elim procedures
  | @conditional current catalog currentBodies initial positive negative final yes no rest arm
      currentLengths guard _ _ _ left right tail =>
    obtain ⟨_, _, original⟩ := guard
    have readers := ActionExpressions.source (file := file) (mask := ⟨0, 0⟩)
      (model := current.flow) (bodies := currentBodies)
      locked closed.noArrays closed.pure effects lengthOnly
    have allowed := readers.condition _ original
    simp only [actionBlock, allowed.2, List.isEmpty_nil, Bool.true_and, Bool.and_eq_true, and_assoc]
    exact ⟨allowed.1, left closed locked effects lengthOnly loops.1 procedures.1 silent.1,
      right closed locked effects lengthOnly loops.2.1 procedures.2.1 silent.2.1,
      tail closed locked effects lengthOnly loops.2.2 procedures.2.2 silent.2.2⟩
  | iteration => exact False.elim loops

end Silver.Packages.ProtectedObjects.ActionStatements
