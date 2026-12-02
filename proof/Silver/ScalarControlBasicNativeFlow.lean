module

public import Silver.ScalarControlBasicDomain
public import Silver.PredicateBodyFlowValidity
public import Silver.ScalarExpressionNativeAlgebra

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative
open Predicate Compose ApplicationPackages ControlBlocks

private theorem finish_flowReady {ctx text before raw} (ready : raw.scan.FlowReady ctx)
    (progress : before.scan.position < (bodyToken text raw.scan (.symbol ";")).position) :
    (Basic.finish text before raw).scan.FlowReady ctx := by
  rw [Basic.finish, ite_eq_right (Nat.not_le.mpr progress)]
  exact ready

/-- A successful scalar update is nonempty and contained in the declared
native interval. Those guards bound both endpoints independently of how the
RHS was parsed or evaluated. Boolean updates preserve the scalar cells. -/
private theorem assignment_flowReady {ctx before text}
    (env : ScalarExpression.ValidEnvironment text ctx.scalarNames)
    (ready : before.FlowReady ctx) (rhs : Assignments.Rhs)
    (positive : (rhs.scan text ctx before).position ≠ 0) :
    (rhs.scan text ctx before).FlowReady ctx := by
  cases rhs with
  | integer value =>
    let slot := scalarTarget text ctx before.position
    change (Assignments.integerScan ctx before slot value.original.after value.bounds).position ≠ 0 at positive
    unfold Assignments.Rhs.scan Assignments.integerScan at *
    dsimp only at *
    split at positive
    · exact False.elim (positive rfl)
    · rename_i allowed
      have named : slot ≠ 0 := fun zero => allowed (Or.inl zero)
      have capacity : slot ≤ ctx.scalarNames.length := ScalarExpression.lookup_bound ..
      have writable : (ScalarExpression.binding ctx.scalarNames slot).mutable = true := by
        apply Bool.eq_true_of_ne_false
        intro immutable
        exact allowed (.inr (.inl (by simp only [immutable, Bool.not_false])))
      have nonempty : value.bounds.isEmpty = false :=
        Bool.eq_false_iff.mpr (fun empty => allowed (.inr (.inr (.inr (.inl empty)))))
      have lower : ¬ value.bounds.lower <
          (ScalarExpression.binding ctx.scalarNames slot).declaredBounds.lower :=
        fun bad => allowed (.inr (.inr (.inr (.inr (.inl bad)))))
      have upper : ¬ value.bounds.upper >
          (ScalarExpression.binding ctx.scalarNames slot).declaredBounds.upper :=
        fun bad => allowed (.inr (.inr (.inr (.inr (.inr bad)))))
      have declared := (env.2 _ (ScalarExpression.Native.binding_mem
        (Nat.pos_of_ne_zero named) capacity)).2.2.2.2.1
      have typed : value.bounds.Bounded := by
        have ordered : ¬ value.bounds.upper < value.bounds.lower := by
          simpa only [Integer.Interval.isEmpty, decide_eq_false_iff_not] using nonempty
        dsimp only [Integer.Interval.Bounded, Integer.InRange] at declared ⊢
        omega
      rw [ite_eq_right allowed]
      exact ScalarMetadata.FlowReady.replace ready slot value.bounds
        (Nat.pos_of_ne_zero named) capacity writable typed nonempty
        (fun _ within => by rcases within with ⟨lo, hi⟩; constructor <;> omega)
  | boolean value =>
    simp only [Assignments.Rhs.scan, Assignments.booleanScan] at positive ⊢
    split at positive
    · exact False.elim (positive rfl)
    · rename_i permitted
      rw [ite_eq_right permitted]
      exact ready

/-- Every accepted basic statement preserves the full native scalar-flow
validity used by the next physical reader. Path bounds are proved separately
by basic_domain; no extra premise is imposed on admitted programs. -/
theorem basic_flowReady {file ctx catalog static lengths before item after}
    (step : Statements.StepAt file ctx catalog static lengths before item after)
    (env : ScalarExpression.ValidEnvironment file.prefixBytes ctx.scalarNames)
    (ready : before.scan.FlowReady ctx) : after.scan.FlowReady ctx := by
  cases step with
  | null => exact ready
  | reject read =>
    rw [read.result]
    exact finish_flowReady (ScalarMetadata.FlowReady.withPath ready _) read.progress
  | @assignment rhs _ _ _ _ _ _ _ accepted advanced =>
    have scan : (rhs.finish file.prefixBytes ctx catalog before).scan = rhs.scan file.prefixBytes ctx before.scan := by
      unfold Assignments.Rhs.finish
      dsimp only
      split <;> rfl
    exact finish_flowReady (scan ▸ assignment_flowReady env ready rhs accepted) (scan ▸ advanced)
  | arrayAssignment _ _ _ _ _ advanced => exact finish_flowReady ready advanced
  | textAssignment original _ =>
    change ScalarMetadata.FlowReady ctx.scalarNames ctx.declarationCount after.scan.facts
    rw [original.fields.2.2.2.1]
    exact ready
  | output original _ _ _ =>
    cases original with
    | step native _ _ _ _ _ positive =>
      unfold OutputStatement.finish at positive ⊢
      split at positive
      · exact False.elim (positive rfl)
      · rename_i allowed
        rw [ite_eq_right allowed]
        unfold Basic.finish at positive
        dsimp only at positive
        split at positive
        · exact False.elim (positive rfl)
        · rename_i advance
          exact finish_flowReady ready (Nat.lt_of_not_ge advance)

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative
