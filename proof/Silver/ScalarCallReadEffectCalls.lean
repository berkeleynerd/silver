module

public import Silver.ScalarCallReadEffectLocality
public import Silver.ScalarExpressionFunctionBody

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.ReadEffects.Locality
open Packages ExpressionFunctions

private theorem inputs_congr {f g : α → Option Value} (items : List α)
    (same : ∀ item ∈ items, f item = g item) : evaluateInputs f items = evaluateInputs g items := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
      simp only [evaluateInputs, same head List.mem_cons_self,
        ih (fun item member => same item (List.mem_cons_of_mem _ member))]

/-- The same occurrence table is evaluated in two caller frames. Its existing
finite-fuel descent checks argument types before applying the established
locality of an earlier body. Written actuals and all nested sites share the
one incoming frame; source selector order cannot change the result. -/
theorem evaluate_agrees {cells : List ScalarProcedures.Cell} {first second : SharedState}
    (same : SharedAgreement cells first second) (base : State) (layout : FrameLayout)
    (callees : Callee → List ScalarProcedures.Cell) (caller : Caller)
    (entries : List (Entry ExpressionActual)) (left right : Bodies)
    (declarations : SameDeclarations left right)
    (bodyLocal : ∀ id a b, left id = some a → right id = some b → Included (callees id) cells →
      ∀ values, ArgumentsFit a.signature.formals values →
        b.execute (state base layout second) values = a.execute (state base layout first) values)
    (shapes : ∀ entry ∈ entries, ∀ arg ∈ entry.written, actualScalar arg.2.value)
    (covered : Included (Footprint.collect (entries.map (Footprint.arguments layout callees))) cells)
    (fuel : Nat) (key : Key) (callee : Included (callees key.callee) cells) :
    evaluate (expressionActualOps caller) entries right fuel (state base layout second) key =
      evaluate (expressionActualOps caller) entries left fuel (state base layout first) key := by
  induction fuel generalizing key with
  | zero => rfl
  | succ fuel ih =>
      simp only [evaluate, resolve]
      cases source : lookup entries key with
      | none => rfl
      | some entry =>
          simp only [Option.bind_some]
          have declared := declarations key.callee
          cases l : left key.callee with
          | none =>
              cases r : right key.callee with
              | none => rfl
              | some b => simp [l, r] at declared
          | some a =>
              cases r : right key.callee with
              | none => simp [l, r] at declared
              | some b =>
                  obtain ⟨firstEq, signature⟩ := Prod.mk.inj (Option.some.inj (by
                    simpa only [l, r, Option.map_some, Body.declaration] using declared))
                  change a.firstFormal = b.firstFormal at firstEq
                  change a.signature = b.signature at signature
                  simp only [Option.bind_some, firstEq, signature]
                  split
                  · rfl
                  · cases order : formalOrder b.firstFormal b.signature.formals.length entry.written with
                    | none => rfl
                    | some ordered =>
                        simp only [Option.bind_some]
                        split
                        · simp only [Option.bind_some, signature]
                          have permutation := (formalOrder_spec order).1
                          have original := lookup_mem source
                          have inputSame :
                              evaluateInputs (fun arg => (expressionActualOps caller).evaluate
                                (withinActual key arg.2 (evaluate (expressionActualOps caller) entries right fuel))
                                (state base layout second) arg.2.value) ordered =
                              evaluateInputs (fun arg => (expressionActualOps caller).evaluate
                                (withinActual key arg.2 (evaluate (expressionActualOps caller) entries left fuel))
                                (state base layout first) arg.2.value) ordered := by
                            apply inputs_congr
                            intro arg member
                            have written := permutation.mem_iff.mpr member
                            apply actual_agrees same base layout callees
                            · intro child childCovered
                              unfold withinActual
                              split
                              · exact ih child childCovered
                              · rfl
                            · exact shapes entry original arg written
                            · exact (covered.collect original).collect written
                          rw [inputSame]
                          cases inputs : evaluateInputs (fun arg => (expressionActualOps caller).evaluate
                            (withinActual key arg.2 (evaluate (expressionActualOps caller) entries left fuel))
                            (state base layout first) arg.2.value) ordered with
                          | none => rfl
                          | some values =>
                              simp only [Option.bind_some]
                              split
                              · rename_i fitting
                                have fit : ArgumentsFit a.signature.formals values := by
                                  rw [signature]
                                  exact (checkArguments_iff _ _).mp fitting
                                rw [bodyLocal key.callee a b l r callee values fit]
                              · rfl
                        · rfl

/-- Prefix validity comes from earlier declarations. This specializes the
relational call induction to their actual executions and concrete read lists. -/
theorem prefix_evaluate_agrees {cells : List ScalarProcedures.Cell} {first second : SharedState}
    (same : SharedAgreement cells first second) (base : State) (layout : FrameLayout)
    (caller : Caller) (entries : List (Entry ExpressionActual))
    {prior : Prefix} {schema : StateSchema} (valid : prior.Valid schema)
    (firstFits : schema.Fits first.globals) (secondFits : schema.Fits second.globals)
    (shapes : ∀ entry ∈ entries, ∀ arg ∈ entry.written, actualScalar arg.2.value)
    (covered : Included (Footprint.collect (entries.map (Footprint.arguments layout prior.reads))) cells)
    (key : Key) (callee : Included (prior.reads key.callee) cells) :
    evaluateAt (expressionActualOps caller) entries (prior.bodies second.globals) (state base layout second) key =
      evaluateAt (expressionActualOps caller) entries (prior.bodies first.globals) (state base layout first) key := by
  apply evaluate_agrees same base layout prior.reads caller entries _ _
    (prior.bodies_declarations first.globals second.globals) _ shapes covered (key.site.width + 1) key callee
  intro id a b selected other included values fit
  obtain ⟨matched, found, equal⟩ := Prefix.bodies_agree valid firstFits secondFits selected
    (same.globals.mono included) (state base layout first) (state base layout second) fit
  have identical := Option.some.inj (found.symm.trans other)
  subst matched
  exact equal.symm

/-- A checked original mixed operand observes only its concrete footprint and
those of every written actual in its original occurrence table. -/
theorem complete_agrees {first second : SharedState} (base : State) (layout : FrameLayout)
    (caller : Caller) (entries : List (Entry ExpressionActual)) (term : ExpressionActual)
    {prior : Prefix} {schema : StateSchema} (valid : prior.Valid schema)
    (firstFits : schema.Fits first.globals) (secondFits : schema.Fits second.globals)
    (shape : actualScalar term)
    (shapes : ∀ entry ∈ entries, ∀ arg ∈ entry.written, actualScalar arg.2.value)
    (same : SharedAgreement (Footprint.complete layout prior.reads term entries) first second) :
    term.evaluate (evaluateAt (expressionActualOps caller) entries (prior.bodies second.globals)) (state base layout second) =
      term.evaluate (evaluateAt (expressionActualOps caller) entries (prior.bodies first.globals)) (state base layout first) := by
  have root : Included (Footprint.actual layout prior.reads term) (Footprint.complete layout prior.reads term entries) :=
    fun _ member => List.mem_append_left _ member
  have table : Included (Footprint.collect (entries.map (Footprint.arguments layout prior.reads)))
      (Footprint.complete layout prior.reads term entries) := fun _ member => List.mem_append_right _ member
  exact actual_agrees same base layout prior.reads _ _
    (fun key included => prefix_evaluate_agrees same base layout caller entries valid firstFits secondFits shapes table key included)
    term shape root

end Silver.ScalarFunctions.Occurrence.ReadEffects.Locality
