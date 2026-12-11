module

public import Silver.ScalarCallReadEffects

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.ReadEffects
open ScalarReadEffects PackageBindings Initializers

private def selects (slot : Nat) (key : Key) : Bool :=
  decide (key.callee = .packageFunction slot)

section Callees
variable (slot : Nat) (pos : 0 < slot) (bound : slot ≤ maxRoutines)
include pos bound

private theorem callee_bit (ctx : Context) (key : Key) :
    RoutineSet.get (calleeRead ctx key).directCallees slot = selects slot key := by
  cases kind : key.callee with
  | localFunction index =>
    simp [calleeRead, kind, selects, noReads, emptyRoutineSet_bit slot pos bound]
  | packageFunction id =>
    cases id with
    | zero =>
      simp [calleeRead, kind, calleeReads, singleCallee, selects, Nat.ne_of_gt pos, Ne.symm (Nat.ne_of_gt pos),
        emptyRoutineSet_bit slot pos bound]
    | succ index =>
      have within : slot - 1 < maxRoutines := by omega
      by_cases same : index + 1 = slot
      · subst slot
        simp [calleeRead, kind, selects, calleeReads, singleCallee, RoutineSet.get, emptyRoutineSet,
          List.getD_eq_getElem?_getD, show index < maxRoutines by omega]
      · simp [calleeRead, kind, selects, calleeReads, singleCallee, RoutineSet.get, emptyRoutineSet,
          List.getD_eq_getElem?_getD, List.getElem_set_ne (show index ≠ slot - 1 by omega), within, same]

private theorem collect_bits (effects : List ReadEffect) :
    RoutineSet.get (collectReads effects).directCallees slot =
      effects.any (fun e => RoutineSet.get e.directCallees slot) := by
  induction effects with
  | nil => exact emptyRoutineSet_bit slot pos bound
  | cons head tail ih =>
    simpa only [collectReads, List.foldr_cons, List.any_cons, unionReads_callee_bit _ _ slot pos bound] using
      congrArg (fun tail => RoutineSet.get head.directCallees slot || tail) ih

private theorem binding_bit (ctx : Context) (name : NameSpan) (kind : ScalarKind) (qualified : Bool) :
    RoutineSet.get (bindingRead ctx name kind qualified).directCallees slot = false := by
  cases role : ctx.catalog.role <;> simp [bindingRead, role, noReads, emptyRoutineSet_bit slot pos bound]

private theorem scalar_bit (ctx : Context) (n : Nat) :
    RoutineSet.get (scalarRead ctx n).directCallees slot = false := by
  unfold scalarRead
  split
  · exact binding_bit slot pos bound ..
  · exact emptyRoutineSet_bit slot pos bound

private theorem boolean_binding_bit (ctx : Context) (n : Nat) :
    RoutineSet.get (booleanRead ctx n).directCallees slot = false := by
  unfold booleanRead
  split
  · exact binding_bit slot pos bound ..
  · exact emptyRoutineSet_bit slot pos bound

private theorem existing_integer_bit (ctx : Context) (e : Integer.Expr) :
    RoutineSet.get (integerExisting ctx e).directCallees slot = false := by
  induction e <;> simp_all [integerExisting, scalar_bit slot pos bound, noReads,
    emptyRoutineSet_bit slot pos bound, unionReads_callee_bit _ _ slot pos bound]

private theorem existing_character_bit (ctx : Context) (e : Character.Expr) :
    RoutineSet.get (characterExisting ctx e).directCallees slot = false := by
  induction e <;> simp_all [characterExisting, existing_integer_bit slot pos bound, noReads,
    emptyRoutineSet_bit slot pos bound]

private theorem existing_string_bit (ctx : Context) (e : Bindings.Value) :
    RoutineSet.get (stringExisting ctx e).directCallees slot = false := by
  cases e <;> simp [stringExisting, existing_integer_bit slot pos bound, existing_character_bit slot pos bound,
    noReads, emptyRoutineSet_bit slot pos bound, unionReads_callee_bit _ _ slot pos bound]

private theorem existing_condition_bit (ctx : Context) (e : Predicate.Condition) :
    RoutineSet.get (conditionExisting ctx e).directCallees slot = false := by
  induction e <;> simp_all [conditionExisting, boolean_binding_bit slot pos bound, existing_integer_bit slot pos bound,
    existing_character_bit slot pos bound, collect, collect_bits slot pos bound, List.any_map,
    existing_string_bit slot pos bound, validityRead, noReads, emptyRoutineSet_bit slot pos bound,
    unionReads_callee_bit _ _ slot pos bound, Function.comp_def]

private theorem integer_bit (ctx : Context) (e : IntegerOperand) :
    RoutineSet.get (integer ctx e).directCallees slot = e.calls.any (selects slot) := by
  induction e <;> simp_all [integer, IntegerOperand.calls, existing_integer_bit slot pos bound,
    callee_bit slot pos bound, unionReads_callee_bit _ _ slot pos bound]

private theorem text_bit (ctx : Context) (e : TextTerm) :
    RoutineSet.get (text ctx e).directCallees slot = e.calls.any (selects slot) := by
  induction e <;> simp_all [text, TextTerm.calls, TextTerm.integerOperands, integer_bit slot pos bound, noReads,
    emptyRoutineSet_bit slot pos bound, unionReads_callee_bit _ _ slot pos bound]

private theorem boolean_bit (ctx : Context) (e : BooleanOperand) :
    RoutineSet.get (boolean ctx e).directCallees slot = e.calls.any (selects slot) := by
  induction e <;> simp_all [boolean, BooleanOperand.calls, existing_condition_bit slot pos bound,
    callee_bit slot pos bound, integer_bit slot pos bound, text_bit slot pos bound, unionReads_callee_bit _ _ slot pos bound]

private theorem actual_bit (ctx : Context) (term : ExpressionActual) :
    RoutineSet.get (actual ctx term).directCallees slot = term.calls.any (selects slot) := by
  cases term <;> simp [actual, ExpressionActual.calls, integer_bit slot pos bound, boolean_bit slot pos bound,
    noReads, emptyRoutineSet_bit slot pos bound]

/-- A direct callee occurs at this expression or in the actuals of one of its
originally read nested sites. An edge targets the selected routine itself;
its transitive state reads stay in the independent state mask. -/
theorem complete_direct_callees (ctx : Context) (term : ExpressionActual) (entries : List (Entry ExpressionActual)) :
    RoutineSet.get (complete ctx term entries).directCallees slot = true ↔
      (∃ key ∈ term.calls, key.callee = .packageFunction slot) ∨
      ∃ entry ∈ entries, ∃ arg ∈ entry.written, ∃ key ∈ arg.2.value.calls, key.callee = .packageFunction slot := by
  simp [complete, arguments, collect, collect_bits slot pos bound, List.any_map, Function.comp_def,
    unionReads_callee_bit _ _ slot pos bound, actual_bit slot pos bound, List.any_eq_true, selects]

end Callees

/-- The one-based routine table counts calls from the original operand and
all its syntactically present actuals, including branches that do not run. -/
def directCallees (term : ExpressionActual) (entries : List (Entry ExpressionActual)) : RoutineSet :=
  (List.range maxRoutines).map fun n =>
    let selected := selects (n + 1)
    term.calls.any selected || entries.any fun e => e.written.any fun arg => arg.2.value.calls.any selected

theorem complete_callees (ctx : Context) (term : ExpressionActual) (entries : List (Entry ExpressionActual)) :
    (complete ctx term entries).directCallees = directCallees term entries := by
  apply List.ext_getElem
  · simp [complete, unionReads, unionCallees, directCallees]
  · intro i left right
    have within : i < maxRoutines := by simpa [directCallees] using right
    have source := complete_direct_callees (i + 1) (by omega) (by omega) ctx term entries
    have physical : RoutineSet.get (complete ctx term entries).directCallees (i + 1) =
        (complete ctx term entries).directCallees[i] := by
      simp only [RoutineSet.get, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem left, Option.getD_some]
    rw [← physical]
    apply Bool.eq_iff_iff.mpr
    simpa [directCallees, List.getElem_range, within, selects, List.any_eq_true] using source

end Silver.ScalarFunctions.Occurrence.ReadEffects
