module

public import Silver.ScalarWorkerSingleFormReplay
public import Silver.ScalarInitializerSingleCompileSelectors
public import Silver.ScalarInitializerSingleFormImports

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.SingleForm
open Compose Predicate

/-- Interpret the source form and its three recursive entry points with the
same declaration and statement workers used in the public selectors. -/
noncomputable def Calls.outer (f : Calls) (budget : Source → Bool) : Outer.Calls :=
  let functions : (name : Compose.Expressions.Function) → name.type.meaning := fun
    | .step => f.helper budget
    | name => (f.helpers budget).function name
  let shell : Outer.Calls := {Single.calls budget with
    helpers := {f.helpers budget with function := functions}
    readStatements := f.statements
    scanStep := f.step budget
    suffix := fun text form index scan => f.suffix budget text form (form.tokens.drop (index - 1)) scan
    formResult := f.formResult budget}
  {shell with
    member := Outer.memberBody.eval shell
    arguments := Outer.argumentsBody.eval shell
    assignment := Outer.assignmentBody.eval shell
    output := Outer.outputBody.eval shell}

set_option backward.dsimp.instances true

theorem step_eval (f : Calls) (budget text form token scan) :
    f.step budget text form token scan = Outer.scanStepBody.eval (f.outer budget) {text, form, token, scan} := by
  cases token <;> rfl

theorem form_eval (f : Calls) (budget text form) :
    f.formResult budget text form = Outer.formBody.eval (f.outer budget) {text, form} := rfl

theorem suffix_eval (f : Calls) (budget : Source → Bool) (text : Source) (form : Predicate.Form)
    (index : Nat) (scan : ScanResult) (first : 1 ≤ index) :
    (f.outer budget).suffix text form index scan = Outer.suffixBody.eval (f.outer budget) {text, scan, form, nextToken := index} := by
  dsimp +instances only [Outer.suffixBody, Outer.Expr.eval, Outer.Condition.eval, Outer.IndexRef.eval, Calls.outer, Calls.helpers,
    Single.helpers, Compose.Expressions.modelCalls, Compose.Expressions.modelPrimitives]
  simp only [decide_eq_true_eq]
  by_cases zero : scan.state.position = 0
  · cases form.tokens.drop (index - 1) <;> simp +instances [Calls.suffix, zero]
  · simp +instances only [zero, ↓reduceIte]
    by_cases finished : index > form.tokens.length
    · have enough : form.tokens.length ≤ index - 1 := by omega
      simp +instances [finished, List.drop_eq_nil_of_le enough, Calls.suffix, zero]
    · have present : index - 1 < form.tokens.length := by omega
      have drop := List.drop_eq_getElem_cons present
      have next : index - 1 + 1 = index := by omega
      simp +instances only [finished, ↓reduceIte, Nat.add_sub_cancel, drop, Calls.suffix, next,
        List.getD, List.getElem?_eq_getElem present, Option.getD_some]
      simp +instances [zero]

private theorem contracts_congr (left right : Outer.Calls) (text : Source) (result : Single.PublicResults)
    (forms : left.formResult text = right.formResult text) :
    Single.PublicContracts left text result ↔ Single.PublicContracts right text result := by
  have observed (body : Outer.MembershipBody) : body.eval left text = body.eval right text := by
    cases body with
    | mk selection =>
      cases selection with
      | none => simp only [Outer.MembershipBody.eval, forms]
      | some flag => cases flag <;> simp only [Outer.MembershipBody.eval, Outer.Flag.eval, forms]
  have metadata (table : Single.RoutineTable) :
      Single.metadataSelector.eval table left.formResult text = Single.metadataSelector.eval table right.formResult text := by
    simp only [Single.MetadataSelector.eval, forms]
  have uses : ProcedureDirectUsesNative.select left.formResult text =
      ProcedureDirectUsesNative.select right.formResult text := by
    funext includeLocal
    simp only [ProcedureDirectUsesNative.select, forms]
  constructor
  · intro h
    exact ⟨h.accepts.trans (observed _), h.arguments.trans (observed _), h.assigned.trans (observed _),
      h.output.trans (observed _), h.functions.trans (metadata _), h.procedures.trans (metadata _),
      h.directUses.trans uses⟩
  · intro h
    exact ⟨h.accepts.trans (observed _).symm, h.arguments.trans (observed _).symm,
      h.assigned.trans (observed _).symm, h.output.trans (observed _).symm,
      h.functions.trans (metadata _).symm, h.procedures.trans (metadata _).symm,
      h.directUses.trans uses.symm⟩

/-- All executable postconditions observe the same direct and argument
form results, including every way that either form can reject. -/
theorem public_contracts (f : Calls) (budget : Source → Bool) (text : Source)
    (reached : ∀ form, Expressions.ValidText text → Reached f text form) (result : Single.PublicResults) :
    Single.PublicContracts (f.outer budget) text result ↔
      Single.PublicContracts ((Single.physicalForms budget).bind budget) text result :=
  contracts_congr _ _ text result (funext fun form => form_result f budget text form (reached form))

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.SingleForm
