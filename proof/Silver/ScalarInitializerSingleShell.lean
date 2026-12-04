module

public import Silver.ScalarInitializerSingleAdapter

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Predicate Compose Occurrence Occurrence.Mixed ApplicationPackages

def update (scan : ScanResult) (next : ParserState) : ScanResult :=
  {scan with state := next, assigned := scan.assigned || next.assignedInFunctions}

noncomputable def step (budget : Source → Bool) (text : Source) (form : Predicate.Form) (token : Predicate.Token) (scan : ScanResult) : ScanResult :=
  match token with
  | .helper item => update scan (parserStep budget text form item scan.state)
  | .statements => readStatements text scan (.word "end")

noncomputable def suffix (budget : Source → Bool) (text : Source) (form : Predicate.Form) : List Predicate.Token → ScanResult → ScanResult
  | [], start => if start.state.position ≠ 0 ∧ Cursor.triviaPosition text start.state.position = text.length + 1 then start else invalidScan
  | first :: rest, start => if start.state.position = 0 then invalidScan else suffix budget text form rest (step budget text form first start)

noncomputable def formResult (budget : Source → Bool) (text : Source) (form : Predicate.Form) : ScanResult :=
  if decide (0 < text.length ∧ text.length ≤ maxSourceLength) && text.all allowedCharacter && budget text then
    suffix budget text form form.tokens initialScan else invalidScan

/-- Canonical interpretations at Scan_Step, Scan_Suffix, Form_Result, and the
four Boolean selectors. Only the original source charge is supplied by the
caller. Its value is tested before either form traverses the source. -/
noncomputable def functions (budget : Source → Bool) : (s : Compose.Expressions.Function) → s.type.meaning
  | .step => nativeStep budget
  | fn => helperSymbols budget fn

noncomputable def calls (budget : Source → Bool) : Outer.Calls where
  helpers := {helpers budget with function := functions budget}
  body := BodyNative.modelCalls
  readStatements := readStatements
  scanStep := step budget
  suffix := fun text form i scan => suffix budget text form (form.tokens.drop (i - 1)) scan
  formResult := formResult budget
  member := fun text => Predicate.allForms.any fun form => decide ((formResult budget text form).state.position ≠ 0)
  arguments := fun text => Predicate.allForms.any fun form => decide ((formResult budget text form).state.position ≠ 0) && form.hasArguments
  assignment := fun text => Predicate.allForms.any fun form => decide ((formResult budget text form).state.position ≠ 0) && (formResult budget text form).assigned
  output := fun text => Predicate.allForms.any fun form => decide ((formResult budget text form).state.position ≠ 0) && (formResult budget text form).output

set_option backward.dsimp.instances true

theorem step_eval (budget : Source → Bool) (text : Source) (form : Predicate.Form) (token : Predicate.Token) (scan : ScanResult) :
    step budget text form token scan = Outer.scanStepBody.eval (calls budget) {text, form, token, scan} := by cases token <;> rfl

theorem form_eval (budget : Source → Bool) (text : Source) (form : Predicate.Form) :
    formResult budget text form = Outer.formBody.eval (calls budget) {text,form} := rfl

theorem suffix_eval (budget : Source → Bool) (text : Source) (form : Predicate.Form) (index : Nat) (scan : ScanResult)
    (first : 1 ≤ index) :
    (calls budget).suffix text form index scan = Outer.suffixBody.eval (calls budget) {text,scan,form,nextToken := index} := by
  dsimp +instances only [Outer.suffixBody, Outer.Expr.eval, Outer.Condition.eval, Outer.IndexRef.eval, calls, helpers,
    Compose.Expressions.modelCalls, Compose.Expressions.modelPrimitives]
  simp only [decide_eq_true_eq]
  by_cases zero : scan.state.position = 0
  · cases form.tokens.drop (index - 1) <;> simp +instances [suffix, zero]
  · simp +instances only [zero, ↓reduceIte]
    by_cases finished : index > form.tokens.length
    · have enough : form.tokens.length ≤ index - 1 := by omega
      simp +instances [finished, List.drop_eq_nil_of_le enough, suffix, zero]
    · have present : index - 1 < form.tokens.length := by omega
      have drop := List.drop_eq_getElem_cons present
      have next : index - 1 + 1 = index := by omega
      simp +instances only [finished, ↓reduceIte, Nat.add_sub_cancel, drop, suffix, next,
        List.getD, List.getElem?_eq_getElem present, Option.getD_some]
      simp +instances [zero]

theorem selectors (budget : Source → Bool) (text : Source) :
    let fn := calls budget
    fn.member text = Outer.memberBody.eval fn text ∧ fn.arguments text = Outer.argumentsBody.eval fn text ∧
    fn.assignment text = Outer.assignmentBody.eval fn text ∧ fn.output text = Outer.outputBody.eval fn text := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp only [calls, Outer.memberBody, Outer.MembershipBody.eval, Bool.and_true]
  rfl

theorem origin {budget text form scan tokens} (positive : (suffix budget text form tokens scan).state.position ≠ 0) : scan.state.position ≠ 0 := by
  intro zero
  cases tokens <;> simp only [suffix, zero, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at positive
  all_goals exact positive rfl

theorem acceptedForm {budget text form} (accepted : (formResult budget text form).state.position ≠ 0) :
    Compose.Expressions.ValidText text ∧ text.all allowedCharacter = true ∧ budget text = true ∧
      formResult budget text form = suffix budget text form form.tokens initialScan := by
  unfold formResult at accepted ⊢
  split at accepted
  · rename_i ok
    rw [ite_eq_left ok]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨ok.1.1, ok.1.2, ok.2, rfl⟩
  · exact False.elim (accepted rfl)

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
