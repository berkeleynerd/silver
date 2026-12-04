module

public import Silver.ScalarInitializerSingleShell

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Predicate Compose

/-- The three linked entry points above the original declaration and
statement readers. The call to Step in Scan_Step uses the physical declaration
reader; Read_Statements uses the same body, catalogue and procedure table. -/
structure FormReaders where
  scanStep : Source → Predicate.Form → Predicate.Token → ScanResult → ScanResult
  scanSuffix : Source → Predicate.Form → Nat → ScanResult → ScanResult
  formResult : Source → Predicate.Form → ScanResult

noncomputable def FormReaders.bind (readers : FormReaders) (budget : Source → Bool) : Outer.Calls :=
  {calls budget with scanStep := readers.scanStep, suffix := readers.scanSuffix, formResult := readers.formResult}

/-- Source equations for the three calls. State validity is needed only on
the original traversal. Every recursive call is within the selected form's
token range, including the one-past-end return. -/
structure FormEquations (readers : FormReaders) (budget : Source → Bool)
    (valid : Source → ScanResult → Prop) : Prop where
  initial : ∀ text, Expressions.ValidText text → valid text initialScan
  step : ∀ text, Expressions.ValidText text → ∀ form token scan, token ∈ form.tokens →
    valid text scan → scan.state.position ≠ 0 →
    readers.scanStep text form token scan = Outer.scanStepBody.eval (readers.bind budget) {text,form,token,scan}
  preserves : ∀ text, Expressions.ValidText text → ∀ form token scan, token ∈ form.tokens →
    valid text scan → scan.state.position ≠ 0 → valid text (readers.scanStep text form token scan)
  suffix : ∀ text, Expressions.ValidText text → ∀ form index scan, valid text scan →
    1 ≤ index → index ≤ form.tokens.length + 1 →
    readers.scanSuffix text form index scan = Outer.suffixBody.eval (readers.bind budget) {text,form,scan,nextToken := index}
  form : ∀ text form, readers.formResult text form = Outer.formBody.eval (readers.bind budget) {text,form}

set_option backward.dsimp.instances true

private def suffixBranch (advance : Source → Predicate.Form → Predicate.Token → ScanResult → ScanResult)
    (recurse : Source → Predicate.Form → Nat → ScanResult → ScanResult)
    (text : Source) (form : Predicate.Form) (index : Nat) (scan : ScanResult) : ScanResult :=
  if scan.state.position = 0 then invalidScan
  else if index > form.tokens.length then
    if Cursor.triviaPosition text scan.state.position = text.length + 1 then scan else invalidScan
  else recurse text form (index + 1) (advance text form (form.tokens.getD (index - 1) (.helper (.symbol ";"))) scan)

private theorem suffixBody (readers : FormReaders) (budget text form index scan) :
    Outer.suffixBody.eval (readers.bind budget) {text,form,scan,nextToken := index} =
      suffixBranch readers.scanStep readers.scanSuffix text form index scan := by
  dsimp +instances only [Outer.suffixBody, Outer.Expr.eval, Outer.Condition.eval, Outer.IndexRef.eval]
  simp only [decide_eq_true_eq]
  rfl

noncomputable def physicalForms (budget : Source → Bool) : FormReaders :=
  ⟨(calls budget).scanStep, (calls budget).suffix, (calls budget).formResult⟩

theorem physicalForms_equations (budget : Source → Bool) :
    FormEquations (physicalForms budget) budget (fun _ _ => True) where
  initial _ _ := True.intro
  step text _ form token scan _ _ _ := step_eval budget text form token scan
  preserves _ _ _ _ _ _ _ _ := True.intro
  suffix text _ form index scan _ first _ := suffix_eval budget text form index scan first
  form text form := form_eval budget text form

private theorem FormEquations.readSuffix {readers budget valid} (source : FormEquations readers budget valid)
    (text : Source) (legal : Expressions.ValidText text) (form : Predicate.Form) (index : Nat) (scan : ScanResult)
    (state : valid text scan) (first : 1 ≤ index) (last : index ≤ form.tokens.length + 1) :
    readers.scanSuffix text form index scan = (physicalForms budget).scanSuffix text form index scan := by
  rw [source.suffix text legal form index scan state first last, suffixBody,
    (physicalForms_equations budget).suffix text legal form index scan True.intro first last, suffixBody]
  unfold suffixBranch
  by_cases zero : scan.state.position = 0
  · simp only [zero, ↓reduceIte]
  · simp only [zero, ↓reduceIte]
    by_cases finish : index > form.tokens.length
    · simp only [finish, ↓reduceIte]
    · simp only [finish, ↓reduceIte]
      let token := form.tokens.getD (index - 1) (.helper (.symbol ";"))
      have present : index - 1 < form.tokens.length := by omega
      have member : token ∈ form.tokens := by
        simp only [token, List.getD, List.getElem?_eq_getElem present, Option.getD_some]
        exact List.getElem_mem present
      have next := source.preserves text legal form token scan member state zero
      have advance : readers.scanStep text form token scan = (physicalForms budget).scanStep text form token scan := by
        rw [source.step text legal form token scan member state zero]
        cases token <;> rfl
      change readers.scanSuffix text form (index+1) (readers.scanStep text form token scan) = _
      rw [source.readSuffix text legal form (index+1) _ next (by omega) (by omega), advance]
termination_by form.tokens.length + 1 - index
decreasing_by omega

/-- Form_Result is recovered from its rendered body over the original callee
table, including invalid text and exhausted-work-budget results. -/
theorem FormEquations.readForm {readers budget valid} (source : FormEquations readers budget valid)
    (text : Source) (form : Predicate.Form) : readers.formResult text form = formResult budget text form := by
  rw [source.form]
  change (if decide (0 < text.length ∧ text.length ≤ maxSourceLength) && text.all allowedCharacter && budget text
    then readers.scanSuffix text form 1 initialScan else invalidScan) = _
  unfold formResult
  split
  · rename_i allowed
    have legal : Expressions.ValidText text := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).1).1
    exact source.readSuffix text legal form 1 initialScan (source.initial text legal) (by omega) (by omega)
  · rfl

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
