module

public import Silver.ScalarInitializerSingleDeclarationDisjoint

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Compose Predicate Occurrence Occurrence.Mixed MainWalk ExpressionFunctions ApplicationPackages Packages

def ending (text : Source) (scan : BodyScan) : Nat :=
  fixedAfter text (fixedAfter text (fixedAfter text scan.position "end" true) "main" true) ";" false

/-- The source footer takes End, Main and the semicolon, copies the native
effect flags as Scan_Step prescribes and then checks the exact EOF. -/
structure Completed (text : Source) (start : ScanResult) (out : ApplicationScan) (answer : ScanResult) : Prop where
  body : out.scan.position ≠ 0
  path : completed out.scan.facts.path = true
  quiet : out.scan.outputOnInvalid = false
  arguments : start.state.dynamicFirst = 0 → out.scan.calledUses.requiresArguments = false
  endToken : ending text out.scan ≠ 0
  eof : Cursor.triviaPosition text (ending text out.scan) = text.length + 1
  returned : answer = footerWords.foldl (fixedStep text) (expandBody start.state out.scan out.queriesValidity)

private theorem footerResult {budget text form scan} (accepted : (suffix budget text form (fixedTokens footerWords) scan).state.position ≠ 0) :
    let final := footerWords.foldl (fixedStep text) scan
    final.state.position ≠ 0 ∧ Cursor.triviaPosition text final.state.position = text.length + 1 ∧
      suffix budget text form (fixedTokens footerWords) scan = final := by
  have finish := fixedPrefix (rest := []) footerWords (by simpa only [List.append_nil] using accepted)
  rw [List.append_nil] at finish
  have checked := finish ▸ accepted
  unfold suffix at checked
  split at checked
  · rename_i complete
    exact ⟨complete.1, complete.2, finish.trans (ite_eq_left complete)⟩
  · exact False.elim (checked rfl)

attribute [local irreducible] mainScan

theorem sourceFooter {budget text form start}
    (accepted : (suffix budget text form statementsTokens start).state.position ≠ 0) :
    Completed text start (mainScan (.single text) .ordinary start {})
      (suffix budget text form statementsTokens start) := by
  let out := mainScan (.single text) .ordinary start {}
  have statement := consume (show (suffix budget text form (.statements :: fixedTokens footerWords) start).state.position ≠ 0 from accepted)
  have positive := origin (statement ▸ accepted)
  change (readStatements text start (.word "end")).state.position ≠ 0 at positive
  rw [readEnd] at positive
  have ok : ¬(out.scan.position = 0 ∨ out.scan.outputOnInvalid ∨ !completed out.scan.facts.path ∨
      (start.state.dynamicFirst = 0 ∧ out.scan.calledUses.requiresArguments)) := by
    intro absent
    exact positive (congrArg (fun r : ScanResult => r.state.position) (ite_eq_left absent))
  have scan : step budget text form .statements start = expandBody start.state out.scan out.queriesValidity :=
    (readEnd text start).trans (ite_eq_right ok)
  rw [scan] at statement
  obtain ⟨ended, eof, returned⟩ := footerResult (statement ▸ accepted)
  simp only [not_or, Bool.not_eq_true', Bool.not_eq_false] at ok
  refine ⟨ok.1, ok.2.2.1, Bool.eq_false_iff.mpr ok.2.1, ?_, ended, eof, statement.trans returned⟩
  intro absent
  exact Bool.eq_false_iff.mpr (fun required => ok.2.2.2 ⟨absent, required⟩)

private theorem emptyTyped : ({} : PackageBindings.Metadata).Typed := by
  simp [PackageBindings.Metadata.Typed, PackageBindings.NameSpan.Typed]

theorem formExecution {budget text form} (raw : Arguments.Runtime.Arguments)
    (accepted : (formResult budget text form).state.position ≠ 0) :
    let file := OriginalFile.single text
    let read := singleDeclarations text form
    let entry := start text form
    let out := mainScan file .ordinary entry {}
    Compose.Expressions.ValidText text ∧ text.all allowedCharacter = true ∧ budget text = true ∧
      Completed text entry out (formResult budget text form) ∧
      ∃ option final rows checks code stores result, ChosenArgument text (headerScan text form).state form.hasArguments option ∧
        AtBegin (originalMain file [] .empty {} option {}) (sourceMainInputs [] option raw) emptyFacts (freshStores emptyFrame)
          read final rows checks [] ∧
        Executed file entry {} (sourceMainInputs [] option raw) (freshStores emptyFrame) rows checks
          ⟨final.functions, final.procedures, .empty⟩ out code stores result := by
  obtain ⟨legal, allowed, charged, _⟩ := acceptedForm accepted
  obtain ⟨positive, body⟩ := readEntry accepted
  have footer := sourceFooter (body ▸ accepted)
  obtain ⟨option, final, rows, checks, chosen, atBegin⟩ := sourceSingle legal form raw positive
  have members : RoutineLibrary.empty.effects = ApplicationPackageCalls.completedEnvironment {} := rfl
  have schema : StateSchema.Valid [] := ⟨List.Pairwise.nil, fun _ member => by cases member⟩
  obtain ⟨code, stores, result, run⟩ := atBegin.run (file := .single text) (info := {}) (option := option) (raw := raw) True.intro emptyTyped schema (fun _ absent => by cases absent) .empty
    members (SharedEnvironment.empty_typed []) SharedEnvironment.empty_localOn (RoutineLibrary.empty_validProcedures [])
    (ExpressionFunctions.PackageNative.PrefixFacts.initial {} rfl).procedureSlots .ordinary ((chosenScan text form).assigned || (singleDeclarations text form).control.assignedInFunctions)
    false footer.body footer.path footer.quiet
  exact ⟨legal, allowed, charged, body.symm ▸ footer, option, final, rows, checks, code, stores, result, chosen, atBegin, run⟩

/-- An Is_Member result selects one of exactly the two source-rendered forms.
The original chosen form and its Form_Result remain available to report flags. -/
theorem memberForm {budget text} (accepted : (calls budget).member text = true) :
    ∃ form ∈ Predicate.allForms, (formResult budget text form).state.position ≠ 0 := by
  obtain ⟨form, member, present⟩ := List.any_eq_true.mp accepted
  exact ⟨form, member, of_decide_eq_true present⟩

/-- Context_Clauses requires Silver_IO for both forms and Silver_Arguments
for the acquisition form. An ordinary Main can import unused operations. -/
theorem acceptedContext {budget text form} (accepted : (formResult budget text form).state.position ≠ 0) :
    (Names.readContext text).ioWith = true ∧
      (form.hasArguments = true → (Names.readContext text).argumentsWith = true) := by
  have route := (acceptedForm accepted).2.2.2
  have positive := route ▸ accepted
  rw [tokens] at positive
  have first := origin ((consume positive) ▸ positive)
  have entered := congrArg (update initialScan) (context budget text form)
  change (update initialScan (parserStep budget text form .contextClauses initialState)).state.position ≠ 0 at first
  rw [entered] at first
  change Names.contextAfter text form.hasArguments ≠ 0 at first
  unfold Names.contextAfter at first
  dsimp only at first
  split at first
  · rename_i enabled
    have clauses := Bool.and_eq_true_iff.mp enabled
    refine ⟨clauses.1, fun acquisition => ?_⟩
    simpa only [acquisition, Bool.not_true, Bool.false_or] using clauses.2
  · exact False.elim (first rfl)

theorem uniqueForm {budget text left right}
    (first : (formResult budget text left).state.position ≠ 0)
    (second : (formResult budget text right).state.position ≠ 0) : left = right := by
  cases left <;> cases right
  · rfl
  · exact False.elim (acceptedFormsDisjoint first second)
  · exact False.elim (acceptedFormsDisjoint second first)
  · rfl

theorem selectedFlags {budget text form} (accepted : (formResult budget text form).state.position ≠ 0) :
    let answer := formResult budget text form
    let publicCalls := calls budget
    publicCalls.member text = true ∧ publicCalls.arguments text = form.hasArguments ∧
      publicCalls.assignment text = answer.assigned ∧ publicCalls.output text = answer.output := by
  cases form with
  | direct =>
    have other : (formResult budget text .argument).state.position = 0 := by
      apply Classical.byContradiction
      intro present
      cases uniqueForm accepted present
    simp only [calls, Predicate.allForms, List.any_cons, List.any_nil, accepted, other, ne_eq,
      not_false_eq_true, not_true_eq_false, decide_true, decide_false,
      Bool.or_false, Bool.true_and, Bool.false_and, Predicate.Form.hasArguments, and_self]
  | argument =>
    have other : (formResult budget text .direct).state.position = 0 := by
      apply Classical.byContradiction
      intro present
      cases uniqueForm accepted present
    simp only [calls, Predicate.allForms, List.any_cons, List.any_nil, accepted, other, ne_eq,
      not_false_eq_true, not_true_eq_false, decide_true, decide_false, Bool.false_or,
      Bool.or_false, Bool.true_and, Bool.false_and, Predicate.Form.hasArguments, and_self]

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
