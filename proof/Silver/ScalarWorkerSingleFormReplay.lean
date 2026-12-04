module

public import Silver.ScalarInitializerSingleRoute

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.SingleForm
open Compose Predicate Occurrence Occurrence.Mixed ApplicationPackages

/-- The two calls replaced in the original outer form evaluator. Ordinary
shell tokens retain the original implementation of Step. -/
structure Calls where
  declarations : Source → ParserState → Bool → ParserState
  statements : Source → ScanResult → ShellToken → ScanResult

namespace Calls

noncomputable def helpers (f : Calls) (budget : Source → Bool) : Compose.Expressions.Calls :=
  {Single.helpers budget with function := fun
    | .readDeclarations => f.declarations
    | fn => Single.helperSymbols budget fn}

noncomputable def helper (f : Calls) (budget : Source → Bool) (text : Source) (form : Compose.Form)
    (token : ShellToken) (state : ParserState) :=
  Compose.Expressions.stepBody.eval (f.helpers budget) (Compose.Expressions.Context.locals {text, form, token, state})

noncomputable def step (f : Calls) (budget : Source → Bool) (text : Source) (form : Predicate.Form) :
    Predicate.Token → ScanResult → ScanResult
  | .helper item, scan => Single.update scan (f.helper budget text form.helper item scan.state)
  | .statements, scan => f.statements text scan (.word "end")

noncomputable def suffix (f : Calls) (budget : Source → Bool) (text : Source) (form : Predicate.Form) :
    List Predicate.Token → ScanResult → ScanResult
  | [], scan => if scan.state.position ≠ 0 ∧ Cursor.triviaPosition text scan.state.position = text.length + 1
      then scan else invalidScan
  | item :: rest, scan => if scan.state.position = 0 then invalidScan else f.suffix budget text form rest (f.step budget text form item scan)

noncomputable def formResult (f : Calls) (budget : Source → Bool) (text : Source) (form : Predicate.Form) : ScanResult :=
  if decide (0 < text.length ∧ text.length ≤ maxSourceLength) && text.all allowedCharacter && budget text
  then f.suffix budget text form form.tokens initialScan else invalidScan

end Calls

variable (f : Calls) (budget : Source → Bool) (text : Source) (form : Predicate.Form)

private theorem stopped (items : List Predicate.Token) (scan : ScanResult) (failed : scan.state.position = 0) :
    f.suffix budget text form items scan = Single.suffix budget text form items scan := by
  cases items with
  | nil => rfl
  | cons item rest => simp only [Calls.suffix, Single.suffix, failed, ite_true]

private theorem fixed_step (spelling : String) (word : Bool) (scan : ScanResult) (present : scan.state.position ≠ 0) :
    f.step budget text form (.helper (.fixed spelling word)) scan = Single.fixedStep text scan (spelling, word) ∧
    Single.step budget text form (.helper (.fixed spelling word)) scan = Single.fixedStep text scan (spelling, word) := by
  have native := congrArg (Single.update scan) (Single.fixed budget text form spelling word scan.state present)
  exact ⟨native, native⟩

attribute [local irreducible] Single.parserStep Single.readStatements fixedAfter argumentAt Names.contextAfter

private theorem argument_step (scan : ScanResult) (present : scan.state.position ≠ 0) :
    f.step budget text form (.helper .argumentDeclaration) scan = Single.step budget text form (.helper .argumentDeclaration) scan := by
  change Single.update scan (f.helper budget text form.helper .argumentDeclaration scan.state) =
    Single.update scan (Single.parserStep budget text form .argumentDeclaration scan.state)
  apply congrArg (Single.update scan)
  rw [Single.argument budget text form scan.state present]
  change (if decide (scan.state.position = 0) then invalidState else argumentAt text scan.state) = _
  simp only [present, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem context_step :
    f.step budget text form (.helper .contextClauses) initialScan = Single.step budget text form (.helper .contextClauses) initialScan := by
  change Single.update initialScan (f.helper budget text form.helper .contextClauses initialState) =
    Single.update initialScan (Single.parserStep budget text form .contextClauses initialState)
  apply congrArg (Single.update initialScan)
  rw [Single.context budget text form]
  cases form <;> rfl

private theorem declaration_step (state : ParserState) (present : state.position ≠ 0) :
    f.helper budget text form.helper .declarations state = f.declarations text state form.hasArguments := by
  cases form <;> change (if decide (state.position = 0) then invalidState else f.declarations text state _) = _ <;>
    simp only [present, decide_false, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem fixed_prefix (items : List (String × Bool)) (rest : List Predicate.Token) (scan : ScanResult)
    (next : let last := items.foldl (Single.fixedStep text) scan
      last.state.position ≠ 0 → f.suffix budget text form rest last = Single.suffix budget text form rest last) :
    f.suffix budget text form (Single.fixedTokens items ++ rest) scan =
      Single.suffix budget text form (Single.fixedTokens items ++ rest) scan := by
  induction items generalizing scan with
  | nil =>
    by_cases failed : scan.state.position = 0
    · exact stopped f budget text form rest scan failed
    · exact next failed
  | cons item more ih =>
    obtain ⟨word, mode⟩ := item
    by_cases failed : scan.state.position = 0
    · exact stopped f budget text form _ scan failed
    · change (if scan.state.position = 0 then _ else f.suffix budget text form (Single.fixedTokens more ++ rest)
        (f.step budget text form (.helper (.fixed word mode)) scan)) =
        (if scan.state.position = 0 then _ else Single.suffix budget text form (Single.fixedTokens more ++ rest)
        (Single.step budget text form (.helper (.fixed word mode)) scan))
      obtain ⟨physical, original⟩ := fixed_step f budget text form word mode scan failed
      rw [ite_eq_right failed, ite_eq_right failed, physical, original]
      exact ih _ next

/-- Only the calls reached from the real header and argument form are
required. The enclosing form does not have to return a positive cursor. -/
structure Reached (f : Calls) (text : Source) (form : Predicate.Form) : Prop where
  declarations : ∀ (_present : (Single.chosenScan text form).state.position ≠ 0),
    f.declarations text (Single.chosenScan text form).state form.hasArguments = (singleDeclarations text form).control
  statements : (singleDeclarations text form).control.position ≠ 0 →
    f.statements text (Single.start text form) (.word "end") = Single.readStatements text (Single.start text form) (.word "end")

private theorem declaration_suffix (reached : Reached f text form) (present : (Single.chosenScan text form).state.position ≠ 0) :
    let s := Single.chosenScan text form
    f.suffix budget text form Single.declarationTokens s = Single.suffix budget text form Single.declarationTokens s := by
  let s := Single.chosenScan text form
  let read := singleDeclarations text form
  have native := declaration_step f budget text form s.state present
  have physical : f.step budget text form (.helper .declarations) s = Single.declaredScan text form read := by
    change Single.update s _ = _
    rw [native, reached.declarations present]
    exact congrArg (fun flag : Bool => (⟨read.control, s.assigned || read.control.assignedInFunctions, flag⟩ : ScanResult)) (Single.chosenOutput text form)
  have original : Single.step budget text form (.helper .declarations) s = Single.declaredScan text form read := by
    change Single.update s _ = _
    rw [Single.declarations budget text form s.state present, Single.chosenDeclarations text form present]
    exact congrArg (fun flag : Bool => (⟨read.control, s.assigned || read.control.assignedInFunctions, flag⟩ : ScanResult)) (Single.chosenOutput text form)
  change (if s.state.position = 0 then _ else f.suffix budget text form _ (f.step budget text form (.helper .declarations) s)) =
    (if s.state.position = 0 then _ else Single.suffix budget text form _ (Single.step budget text form (.helper .declarations) s))
  rw [ite_eq_right present, ite_eq_right present, physical, original]
  refine fixed_prefix f budget text form [("begin", true)] Single.statementsTokens (Single.declaredScan text form read) ?_
  let afterBegin := Single.fixedStep text (Single.declaredScan text form read) ("begin", true)
  change afterBegin.state.position ≠ 0 → f.suffix budget text form Single.statementsTokens afterBegin =
    Single.suffix budget text form Single.statementsTokens afterBegin
  intro beforeBody
  change (Single.fixedStep text (Single.declaredScan text form read) ("begin", true)).state.position ≠ 0 at beforeBody
  have seen : read.control.position ≠ 0 := fixedAfter_nonzero beforeBody
  have entry : Single.fixedStep text (Single.declaredScan text form read) ("begin", true) = Single.start text form := by
    change (⟨_, (s.assigned || read.control.assignedInFunctions) || read.control.assignedInFunctions, false⟩ : ScanResult) = _
    simp only [Bool.or_assoc, Bool.or_self]
    rfl
  change f.suffix budget text form Single.statementsTokens (Single.fixedStep text (Single.declaredScan text form read) ("begin", true)) =
    Single.suffix budget text form Single.statementsTokens (Single.fixedStep text (Single.declaredScan text form read) ("begin", true))
  rw [entry] at beforeBody ⊢
  change (if (Single.start text form).state.position = 0 then _ else f.suffix budget text form (Single.fixedTokens Single.footerWords)
      (f.statements text (Single.start text form) (.word "end"))) =
    (if (Single.start text form).state.position = 0 then _ else Single.suffix budget text form (Single.fixedTokens Single.footerWords)
      (Single.readStatements text (Single.start text form) (.word "end")))
  rw [ite_eq_right beforeBody, ite_eq_right beforeBody, reached.statements seen]
  exact fixed_prefix f budget text form Single.footerWords [] _ (fun _ => rfl)

private theorem header_suffix (reached : Reached f text form) (present : (Single.headerScan text form).state.position ≠ 0) :
    f.suffix budget text form (Single.afterHeader form) (Single.headerScan text form) =
      Single.suffix budget text form (Single.afterHeader form) (Single.headerScan text form) := by
  cases form with
  | direct => exact declaration_suffix f budget text .direct reached present
  | argument =>
    let h := Single.headerScan text .argument
    have next : Single.step budget text .argument (.helper .argumentDeclaration) h = Single.chosenScan text .argument :=
      congrArg (Single.update h) (Single.argument budget text .argument h.state present)
    have actual : f.step budget text .argument (.helper .argumentDeclaration) h = Single.chosenScan text .argument :=
      (argument_step f budget text .argument h present).trans next
    change (if h.state.position = 0 then _ else f.suffix budget text .argument Single.declarationTokens
        (f.step budget text .argument (.helper .argumentDeclaration) h)) =
      (if h.state.position = 0 then _ else Single.suffix budget text .argument Single.declarationTokens
        (Single.step budget text .argument (.helper .argumentDeclaration) h))
    rw [ite_eq_right present, ite_eq_right present, actual, next]
    by_cases failed : (Single.chosenScan text .argument).state.position = 0
    · exact stopped f budget text .argument _ _ failed
    · exact declaration_suffix f budget text .argument reached failed

/-- Equality includes invalid input, early header failure, any failed
declaration or statement, the original three footer tokens and exact EOF. -/
theorem form_result (ready : Expressions.ValidText text → Reached f text form) :
    f.formResult budget text form = Single.formResult budget text form := by
  unfold Calls.formResult Single.formResult
  split
  · rename_i permitted
    have size : Expressions.ValidText text := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp permitted).1).1
    rw [Single.tokens]
    let entered : ScanResult := ⟨{initialState with position := Names.contextAfter text form.hasArguments}, false, false⟩
    have raw : Single.step budget text form (.helper .contextClauses) initialScan = entered :=
      congrArg (Single.update initialScan) (Single.context budget text form)
    have actual : f.step budget text form (.helper .contextClauses) initialScan = entered :=
      (context_step f budget text form).trans raw
    change f.suffix budget text form _ (f.step budget text form (.helper .contextClauses) initialScan) =
      Single.suffix budget text form _ (Single.step budget text form (.helper .contextClauses) initialScan)
    rw [actual, raw]
    exact fixed_prefix f budget text form Single.headerWords (Single.afterHeader form) entered
      (header_suffix f budget text form (ready size))
  · rfl

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.SingleForm
