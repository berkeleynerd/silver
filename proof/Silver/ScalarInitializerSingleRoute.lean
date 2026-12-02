module

public import Silver.ScalarInitializerSingleShell

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Predicate Compose Occurrence Occurrence.Mixed MainWalk ApplicationPackages

def fixedTokens (items : List (String × Bool)) : List Predicate.Token :=
  items.map fun (spelling, word) => .helper (.fixed spelling word)

def fixedStep (text : Source) (scan : ScanResult) (item : String × Bool) : ScanResult :=
  let next := {scan.state with position := fixedAfter text scan.state.position item.1 item.2}
  ⟨next, scan.assigned || next.assignedInFunctions, scan.output⟩

def headerWords : List (String × Bool) :=
  [("procedure", true), ("main", true), ("is", true), ("pragma", true), ("spark_mode", true), ("(", false), ("on", true), (")", false), (";", false)]

def footerWords : List (String × Bool) := [("end", true), ("main", true), (";", false)]

def statementsTokens : List Predicate.Token := .statements :: fixedTokens footerWords
def declarationTokens : List Predicate.Token := .helper .declarations :: .helper (.word "begin") :: statementsTokens
def afterHeader (form : Predicate.Form) : List Predicate.Token :=
  if form.hasArguments then .helper .argumentDeclaration :: declarationTokens else declarationTokens

theorem tokens (form : Predicate.Form) :
    form.tokens = .helper .contextClauses :: fixedTokens headerWords ++ afterHeader form := by cases form <;> rfl

theorem consume {budget text form token rest scan}
    (accepted : (suffix budget text form (token :: rest) scan).state.position ≠ 0) :
    suffix budget text form (token :: rest) scan = suffix budget text form rest (step budget text form token scan) :=
  ite_eq_right (origin accepted)

attribute [local irreducible] parserStep suffix readStatements fixedAfter argumentAt Names.contextAfter

theorem fixedPrefix {budget text form rest scan} (items : List (String × Bool))
    (accepted : (suffix budget text form (fixedTokens items ++ rest) scan).state.position ≠ 0) :
    suffix budget text form (fixedTokens items ++ rest) scan =
      suffix budget text form rest (items.foldl (fixedStep text) scan) := by
  induction items generalizing scan with
  | nil => rfl
  | cons item items ih =>
    obtain ⟨spelling, word⟩ := item
    have present := origin accepted
    change (suffix budget text form (.helper (.fixed spelling word) :: (fixedTokens items ++ rest)) scan).state.position ≠ 0 at accepted
    have first := consume accepted
    have advance : step budget text form (.helper (.fixed spelling word)) scan = fixedStep text scan (spelling, word) := by
      exact congrArg (update scan) (fixed budget text form spelling word scan.state present)
    rw [advance] at first
    exact first.trans (ih (first ▸ accepted))

def headerScan (text : Source) (form : Predicate.Form) : ScanResult :=
  ⟨(singleStart (singleHeader text form.hasArguments) 1).parser, false, false⟩

private theorem headerFinish (text : Source) (form : Predicate.Form) :
    let s : ScanResult := ⟨{initialState with position := Names.contextAfter text form.hasArguments}, false, false⟩
    headerWords.foldl (fixedStep text) s = headerScan text form := rfl

theorem readHeader {budget text form}
    (accepted : (suffix budget text form form.tokens initialScan).state.position ≠ 0) :
    suffix budget text form form.tokens initialScan = suffix budget text form (afterHeader form) (headerScan text form) := by
  rw [tokens] at accepted ⊢
  have first := consume accepted
  let s : ScanResult := ⟨{initialState with position := Names.contextAfter text form.hasArguments}, false, false⟩
  have advance : step budget text form (.helper .contextClauses) initialScan = s := by
    exact congrArg (update initialScan) (context budget text form)
  rw [advance] at first
  exact first.trans ((fixedPrefix headerWords (first ▸ accepted)).trans (congrArg (suffix budget text form (afterHeader form)) (headerFinish text form)))

def chosenScan (text : Source) (form : Predicate.Form) : ScanResult :=
  let h := headerScan text form
  if form.hasArguments then
    let arg := argumentAt text h.state
    ⟨arg, h.assigned || arg.assignedInFunctions, h.output⟩
  else h

theorem readChoice {budget text form}
    (accepted : (suffix budget text form (afterHeader form) (headerScan text form)).state.position ≠ 0) :
    suffix budget text form (afterHeader form) (headerScan text form) =
      suffix budget text form declarationTokens (chosenScan text form) := by
  cases form with
  | direct => rfl
  | argument =>
    let h := headerScan text .argument
    have first := consume (show (suffix budget text .argument (.helper .argumentDeclaration :: declarationTokens) h).state.position ≠ 0 from accepted)
    have advance : step budget text .argument (.helper .argumentDeclaration) h = chosenScan text .argument := by
      exact congrArg (update h) (argument budget text .argument h.state (origin accepted))
    exact first.trans (congrArg (suffix budget text .argument declarationTokens) advance)

theorem chosenState (text : Source) (form : Predicate.Form) :
    (chosenScan text form).state = (if form.hasArguments then argumentAt text (headerScan text form).state else (headerScan text form).state) := by
  cases form <;> rfl

theorem chosenOutput (text : Source) (form : Predicate.Form) : (chosenScan text form).output = false := by cases form <;> rfl

attribute [local irreducible] readDeclarations fromHeader

theorem chosenDeclarations (text : Source) (form : Predicate.Form) (present : (chosenScan text form).state.position ≠ 0) :
    declared text (chosenScan text form).state form.hasArguments = (singleDeclarations text form).control := by
  let h := Cursor.state (singleStart (singleHeader text form.hasArguments) 1)
  have entered : (if form.hasArguments then argumentAt (OriginalFile.single text).prefixBytes h.control else h.control).position ≠ 0 :=
    chosenState text form ▸ present
  have scan := fromHeader_readDeclarations (.single text) {} h form.hasArguments entered
  unfold declared
  rw [chosenState]
  exact (congrArg (fun result : State => result.control) scan).symm

def declaredScan (text : Source) (form : Predicate.Form) (read : State) : ScanResult :=
  ⟨read.control, (chosenScan text form).assigned || read.control.assignedInFunctions, false⟩

noncomputable def start (text : Source) (form : Predicate.Form) : ScanResult :=
  let read := singleDeclarations text form
  bodyEntry (.single text) read ((chosenScan text form).assigned || read.control.assignedInFunctions) false

attribute [local irreducible] singleDeclarations headerScan chosenScan

theorem readEntry {budget text form} (accepted : (formResult budget text form).state.position ≠ 0) :
    (singleDeclarations text form).control.position ≠ 0 ∧
      formResult budget text form = suffix budget text form statementsTokens (start text form) := by
  have shell := (acceptedForm accepted).2.2.2
  have head := readHeader (shell ▸ accepted)
  have chosen := readChoice ((shell.trans head) ▸ accepted)
  let s := chosenScan text form
  let read := singleDeclarations text form
  have declOk : (suffix budget text form declarationTokens s).state.position ≠ 0 := (shell.trans (head.trans chosen)) ▸ accepted
  have sm := origin declOk
  have first := consume (show (suffix budget text form (.helper .declarations :: .helper (.word "begin") :: statementsTokens) s).state.position ≠ 0 from declOk)
  have noOutput : s.output = false := chosenOutput text form
  have installed : step budget text form (.helper .declarations) s = declaredScan text form read := by
    have native := (declarations budget text form s.state sm).trans (chosenDeclarations text form sm)
    change update s _ = _
    rw [native]
    change (⟨read.control, s.assigned || read.control.assignedInFunctions, s.output⟩ : ScanResult) = _
    rw [noOutput]
    rfl
  rw [installed] at first
  have tailOk := first ▸ declOk
  have present : read.control.position ≠ 0 := origin tailOk
  have second := consume tailOk
  have beginStep : step budget text form (.helper (.word "begin")) (declaredScan text form read) = start text form := by
    change update (declaredScan text form read) (parserStep budget text form (.fixed "begin" true) (declaredScan text form read).state) = _
    rw [fixed budget text form "begin" true (declaredScan text form read).state present]
    change (⟨_, ((chosenScan text form).assigned || read.control.assignedInFunctions) || read.control.assignedInFunctions, false⟩ : ScanResult) = _
    simp only [Bool.or_assoc, Bool.or_self]
    rfl
  rw [beginStep] at second
  exact ⟨present, shell.trans (head.trans (chosen.trans (first.trans second)))⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
