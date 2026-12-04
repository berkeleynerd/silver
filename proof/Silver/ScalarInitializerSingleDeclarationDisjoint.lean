module

public import Silver.ScalarInitializerSingleArgumentObjects
public import Silver.ScalarInitializerSingleRoute

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Compose Predicate Occurrence MainWalk

private theorem acquisition_noTypes {text s} (source : Acquisition text s) (bounded : s.position ≤ text.length + 1)
    (arguments : Bool) : readMainType text arguments s = none := by
  have noArray := source.noKeyword bounded "type" (by decide) (by decide)
  have noSubtype := source.noKeyword bounded "subtype" (by decide) (by decide)
  have array : arrayTypeDeclarationAt text s arguments = invalidState := by
    rw [arrayTypeDeclarationAt_equation]
    apply ite_eq_left
    left
    change fixedAfter text (fixedAfter text (fixedAfter text
      (nameAfter text (skipAt text (fixedAfter text s.position "type" true))) "is" true) "array" true) "(" false = 0
    rw [noArray]
    rfl
  have subtype : subtypeDeclarationAt text s arguments = invalidState := by
    unfold subtypeDeclarationAt
    apply ite_eq_left
    have name : (subtypeDeclarationParts text s).first = 0 := by simp only [subtypeDeclarationParts, noSubtype, skipAt, ↓reduceIte]
    have rejected : newNameAllowed text s (subtypeDeclarationParts text s).first (subtypeDeclarationParts text s).after arguments = false := by
      simp only [name, newNameAllowed, ne_eq, not_true_eq_false, false_and, decide_false, Bool.false_and]
    simp only [rejected, Bool.not_false, Bool.true_or]
  simp only [readMainType, array, subtype, invalidState, ne_eq, not_true_eq_false, ↓reduceIte]

private theorem acquisition_noStep {p : MainWalk.Program} {s next row checks} (source : Acquisition p.file.prefixBytes s.parser)
    (bounded : s.parser.position ≤ p.file.prefixBytes.length + 1) (names : s.parser.names = [])
    (subtypes : s.parser.subtypeNames.items = []) (arrays : s.parser.arrayNames.types = [])
    (advanced : Step p s next row checks) : False := by
  have excludeFunction {next} (choice : p.choose s = some (.function next)) : False := by
    obtain ⟨same, positive⟩ := MainDispatch.choose_source choice
    have denied : functionHeaderRejected p.file.prefixBytes s.parser p.arguments :=
      Or.inl (source.noKeyword bounded "function" (by decide) (by decide))
    rw [same, Mixed.FunctionBodyNative.declaration_at, ite_eq_left denied] at positive
    exact positive rfl
  have excludeProcedure {next} (choice : p.choose s = some (.procedure next)) : False := by
    obtain ⟨same, positive⟩ := MainDispatch.choose_source choice
    have denied : procedureHeaderRejected p.file.prefixBytes s.parser p.arguments :=
      Or.inl (source.noKeyword bounded "procedure" (by decide) (by decide))
    rw [same, Mixed.ProcedureBodyNative.declaration_at, ite_eq_left denied] at positive
    exact positive rfl
  cases advanced with
  | object object _ => exact source.noObject names subtypes arrays object
  | typeDecl selected =>
    have parsed := MainDispatch.choose_source selected
    change readMainType p.file.prefixBytes p.arguments s.parser = some _ at parsed
    rw [acquisition_noTypes source bounded] at parsed
    contradiction
  | ordinary _ _ selected _ _ | expression _ selected => exact excludeFunction selected
  | procedure _ _ selected _ _ => exact excludeProcedure selected

/-- Both enabled contexts terminate at the same original header. The next
token either starts the acquisition or belongs to an ordinary declaration. -/
private theorem contextReturned {budget text form} (accepted : (formResult budget text form).state.position ≠ 0) :
    Names.contextAfter text form.hasArguments = (Names.readContext text).after := by
  have route := (acceptedForm accepted).2.2.2
  have positive := route ▸ accepted
  rw [tokens] at positive
  have first := origin ((consume positive) ▸ positive)
  have entered := congrArg (update initialScan) (context budget text form)
  change (update initialScan (parserStep budget text form .contextClauses initialState)).state.position ≠ 0 at first
  rw [entered] at first
  change Names.contextAfter text form.hasArguments ≠ 0 at first
  unfold Names.contextAfter at first ⊢
  dsimp only at first ⊢
  split at first
  · rename_i ok
    exact ite_eq_left ok
  · exact False.elim (first rfl)

private theorem acquisition_noWalk {p : MainWalk.Program} {s final rows checks observed}
    (path : Walk p observed s final rows checks) (source : Acquisition p.file.prefixBytes s.parser)
    (bounded : s.parser.position ≤ p.file.prefixBytes.length + 1) (names : s.parser.names = [])
    (subtypes : s.parser.subtypeNames.items = []) (arrays : s.parser.arrayNames.types = []) : False := by
  cases path with
  | done _ _ stop => exact stop (source.noKeyword bounded "begin" (by decide) (by decide))
  | next _ _ _ step _ => exact acquisition_noStep source bounded names subtypes arrays step

private theorem directPath {file schema globals bits library s option final rows checks}
    (path : DeclarationPath file schema globals bits library s false option final rows checks)
    (source : Acquisition file.prefixBytes s.parser) (bounded : s.parser.position ≤ file.prefixBytes.length + 1)
    (names : s.parser.names = []) (subtypes : s.parser.subtypeNames.items = []) (arrays : s.parser.arrayNames.types = []) : False := by
  cases path with
  | direct scanned => exact acquisition_noWalk scanned.path source bounded names subtypes arrays

private theorem chosenAcquisition {text state option} (choice : ChosenArgument text state true option) : Acquisition text state := by
  cases option with
  | none => exact False.elim choice
  | some fallback =>
    obtain ⟨cursor, read⟩ := choice
    exact acquisition_source (readArgument_iff.mp read)

attribute [local irreducible] singleHeader formResult

theorem acceptedFormsDisjoint {budget text} (direct : (formResult budget text .direct).state.position ≠ 0)
    (argument : (formResult budget text .argument).state.position ≠ 0) : False := by
  have valid := (acceptedForm direct).1
  have header : singleHeader text false = singleHeader text true := by
    have contexts : Names.contextAfter text false = Names.contextAfter text true :=
      (contextReturned (form := .direct) direct).trans (contextReturned (form := .argument) argument).symm
    unfold singleHeader
    rw [contexts]
  obtain ⟨_, _, _, _, arg⟩ := selectSingleDeclarations valid .argument (readEntry argument).1
  obtain ⟨_, _, _, _, plain⟩ := selectSingleDeclarations valid .direct (readEntry direct).1
  have acquisition : Acquisition text (singleStart (singleHeader text true) 1).parser := chosenAcquisition arg.path.chosen
  rw [← header] at acquisition
  exact directPath plain.path acquisition (singleHeader_bound text false) rfl rfl rfl

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
