module

public import Silver.ScalarInitializerLocalRoutineAgreement
public import Silver.ScalarInitializerMainDeclarationPath

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Compose Predicate Occurrence Occurrence.Mixed MainWalk

namespace MainWalk

private theorem sameChoice {α} {result : Option (MainDispatch.Choice α)} {a b}
    (first : result = some a) (second : result = some b) : a = b :=
  Option.some.inj (first.symm.trans second)

/-- At a physical cursor the dispatcher fixes the object, type or callable.
The original parenthesis test separates an expression function from an
ordinary function even though the native dispatcher uses one function arm. -/
theorem Step.agree_of_bodies {p s middle next row other checks inventory}
    (bodies : Ordinary.LocalBodyAgreement p.file)
    (one : Step p s middle row checks) (two : Step p s next other inventory) :
    middle = next ∧ row = other ∧ checks = inventory := by
  cases one with
  | object _ first =>
    cases two with
    | object _ second =>
      cases MainDispatch.Choice.object.inj (sameChoice first second)
      exact ⟨rfl, rfl, rfl⟩
    | typeDecl second | ordinary _ _ second _ _ | procedure _ _ second _ _ | expression _ second =>
      cases sameChoice first second
  | typeDecl first =>
    cases two with
    | typeDecl second =>
      obtain ⟨rfl, rfl⟩ := MainDispatch.Choice.typeDecl.inj (sameChoice first second)
      exact ⟨rfl, rfl, rfl⟩
    | object _ second | ordinary _ _ second _ _ | procedure _ _ second _ _ | expression _ second =>
      cases sameChoice first second
  | ordinary d unit first original seen =>
    cases two with
    | ordinary e otherUnit second source observed =>
      cases MainDispatch.Choice.function.inj (sameChoice first second)
      cases Ordinary.LocalAt.agree_of_bodies bodies unit otherUnit original source seen observed
      exact ⟨rfl, rfl, rfl⟩
    | expression parsed _ =>
      exact False.elim (parsed.opened (by simpa only [unit] using seen.ordinary))
    | object _ second | typeDecl second | procedure _ _ second _ _ =>
      cases sameChoice first second
  | procedure d unit first original seen =>
    cases two with
    | procedure e otherUnit second source observed =>
      cases MainDispatch.Choice.procedure.inj (sameChoice first second)
      cases Ordinary.ProcedureAt.agree_of_bodies bodies unit otherUnit original source
      cases congrArg Ordinary.ProcedureReadings.result (seen.symm.trans observed)
      exact ⟨rfl, rfl, rfl⟩
    | object _ second | typeDecl second | ordinary _ _ second _ _ | expression _ second =>
      cases sameChoice first second
  | expression parsed first =>
    cases two with
    | expression source second =>
      cases MainDispatch.Choice.function.inj (sameChoice first second)
      cases Option.some.inj (parsed.read.symm.trans source.read)
      exact ⟨rfl, rfl, rfl⟩
    | ordinary _ unit _ _ seen =>
      exact False.elim (parsed.opened (by simpa only [unit] using seen.ordinary))
    | object _ second | typeDecl second | procedure _ _ second _ _ =>
      cases sameChoice first second

theorem Walk.agree_of_bodies {p observed s final rows checks other last out}
    (bodies : Ordinary.LocalBodyAgreement p.file)
    (one : Walk p observed s final rows checks) (two : Walk p observed s other last out) :
    final = other ∧ rows = last ∧ checks = out := by
  induction one generalizing other last out with
  | done _ _ ended =>
    cases two with
    | done => exact ⟨rfl, rfl, rfl⟩
    | next _ more _ _ _ => contradiction
  | next _ more _ head _ ih =>
    cases two with
    | done _ _ ended => contradiction
    | next _ _ _ first tail =>
      obtain ⟨rfl, rfl, rfl⟩ := head.agree_of_bodies bodies first
      obtain ⟨rfl, rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl, rfl⟩

end MainWalk

namespace MainPhysical

theorem DeclarationPath.agree_of_bodies {file schema globals bits info header arguments option final rows checks opt cursor rest other}
    (bodies : Ordinary.LocalBodyAgreement file)
    (one : DeclarationPath file schema globals bits info header arguments option final rows checks)
    (two : DeclarationPath file schema globals bits info header arguments opt cursor rest other) :
    option = opt ∧ final = cursor ∧ rows = rest ∧ checks = other := by
  cases one with
  | direct scan =>
    cases two with
    | direct source => exact ⟨rfl, scan.path.agree_of_bodies bodies source.path⟩
  | argument read scan =>
    cases two with
    | argument parsed source =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans parsed))
      obtain ⟨rfl, rfl, rfl⟩ := scan.path.agree_of_bodies bodies source.path
      exact ⟨rfl, rfl, rfl, rfl⟩

theorem SelectedDeclarations.agree_of_bodies {file schema globals bits info header arguments option final rows checks opt cursor rest other}
    (bodies : Ordinary.LocalBodyAgreement file)
    (one : SelectedDeclarations file schema globals bits info header arguments option final rows checks)
    (two : SelectedDeclarations file schema globals bits info header arguments opt cursor rest other) :
    option = opt ∧ final = cursor ∧ rows = rest ∧ checks = other :=
  one.path.agree_of_bodies bodies two.path

end MainPhysical
end Silver.ScalarFunctions.Initializers
