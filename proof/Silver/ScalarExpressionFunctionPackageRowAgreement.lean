module

public import Silver.ScalarExpressionFunctionPackageRowChain
public import Silver.ScalarControlPackageInstallationAgreement
public import Silver.ApplicationPackageUnitHistoryUnique
public import Silver.ApplicationPackageSpecificationSyntaxUnique

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Predicate Packages Occurrence ApplicationPackageDeclarations ApplicationPackageBodies
open ApplicationPackageInitializers Mixed.ControlNative.PackageBody

/-- Apply the statement-level agreement at the one physical package file. -/
abbrev BodyAgreement (file : OriginalFile) : Prop :=
  ∀ {h ready static env after code other}, BlockAt file h ready static env after code →
    BlockAt file h ready static env after other → code = other

/-- Both readings unfold the same original scanner from the fixed post-output
cursor to the native body exit, with the same catalogue and operand readers. -/
theorem body_agreement (file : OriginalFile) : BodyAgreement file := by
  intro h ready static env after code other one two
  exact one.anchored.unique two.anchored

theorem RoutineRow.agree_of_bodies {s row p library p₁ l₁ checks₁ p₂ l₂ checks₂}
    (bodies : BodyAgreement s.file)
    (one : RoutineRow s row p library p₁ l₁ checks₁) (two : RoutineRow s row p library p₂ l₂ checks₂) :
    p₁ = p₂ ∧ l₁ = l₂ ∧ checks₁ = checks₂ := by
  have first := one.source
  have second := two.source
  dsimp only at first second
  by_cases selected : PackageNative.selected s.file.prefixBytes (packageHeader s.file.prefixBytes row.before.globals row.before.info)
  · rw [ite_eq_left selected] at first second
    obtain ⟨_, _, body, _, _, parsed, _, _, p₁eq, l₁eq, checks₁eq⟩ := first
    obtain ⟨_, _, other, _, _, read, _, _, p₂eq, l₂eq, checks₂eq⟩ := second
    cases Option.some.inj (parsed.symm.trans read)
    exact ⟨p₁eq.trans p₂eq.symm, l₁eq.trans l₂eq.symm, checks₁eq.trans checks₂eq.symm⟩
  · rw [ite_eq_right selected] at first second
    obtain ⟨i, original, parsed, p₁eq, l₁eq⟩ := first
    obtain ⟨j, other, read, p₂eq, l₂eq⟩ := second
    have block := original.source.original
    rw [(original.stages other).2.1] at block
    cases original.equal_of_statements other (bodies block other.source.original)
    exact ⟨p₁eq.trans p₂eq.symm, l₁eq.trans l₂eq.symm, Option.some.inj (parsed.symm.trans read)⟩

theorem RoutineChain.agree_of_bodies {s rows p library p₁ l₁ checks₁ p₂ l₂ checks₂}
    (bodies : BodyAgreement s.file)
    (one : RoutineChain s rows p library p₁ l₁ checks₁) (two : RoutineChain s rows p library p₂ l₂ checks₂) :
    p₁ = p₂ ∧ l₁ = l₂ ∧ checks₁ = checks₂ := by
  induction one generalizing p₂ l₂ checks₂ with
  | finished => cases two; exact ⟨rfl, rfl, rfl⟩
  | added first _ ih =>
    cases two with
    | added second tail =>
      obtain ⟨rfl, rfl, rfl⟩ := first.agree_of_bodies bodies second
      obtain ⟨pEq, libEq, rfl⟩ := ih tail
      exact ⟨pEq, libEq, rfl⟩

theorem UnitHistory.unique {reader expression routines sources specification result}
    (one two : UnitHistory reader expression routines sources specification result) : one = two := by
  rcases one with ⟨entry, objects, next, rows, began, _, declarations, completions⟩
  rcases two with ⟨entry', objects', next', rows', began', _, declarations', completions'⟩
  cases UnitStep.continued.inj (began.symm.trans began')
  obtain ⟨rfl, rfl⟩ := declarations.unique declarations'
  cases (completions.unique completions').1
  rfl

theorem UnitHistory.RoutineInventory.agree_of_bodies {reader expression routines sources specification result}
    {one two : UnitHistory reader expression routines sources specification result} {p₁ l₁ checks₁ p₂ l₂ checks₂}
    (bodies : BodyAgreement (.packed sources .packageBody))
    (first : one.RoutineInventory p₁ l₁ checks₁) (second : two.RoutineInventory p₂ l₂ checks₂) :
    p₁ = p₂ ∧ l₁ = l₂ ∧ checks₁ = checks₂ := by
  cases one.unique two
  rcases first with ⟨s, end₁, rows, started, specified, chain⟩
  rcases second with ⟨s', end₂, rows', started', specified', chain'⟩
  cases SpecificationStart.loop.inj (started.symm.trans started')
  obtain ⟨rfl, same⟩ := specified.unique specified'
  cases same
  exact chain.agree_of_bodies bodies chain'

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
