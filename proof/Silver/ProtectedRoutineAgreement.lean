module

public import Silver.ProtectedActionInventory
public import Silver.ProtectedOrdinaryInventory
public import Silver.ScalarControlPackageInstallationAgreement

@[expose] public section

namespace Silver.Packages.ProtectedObjects
open Compose Predicate Packages PackageBindings ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageInitializers ApplicationPackageFrameLayout
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open ScalarFunctions.Initializers

namespace OrdinarySource

theorem PreludeSource.unique {a b file c h locals ready text last seeds p schema}
    (one : PreludeSource a file c h locals ready text last seeds p schema)
    (two : PreludeSource b file c h locals ready text last seeds p schema) : a = b := by
  have decls := (one.declarations.unique two.declarations).1
  obtain ⟨rows, _, firstRows, first, _, _⟩ := one.outputs
  obtain ⟨other, _, secondRows, second, _, _⟩ := two.outputs
  have outs := firstRows.trans ((congrArg (List.map OrdinaryOutputs.Row.original)
    (first.unique second).1).trans secondRows.symm)
  cases a
  cases b
  cases decls
  cases outs
  rfl

theorem FullTerminalAt.unique {file h s static env scan arm value other}
    (one : FullTerminalAt file h s static env scan arm value)
    (two : FullTerminalAt file h s static env scan arm other) : value = other := by
  cases one with
  | function kind body =>
    cases two with
    | function _ another => exact congrArg some (Option.some.inj (body.source.symm.trans another.source))
    | procedure another => cases kind.symm.trans another
  | procedure kind =>
    cases two with
    | function another => cases kind.symm.trans another
    | procedure => rfl

end OrdinarySource

namespace ActionRuntime

theorem Installation.Original.unique {i j file calls declarations row text last seeds env}
    (one : Installation.Original i file calls declarations row text last seeds env)
    (two : Installation.Original j file calls declarations row text last seeds env) : i = j := by
  have locals := Option.some.inj (one.localsRead.symm.trans two.localsRead)
  have outputs := one.outputsRead
  rw [locals] at outputs
  have ready := Option.some.inj (outputs.symm.trans two.outputsRead)
  have result := one.returned
  rw [ready] at result
  have returned := Option.some.inj (result.symm.trans two.returned)
  have closing := one.closing
  rw [returned] at closing
  have arm := Option.some.inj (closing.symm.trans two.closing)
  rcases i with ⟨l, r, a, b, ⟨init, code, value⟩⟩
  rcases j with ⟨l', r', a', b', ⟨init', code', value'⟩⟩
  cases locals
  cases ready
  cases returned
  cases arm
  cases one.source.block.unique two.source.block
  cases one.prelude.unique two.prelude
  cases one.source.terminal.unique two.source.terminal
  rfl

/-- Every independent action inventory consumes the same original rows and
therefore installs the same prefix, dispatch library and complete check list. -/
theorem Inventory.agree {file calls declarations text last seeds p library rows p₁ l₁ checks₁ p₂ l₂ checks₂}
    (one : Inventory file calls declarations text last seeds p library rows p₁ l₁ checks₁)
    (two : Inventory file calls declarations text last seeds p library rows p₂ l₂ checks₂) :
    p₁ = p₂ ∧ l₁ = l₂ ∧ checks₁ = checks₂ := by
  induction one generalizing p₂ l₂ checks₂ with
  | nil => cases two; exact ⟨rfl, rfl, rfl⟩
  | cons i source _ checked _ ih =>
    cases two with
    | cons j other _ checked' later =>
      cases source.unique other
      cases Option.some.inj (checked.symm.trans checked')
      obtain ⟨pEq, libraryEq, rfl⟩ := ih later
      exact ⟨pEq, libraryEq, rfl⟩

end ActionRuntime

namespace OrdinaryRuntime

theorem Installation.Original.unique {i j w file calls declarations globals info text last seeds env out}
    (one : Installation.Original i w file calls declarations globals info text last seeds env out)
    (two : Installation.Original j w file calls declarations globals info text last seeds env out) : i = j := by
  have locals := Option.some.inj (one.localsRead.symm.trans two.localsRead)
  have outputs := one.outputsRead
  rw [locals] at outputs
  have ready := Option.some.inj (outputs.symm.trans two.outputsRead)
  have result := one.returned
  rw [ready] at result
  have returned := Option.some.inj (result.symm.trans two.returned)
  have closing := one.closing
  rw [returned] at closing
  have arm := Option.some.inj (closing.symm.trans two.closing)
  rcases i with ⟨l, r, a, b, ⟨init, code, value⟩⟩
  rcases j with ⟨l', r', a', b', ⟨init', code', value'⟩⟩
  cases locals
  cases ready
  cases returned
  cases arm
  cases one.source.original.unique two.source.original
  cases one.prelude.unique two.prelude
  cases one.source.returned.unique two.source.returned
  rfl

theorem RowInventory.agree {w file calls declarations text last seeds row p library p₁ l₁ checks₁ p₂ l₂ checks₂}
    (one : RowInventory w file calls declarations text last seeds row p library p₁ l₁ checks₁)
    (two : RowInventory w file calls declarations text last seeds row p library p₂ l₂ checks₂) :
    p₁ = p₂ ∧ l₁ = l₂ ∧ checks₁ = checks₂ := by
  have first := one.checksSource
  have second := two.checksSource
  dsimp only at first second
  by_cases chosen : selected file.prefixBytes (packageHeader file.prefixBytes row.before.globals row.before.info)
  · rw [ite_eq_left chosen] at first second
    obtain ⟨_, _, body, _, _, parsed, _, _, p₁eq, l₁eq, checks₁eq⟩ := first
    obtain ⟨_, _, other, _, _, read, _, _, p₂eq, l₂eq, checks₂eq⟩ := second
    cases Option.some.inj (parsed.symm.trans read)
    exact ⟨p₁eq.trans p₂eq.symm, l₁eq.trans l₂eq.symm, checks₁eq.trans checks₂eq.symm⟩
  · rw [ite_eq_right chosen] at first second
    obtain ⟨i, original, parsed, p₁eq, l₁eq⟩ := first
    obtain ⟨j, other, read, p₂eq, l₂eq⟩ := second
    cases original.unique other
    exact ⟨p₁eq.trans p₂eq.symm, l₁eq.trans l₂eq.symm, Option.some.inj (parsed.symm.trans read)⟩

theorem Inventory.agree {w file calls declarations text last seeds p library rows p₁ l₁ checks₁ p₂ l₂ checks₂}
    (one : Inventory w file calls declarations text last seeds p library rows p₁ l₁ checks₁)
    (two : Inventory w file calls declarations text last seeds p library rows p₂ l₂ checks₂) :
    p₁ = p₂ ∧ l₁ = l₂ ∧ checks₁ = checks₂ := by
  induction one generalizing p₂ l₂ checks₂ with
  | nil => cases two; exact ⟨rfl, rfl, rfl⟩
  | cons first _ ih =>
    cases two with
    | cons second tail =>
      obtain ⟨rfl, rfl, rfl⟩ := first.agree second
      obtain ⟨pEq, libraryEq, rfl⟩ := ih tail
      exact ⟨pEq, libraryEq, rfl⟩

end OrdinaryRuntime
end Silver.Packages.ProtectedObjects
