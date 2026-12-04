module

public import Silver.ScalarControlPackageInventory

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Compose Predicate Packages PackageBindings ApplicationPackages ApplicationPackageFrameLayout
open ApplicationPackageBodies ApplicationPackageDeclarations ApplicationPackageInitializers
open ExpressionFunctions ExpressionFunctions.PackageNative Initializers ControlBlocks

/-- The return is selected by the exact function operand reader. A procedure
does not parse a result expression. This conclusion uses the body exit cursor. -/
theorem TerminalAt.unique {file h s static env scan first second a b value other}
    (one : TerminalAt file h s static env scan first a value)
    (two : TerminalAt file h s static env scan second b other) : value = other := by
  cases one with
  | function kind body =>
    cases two with
    | function _ other =>
      exact congrArg some (Option.some.inj (body.original.returned.symm.trans other.original.returned))
    | procedure another => cases kind.symm.trans another
  | procedure kind =>
    cases two with
    | function another => cases kind.symm.trans another
    | procedure => rfl

theorem Installation.Original.stages {i j file c globals info text last seeds env out}
    (one : Installation.Original i file c globals info text last seeds env out)
    (two : Installation.Original j file c globals info text last seeds env out) :
    i.locals = j.locals ∧ i.ready = j.ready ∧ i.returned = j.returned ∧ i.arm = j.arm := by
  have locals := Option.some.inj (one.localsRead.symm.trans two.localsRead)
  have outputs := one.outputsRead
  rw [locals] at outputs
  have ready := Option.some.inj (outputs.symm.trans two.outputsRead)
  have result := one.returned
  rw [ready] at result
  have returned := Option.some.inj (result.symm.trans two.returned)
  have closing := one.closing
  rw [returned] at closing
  exact ⟨locals, ready, returned, Option.some.inj (closing.symm.trans two.closing)⟩

/-- Once the canonical body reader identifies the statements, the initializer
walk, output assignments, return operand and installed row all agree. -/
theorem Installation.Original.equal_of_statements {i j file c globals info text last seeds env out}
    (one : Installation.Original i file c globals info text last seeds env out)
    (two : Installation.Original j file c globals info text last seeds env out)
    (statements : i.code.statements = j.code.statements) : i = j := by
  obtain ⟨locals, ready, returned, arm⟩ := one.stages two
  rcases i with ⟨l, r, a, b, ⟨init, code, value⟩⟩
  rcases j with ⟨l', r', a', b', ⟨init', code', value'⟩⟩
  cases locals
  cases ready
  cases returned
  cases arm
  cases statements
  cases (one.prelude.unique two.prelude)
  cases (one.source.returned.unique two.source.returned)
  rfl

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
