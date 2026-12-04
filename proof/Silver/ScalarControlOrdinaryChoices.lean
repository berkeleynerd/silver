module

public import Silver.ScalarControlOrdinaryArms

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Predicate Compose Packages BodyNative ApplicationPackages ControlBlocks

/-- The decoded children are required only at the physically reached guard
and the Read_Body invocations that advanced beyond the enclosing statement.
The recursive alternative is constructed below from the actual source. -/
structure Children (file : OriginalFile) (calls : Calls) (scope : Scope)
    (static : Bodies) (layout : FrameLayout) (lengths : ConditionGrammar file.prefixBytes)
    (domain : ApplicationScan → Prop) (property : Block → Prop) : Prop where
  tested : ∀ before keyword, (keyword = "if" ∨ keyword = "elsif") → domain before →
    fixedAfter scope.text before.scan.position keyword true ≠ 0 →
    before.scan.position < (arm calls scope before keyword).positive.scan.position →
    before.scan.position < (arm calls scope before keyword).yes.scan.position →
    (arm calls scope before keyword).Original file scope static ∧
      BlockReading file scope static layout lengths property (arm calls scope before keyword).positive
        (arm calls scope before keyword).yes ∧ domain (arm calls scope before keyword).negative
  otherwise : ∀ before, domain before →
    before.scan.position < (token scope.text before (.word "else")).scan.position →
    (calls.read scope (token scope.text before (.word "else")) .endOnly).scan.position ≠ 0 →
    BlockReading file scope static layout lengths property (token scope.text before (.word "else"))
      (calls.read scope (token scope.text before (.word "else")) .endOnly)

theorem Alternatives.composed {file calls scope static layout lengths domain property before after}
    (source : Alternatives calls scope before after)
    (children : Children file calls scope static layout lengths domain property) (legal : domain before)
    (empty : property .empty) (choice : ∀ g y n, property y → property n → property (.conditional g y n .empty)) :
    ∃ start, branchState start = branchState before ∧ BlockReading file scope static layout lengths property start after := by
  induction source with
  | done => exact ⟨_, rfl, .mk ⟨.empty, .empty, empty⟩⟩
  | @otherwise before _ _ advanced accepted =>
    exact ⟨token scope.text before (.word "else"), rfl, children.otherwise before legal advanced accepted⟩
  | @elsif before _ found opening yes _ ih =>
    obtain ⟨guard, body, next⟩ := children.tested before "elsif" (.inr rfl) legal found opening yes
    obtain ⟨start, falsePath, rest⟩ := ih next
    exact ⟨before, rfl, Arm.composed guard rfl rfl body ⟨start, falsePath, rest⟩ rfl choice⟩

theorem conditional_composed {file calls scope static layout lengths domain property before}
    (children : Children file calls scope static layout lengths domain property) (legal : domain before)
    (empty : property .empty) (choice : ∀ g y n, property y → property n → property (.conditional g y n .empty))
    (alternatives : AlternativeLaws calls scope domain) (keyword : fixedAfter scope.text before.scan.position "if" true ≠ 0)
    (accepted : (conditional calls scope before).scan.position ≠ 0) :
    BlockReading file scope static layout lengths property before (conditional calls scope before) := by
  obtain ⟨opened, yes, negative, _, finished⟩ := conditional_accepted accepted
  obtain ⟨guard, body, validNo⟩ := children.tested before "if" (.inl rfl) legal keyword opened yes
  have original := alternatives.trace (arm calls scope before "if").negative validNo negative
  have no := original.composed children validNo empty choice
  rw [finished]
  exact Arm.composed guard rfl rfl body no rfl choice

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
