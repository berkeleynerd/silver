module

public import Silver.ApplicationPackageDeclarationsTransfers

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification.DeclarationNative
open ApplicationNative ApplicationPackageDeclarations.Control

def terminalValue (returned exited : Locals → α) : Transfer → Option α
  | .returned store => some (returned store)
  | .exited store => some (exited store)
  | .next _ => none

/-- A finite native loop returns the predicted value when each continuing
step strictly decreases the source measure and preserves the prediction.
The two terminal transfers can have different continuations. -/
theorem measured_loop {step : Locals → Transfer} (rank : Locals → Nat)
    (predict returned exited : Locals → α)
    (one : ∀ store, match step store with
      | .next next => rank next < rank store ∧ predict next = predict store
      | .returned last => returned last = predict store
      | .exited last => exited last = predict store)
    (store : Locals) (wanted : α) :
    (∃ transfer, LoopExec step store transfer ∧ terminalValue returned exited transfer = some wanted) ↔
      wanted = predict store := by
  constructor
  · rintro ⟨last, run, observed⟩
    induction run with
    | @returned before after eqn | @exited before after eqn =>
      have property := one before
      rw [eqn] at property
      exact (Option.some.inj observed).symm.trans property
    | @next before after _ eqn _ ih =>
      have property := one before
      rw [eqn] at property
      exact (ih observed).trans property.2
  · rintro rfl
    have property := one store
    cases eqn : step store with
    | returned last =>
      rw [eqn] at property
      exact ⟨.returned last, .returned eqn, congrArg some property⟩
    | exited last =>
      rw [eqn] at property
      exact ⟨.exited last, .exited eqn, congrArg some property⟩
    | next next =>
      rw [eqn] at property
      obtain ⟨terminal, run, observed⟩ :=
        (measured_loop rank predict returned exited one next (predict store)).mpr property.2.symm
      exact ⟨terminal, .next eqn run, observed⟩
termination_by rank store
decreasing_by
  have lower := one store
  rw [‹step store = .next next›] at lower
  exact lower.1

end Silver.Packages.ProtectedObjects.Specification.DeclarationNative
