module

public import Silver.ProtectedControlComposition

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlBlocks.Full
open Predicate Packages ApplicationPackages

/-- Existing ordinary source compositions remain valid without changing
their source selector or their acquisition-preservation invariant. -/
theorem Composition.ofOrdinary {file ctx catalog bodies layout lengths before code after}
    (source : ControlBlocks.Composition file ctx catalog bodies layout lengths before code after) :
    Composition file ctx catalog bodies layout lengths before code after := by
  induction source with
  | empty => exact .empty
  | basic head _ tail => exact .basic head tail
  | procedure head _ tail => exact .procedure head tail
  | conditional guard incoming _ _ negative join effects _ yes no tail =>
    exact .conditional guard incoming yes no negative join effects tail
  | iteration operands checked analysis names readers entered _ exited effects _ inside tail =>
    exact .iteration operands checked analysis names readers entered inside exited effects tail

theorem Composition.append {file ctx catalog bodies layout lengths before first middle rest after}
    (head : Composition file ctx catalog bodies layout lengths before first middle)
    (tail : Composition file ctx catalog bodies layout lengths middle rest after) :
    Composition file ctx catalog bodies layout lengths before (first.append rest) after := by
  induction head with
  | empty => exact tail
  | basic step _ ih => exact .basic step (ih tail)
  | procedure step _ ih => exact .procedure step (ih tail)
  | getter step catalog same _ ih => exact .getter step catalog same (ih tail)
  | acquiring step catalog same addresses _ ih => exact .acquiring step catalog same addresses (ih tail)
  | conditional g e y n f j effects _ _ _ ih => exact .conditional g e y n f j effects (ih tail)
  | iteration o h a n r e b x effects _ _ ih => exact .iteration o h a n r e b x effects (ih tail)

/-- Lexical loop copies may change local addresses; all global cells and
hidden-state resets retain the caller's original identities. -/
theorem Composition.relayout {file ctx catalog bodies physical layout lengths before code after}
    (source : Composition file ctx catalog bodies physical lengths before code after)
    (agrees : physical.GlobalAgreement layout) :
    Composition file ctx catalog bodies layout lengths before code after := by
  induction source with
  | empty => exact .empty
  | basic head _ tail => exact .basic head tail
  | procedure head _ tail => exact .procedure (head.relayout agrees) tail
  | getter head catalog same _ tail => exact .getter head catalog same tail
  | acquiring head catalog same addresses _ tail =>
    exact .acquiring head catalog same
      ⟨fun slot => (addresses.integers slot).trans (agrees.integers slot),
       fun slot => (addresses.booleans slot).trans (agrees.booleans slot)⟩ tail
  | conditional guard incoming _ _ negative join effects _ yes no tail =>
    exact .conditional guard incoming yes no negative join effects tail
  | iteration operands checked analysis names readers entered _ exited effects _ inside tail =>
    exact .iteration operands checked analysis names readers entered inside exited effects tail

theorem Composition.silent {file ctx catalog bodies layout lengths before code after}
    (source : Composition file ctx catalog bodies layout lengths before code after)
    (pure : ctx.pure = true) (closed : ctx.hasArguments = false) (noEffects : ctx.procedureEffects = false)
    (scopes : code.LoopScopes ctx) : code.Silent := by
  induction source with
  | empty => trivial
  | basic head tail ih => exact ⟨head.silent pure closed noEffects, ih pure closed noEffects scopes⟩
  | procedure head tail ih => exact ih pure closed noEffects scopes
  | getter head catalog same tail ih => exact ⟨trivial, ih pure closed noEffects scopes⟩
  | acquiring head catalog same addresses tail ih => exact ih pure closed noEffects scopes
  | conditional _ _ _ _ _ _ _ _ ihYes ihNo ihTail =>
    exact ⟨ihYes pure closed noEffects scopes.1, ihNo pure closed noEffects scopes.2.1,
      ihTail pure closed noEffects scopes.2.2⟩
  | iteration _ _ _ _ _ _ _ _ _ _ ihBody ihTail =>
    obtain ⟨row, copied⟩ := scopes.1
    exact ⟨ihBody (by simpa only [copied] using pure) (by simpa only [copied] using closed)
      (by simpa only [copied] using noEffects) scopes.2.1,
      ihTail pure closed noEffects scopes.2.2⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlBlocks.Full
