module

public import Silver.ProcedureEffectSummary
public import Silver.PathBounds
public import Silver.ScalarProcedureTypes

@[expose] public section

namespace Silver.ScalarProcedures
open ScalarFunctions (Value ArgumentsFit)

/-- The input selected by Main is immutable throughout a nested call. A
procedure begins its own event trace even when its caller already rejected. -/
structure World where
  input : Source
  valid : Bool

def World.Fits (world : World) : Prop :=
  (PathFacts.Context.initial maxSourceLength).Allows world.valid world.input.length false

def World.static : World := ⟨[], true⟩

theorem World.static_fits : World.static.Fits := PathFacts.Context.initial_valid (Nat.zero_le _) false

theorem World.fits_of_path {world : World} {path : PathFacts.Context} {rejected : Bool}
    (bounded : path.Bounded) (allowed : path.Allows world.valid world.input.length rejected) : world.Fits := by
  cases world with
  | mk input valid =>
    cases valid with
    | true => exact PathFacts.Context.initial_valid (PathFacts.Context.input_bound bounded allowed) false
    | false =>
      change path.Allows false input.length rejected at allowed
      change (PathFacts.Context.initial maxSourceLength).Allows false input.length false
      rw [allowed.1]
      exact PathFacts.Context.initial_invalid _ _

/-- Formal copy-back values and the exact ordered observable events come from
one invocation. An empty formal tuple is a successful result in its own right. -/
structure Return where
  outputs : List Value
  events : List Sequence.Effect

def Return.empty : Return := ⟨[], []⟩

def Return.Fits (result : Return) (outputs : List ScalarFunctions.ScalarType)
    (summary : ProcedureEffects.Summary) (world : World) : Prop :=
  ArgumentsFit outputs result.outputs ∧
    (∀ event ∈ result.events, event.Valid) ∧ summary.Describes world.valid result.events

end Silver.ScalarProcedures
