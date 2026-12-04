module

public import Silver.PredicateBodyPrimitives
public import Silver.ProcedureEffectSummary
public import Silver.SourceDeclarations

@[expose] public section

namespace Silver.ProcedureEffects.CallTransfer
open Predicate SourceBridge

/-- The four runtime-effect assignments in Procedure_Call share the selected
signature. Writable actuals may have changed the scalar bounds in Result. -/
inductive Assignment | calledUses | outputOnInvalid | invalidRejected | output

def Assignment.eval (op : Assignment) (incoming : PathFacts.Context)
    (effects : ProcedureBindings.EffectSummary) (state : BodyScan) : BodyScan :=
  match op with
  | .calledUses => {state with calledUses := state.calledUses.union effects.transitiveUses}
  | .outputOnInvalid =>
    {state with outputOnInvalid := state.outputOnInvalid || (ofMetadata effects).outputAt incoming}
  | .invalidRejected =>
    {state with facts := {state.facts with path := (ofMetadata effects).afterCall state.facts.path}}
  | .output => {state with output := state.output || effects.transitiveUses.mayOutput}

def Assignment.render : Assignment → List String
  | .calledUses => expectedTokens
      "Result.Called_Uses := Names.Union (Result.Called_Uses, Item.Effects.Transitive_Uses);"
  | .outputOnInvalid => expectedTokens
      "Result.Output_On_Invalid := Result.Output_On_Invalid or (Input.Facts.Path.Invalid_Reachable and Item.Effects.Output_On_Invalid);"
  | .invalidRejected => expectedTokens
      "Result.Facts.Path.Invalid_Rejected := Result.Facts.Path.Invalid_Rejected or Item.Effects.Rejects_Invalid;"
  | .output => expectedTokens
      "Result.Output := Result.Output or Names.May_Output (Item.Effects.Transitive_Uses);"

def assignments : List Assignment := [.calledUses, .outputOnInvalid, .invalidRejected, .output]

def apply (incoming : PathFacts.Context) (effects : ProcedureBindings.EffectSummary) (state : BodyScan) : BodyScan :=
  assignments.foldl (fun result op => op.eval incoming effects result) state

def rendered : List String := assignments.flatMap Assignment.render

theorem fields (incoming : PathFacts.Context) (effects : ProcedureBindings.EffectSummary) (state : BodyScan) :
    apply incoming effects state =
      {state with calledUses := state.calledUses.union effects.transitiveUses
                  outputOnInvalid := state.outputOnInvalid || (ofMetadata effects).outputAt incoming
                  facts := {state.facts with path := (ofMetadata effects).afterCall state.facts.path}
                  output := state.output || effects.transitiveUses.mayOutput} := rfl

end Silver.ProcedureEffects.CallTransfer
