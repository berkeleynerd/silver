module

public import Silver.ComposeEvaluation
public import Silver.ScalarOutputTextLoop
public import Silver.SourceDeclarations

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.ArgumentSource
open Compose SourceBridge Occurrence.Mixed ScalarReadEffects

/-- Argument acquisition introduces a dynamic String binding and no scalar
function read effect. Add_Binding consumes its value fields, not the effect. -/
def value (following : Nat) : NativeText.Atom :=
  ⟨⟨following, 0, 0, 0, true, true, false, 0, 1, .singleton 1, ⟨0, maxSourceLength⟩⟩, noReads⟩

def read (text : Source) (state : ParserState) : ParserState :=
  let parts := argumentParts text state
  if !newNameAllowed text state parts.first parts.after true ||
      decide (parts.following = 0 ∨ state.names.length ≠ 0) then invalidState
  else {addBinding state parts.first parts.after (value parts.following).toValueResult false parts.following with
    dynamicFirst := parts.first, dynamicAfter := parts.after, directUses := state.directUses.set .argument true}

theorem read_eq (text : Source) (state : ParserState) : read text state = argumentAt text state := rfl

theorem value_reads (following : Nat) : (value following).reads = noReads := rfl

/-- The typed argument body renders both the value's empty scalar read effect
and the parser state's acquisition of the argument operation. -/
def bodyTokens : List String := Expressions.argumentBody.render

def header : List String := expectedTokens "(Text : String; State : Parser_State) return Parser_State"

def specification : List String := header ++ expectedTokens
  "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_State (Text, State), Post => Valid_State (Text, Argument_At'Result)"

structure Checked (tokens : List String) : Prop where
  declaration : functionHeader "argument_at" ";" tokens = some specification
  implementation : functionHeader "argument_at" "is" tokens = some header
  body : Source.expressionBody "argument_at" tokens = some bodyTokens

end Silver.ScalarFunctions.Initializers.ArgumentSource
