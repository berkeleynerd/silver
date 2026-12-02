module

public import Silver.ScalarInitializerSourceScalar
public import Silver.SourceDeclarations

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.ContextSource
open Silver.SourceBridge

def header := expectedTokens "(State : Parser_State; First, After : Literal_Position) return Body_Context"

def base := expectedTokens "Context_Of ((State, False, False))"

def mask (position : String) := expectedTokens "(if First > 0 and then After > First then" ++ [position] ++ expectedTokens "else 0)"

def body := ["("] ++ base ++ expectedTokens "with delta Scalar_Names => State.Scalar_Names, Elaborating => True, Mask_First =>" ++
  mask "first" ++ expectedTokens ", Mask_After =>" ++ mask "after" ++ [")"]

structure Checked (tokens : List String) : Prop where
  declaration : functionHeader "initialization_context" ";" tokens = some (header ++ expectedTokens "with Global => null")
  implementation : functionHeader "initialization_context" "is" tokens = some header
  expression : Source.expressionBody "initialization_context" tokens = some body

def read (context : Predicate.ScanResult → Predicate.ParseContext) (state : Compose.ParserState) (first after : Nat) : Predicate.ParseContext :=
  {context ⟨state, false, false⟩ with
    scalarNames := state.scalarNames
    elaborating := true
    maskFirst := if 0 < first ∧ first < after then first else 0
    maskAfter := if 0 < first ∧ first < after then after else 0}

/-- Both mask endpoints are normalized from the same inputs. All fields
outside this delta are precisely the fields of Context_Of on the incoming
parser state, including when either endpoint is zero or reversed. -/
theorem Checked.interpret {tokens} (checked : Checked tokens) (context : Predicate.ScanResult → Predicate.ParseContext)
    (state : Compose.ParserState) (first after : Nat) (baseCall : context ⟨state, false, false⟩ = Predicate.contextOf ⟨state, false, false⟩) :
    Source.expressionBody "initialization_context" tokens = some body ∧
    read context state first after = initializationContext state first after := by
  refine ⟨checked.expression, ?_⟩
  simp only [read, initializationContext, baseCall]

end Silver.ScalarFunctions.Initializers.ContextSource
