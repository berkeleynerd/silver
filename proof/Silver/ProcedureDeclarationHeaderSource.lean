module

public import Silver.ProcedureDeclarationOuterNative
public import Silver.ComposeBooleanDeclarationSource
public import Silver.OutputBodyCertificate
import all Init.Data.Repr

@[expose] public section

namespace Silver.Compose.ProcedureDeclarationNative.HeaderSource
open Silver.SourceBridge

set_option maxRecDepth 400000
set_option maxHeartbeats 10000000

def signature : List String := expectedTokens
  "(Text : String; State : Parser_State; Arguments : Boolean) return Parser_State"

def aspects : List String :=
  expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_State (Text, State)," ++
  expectedTokens "Post => Valid_State (Text, Procedure_Declaration_At'Result) and then (Procedure_Declaration_At'Result.Position = 0 or else Procedure_Declaration_At'Result.Position > State.Position)"

structure Checked (tokens : List String) : Prop where
  declaration : functionHeader "procedure_declaration_at" ";" tokens = some (signature ++ aspects)
  header : functionHeader "procedure_declaration_at" "is" tokens = some signature
  body : BooleanDeclarationNative.SourceChecks.ordinaryFunction "procedure_declaration_at" tokens =
    some (procedureDeclarationBody.render ++ ["end", "procedure_declaration_at", ";"])

theorem header_scoped : procedureDeclarationBody.scoped [(.source, "text"), (.state, "state"), (.truth, "arguments")] = true := by
  decide +kernel

theorem wellFormed : procedureDeclarationBody.wellFormed = true := by decide +kernel

/-- Select the unique forward declaration, implementation signature and entire
interpreter tree from tokens certified against the included Ada source. -/
theorem checked : Checked Source.outputBodyTokens := by
  constructor <;> decide +kernel

theorem original : ∃ tokens, Source.lex Source.outputProfileBody = some tokens ∧ Checked tokens :=
  ⟨_, Source.outputBodyTokens_correct, checked⟩

end Silver.Compose.ProcedureDeclarationNative.HeaderSource
