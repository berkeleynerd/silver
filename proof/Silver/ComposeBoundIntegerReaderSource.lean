module

public import Silver.ComposeArrayTypeNative
public import Silver.SourceDeclarations

@[expose] public section

namespace Silver.Compose.BoundIntegerReader
open Silver.Compose.Expressions

/-- Only the existing scalar-table call constructor occurs in the two bound
declarations. Its four positional/named actuals remain intact; the callee now
resolves in Output_Profile. Count the replacements in each complete body. -/
def bindTableCalls : List String → Nat × List String
  | "scalar_expressions" :: "." :: "read_expression" :: "(" :: ts =>
    let (n, body) := bindTableCalls ts
    (n + 1, "read_integer_expression" :: "(" :: body)
  | t :: ts =>
    let (n, body) := bindTableCalls ts
    (n, t :: body)
  | [] => (0, [])

def constraint := bindTableCalls scalarConstraintBody.render
def arrayType := bindTableCalls arrayTypeDeclarationBody.render

structure Checked (tokens : List String) : Prop where
  constraintCalls : constraint.1 = 2
  constraintBody : Source.expressionBody "scalar_constraint_at" tokens = some constraint.2
  arrayCalls : arrayType.1 = 2
  arrayBody : BooleanDeclarationNative.SourceChecks.ordinaryFunction "array_type_declaration_at" tokens = some arrayType.2

end Silver.Compose.BoundIntegerReader
