module

public import Silver.ComposeArrayImportMeaning
public import Silver.ComposeArrayTypeDenotations
public import Silver.ScalarInitializerPackageNoCallsPhases
public import Silver.SourceDeclarations

@[expose] public section

namespace Silver.Compose.BoundIntegerReader
open Silver.Compose.Expressions
open ScalarExpression.Native (valueFrame absentUserCall FullResult)
open ScalarExpression.Native.OutputReader.FlatReader (Physical physical_default_table)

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

/-- All four calls omit both masks, the physical value table and Elaborating,
and pass the supplied array metadata. Their complete return has the callback's
value and an empty effect at every permitted position, including rejection. -/
theorem imported {calls : Expressions.Calls} (source : ArrayImportSource calls) :
    ∃ reader : Physical,
      ∀ {text : Source} {position : Nat} {names : ScalarExpression.Environment} {arrays : ArrayBindings.Table},
        ScalarExpression.Native.ValidText text → position ≤ text.length + 1 →
        ScalarExpression.ValidEnvironment text names → ArrayBindings.ValidTable text arrays →
        reader.expressionAt (valueFrame names 0 0 arrays [] false) text position true .allElements =
          ⟨calls.function .scalarRead text position names arrays [] false, ScalarReadEffects.noReads⟩ := by
  obtain ⟨native, interpretation, linked⟩ := source.scalars
  obtain ⟨reader, equations⟩ := interpretation.definitions.physical
  refine ⟨reader, ?_⟩
  intro text position names arrays valid within named table
  have mask : ScalarExpression.ValidMask text 0 0 := .inl ⟨rfl, rfl⟩
  have initials : ArrayBindings.ValidInitials [] := by simp [ArrayBindings.ValidInitials]
  have declarations := equations.declarations text valid names 0 0 arrays [] false named mask table initials
  have full := physical_default_table reader absentUserCall valid named mask table initials
    false true .allElements within declarations.bodies declarations.returns declarations.workers
  rw [linked]
  exact ScalarFunctions.Initializers.PackageNoCalls.of_fields
    (equations.expression text valid position names 0 0 true arrays [] false .allElements within named mask table initials).symm
    (congrArg FullResult.reads full)

/-- The call observed by either containing body is exactly evaluation of the
typed table operand, retaining its computed text, position, names and table. -/
theorem operand {calls : Expressions.Calls} (source : ArrayImportSource calls) :
    ∃ reader : Physical,
      ∀ (locals : Locals) (text : Expr .source) (pos : Expr .number) (names : Expr .scalarNames) (arrays : Expr .arrayMetadata),
        let t := text.eval calls locals
        let p := pos.eval calls locals
        let n := names.eval calls locals
        let a := arrays.eval calls locals
        ScalarExpression.Native.ValidText t → p ≤ t.length + 1 →
        ScalarExpression.ValidEnvironment t n → ArrayBindings.ValidTable t a →
        reader.expressionAt (valueFrame n 0 0 a [] false) t p true .allElements =
          ⟨(Expr.scalarReadTable text pos names arrays).eval calls locals, ScalarReadEffects.noReads⟩ := by
  obtain ⟨reader, physical⟩ := imported source
  exact ⟨reader, fun _ _ _ _ _ => physical⟩

end Silver.Compose.BoundIntegerReader
