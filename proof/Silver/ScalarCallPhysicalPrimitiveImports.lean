module

public import Silver.ComposeLexical
public import Silver.PredicateNativeScalarHelpers
public import Silver.ScalarExpressionHelperSourceBridge
public import Silver.SourceDeclarations

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached.PhysicalSource.ScalarPrimitives
open Compose.Expressions Silver.SourceBridge

/-- The two imperative lexical adapters expose their result trees in Static
postconditions. The precondition permits the zero failure cursor. -/
def adapterHeader (name : String) (range : List String) (tree : Expr .number) : List String :=
  ["(", "text", ":", "string", ";", "position", ":", "literal_position", ")", "return", "literal_position",
   "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then",
   "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=",
   "text", "'", "last", "+", "1", ",", "post", "=>", "(", "static", "=>"] ++ range ++
    ["and", "then", "(", name, "'", "result", "=", "("] ++ tree.render ++ [")", ")", ")"]

structure Checked (tokens : List String) : Prop where
  skip : functionHeader "skip_at" ";" tokens = some (adapterHeader "skip_at"
    ["skip_at", "'", "result", "<=", "text", "'", "last", "+", "1"] skipBody)
  nameAfter : functionHeader "name_after" ";" tokens = some (adapterHeader "name_after"
    ["(", "name_after", "'", "result", "=", "0", "or", "else", "name_after", "'", "result", "in",
     "position", "+", "1", "..", "text", "'", "last", "+", "1", ")"] nameBody)

/-- Both lexical result trees use the same interpreted primitives. Both
lookup forms and Read_Reference use the same Scalar_Expressions helper
instance; no independent expression reader or array-attribute interpretation is
required by these imports. -/
structure Imports (helpers : Predicate.Native.ScalarHelpers.Calls) : Prop where
  scalars : Integer.NativeSourceBridge.InterpretedSource helpers.scalars
  lexical : ∃ (evaluator : Calls) (lex : Guarded.Expressions.Calls) (token : Source → Nat → String → Bool → Bool),
    Compose.Lexical.InterpretedSource lex token ∧ evaluator.primitive = Compose.Lexical.primitives lex token ∧
    (∀ text, ValidText text → ∀ position, ValidCursor text position →
      helpers.skip text position = skipBody.eval evaluator (Context.locals {text, position})) ∧
    (∀ text, ValidText text → ∀ position, ValidCursor text position →
      helpers.nameAfter text position = nameBody.eval evaluator (Context.locals {text, position}))
  references : ∃ calls : ScalarExpression.Native.Calls,
    ScalarExpression.HelperSourceBridge.InterpretedSource calls ∧ helpers.readReference = calls.readReference ∧
    helpers.lookup = (fun text names first after => calls.lookup text names first after) ∧
    helpers.qualifiedLookup = fun text names first after qFirst qAfter => calls.lookup text names first after qFirst qAfter

theorem Imports.meaning {helpers : Predicate.Native.ScalarHelpers.Calls} (imports : Imports helpers) :
    Predicate.Native.ScalarHelpers.PrimitiveMeaning helpers := by
  obtain ⟨evaluator, lex, token, interpreted, wired, skip, name⟩ := imports.lexical
  obtain ⟨calls, source, reference, lookup, qualified⟩ := imports.references
  have lexical := Compose.Lexical.interpreted_primitives lex token interpreted
  exact {
    scalars := imports.scalars
    skip := by
      intro text valid position bound
      rw [skip text valid position bound]
      dsimp +instances only [skipBody, Expr.eval, Context.locals, Compose.skipAt]
      by_cases zero : position = 0
      · simp [zero]
      · simpa only [decide_eq_true_eq, zero, ↓reduceIte, wired] using
          lexical.trivia text valid.1 valid.2 position (by omega) bound
    nameAfter := by
      intro text valid position bound
      rw [name text valid position bound]
      dsimp +instances only [nameBody, Expr.eval, Context.locals, Compose.nameAfter]
      by_cases zero : position = 0
      · simp [zero]
      · simpa only [decide_eq_true_eq, zero, ↓reduceIte, wired] using
          lexical.identifier text valid.1 valid.2 position (by omega) bound
    lookup := by
      intro text valid names first after nv fv av
      rw [lookup]
      exact ScalarExpression.HelperSourceBridge.interpreted_lookup calls source text valid names nv first after fv av
    readReference := by
      intro text valid position bound
      rw [reference]
      exact ScalarExpression.HelperSourceBridge.interpreted_readReference calls source text valid position bound
    qualifiedLookup := by
      intro text valid names first after qFirst qAfter nv fv av query
      rw [qualified]
      exact ScalarExpression.HelperSourceBridge.interpreted_lookup_qualified calls source text valid names nv
        first after fv av qFirst qAfter query }

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached.PhysicalSource.ScalarPrimitives
