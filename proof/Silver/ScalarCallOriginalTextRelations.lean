module

public import Silver.ScalarInitializerTextGrammar
public import Silver.ScalarCallTextRelationFlows

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Initializers

/-- Body predicates share the source String/Character reader with declaration
initializers. The typed relation consumes its own comparison and checks the
native nonliteral witness on the pair of actually parsed operands. -/
def originalTextRelations (ctx : Predicate.ParseContext) (integers : Grammar text IntegerOperand)
    (kind : TextKind) : Grammar text BooleanOperand :=
  textRelations kind (TextNames.ofBindings ctx.names) (textGrammar ctx integers kind) TextTerm.nonliteral

theorem originalTextRelations_original {file : OriginalFile} {ctx : Predicate.ParseContext}
    {integers : Grammar file.prefixBytes IntegerOperand} (kind : TextKind)
    (names : Compose.NamesBoundsValid ctx.names) (source : integers.Original (callerAt ctx) ExpressionActual.integer) :
    (originalTextRelations ctx integers kind).Original (callerAt ctx) ExpressionActual.boolean := by
  intro p value start bounded read
  cases read with
  | @compared left next op selected right a mark choice b named =>
      let grammar := textGrammar ctx integers kind
      have endLeft := (grammar.bounds bounded a).2
      have gap := (comparisons file.prefixBytes).bounds endLeft mark
      have lhs := textGrammar_original bounded ((grammar.recognizes bounded).mpr a)
      have rhs := textGrammar_original gap.2 ((grammar.recognizes gap.2).mpr b)
      exact text_pair_facts selected start (Nat.le_of_lt gap.1) (lhs.source.parts bounded) (rhs.source.parts gap.2)
        lhs.entries rhs.entries (TextNames.ofBindings_describes names) source

theorem originalTextRelations_include {text : Source} {ctx : Predicate.ParseContext} {kind : TextKind}
    {a b : Grammar text IntegerOperand} {lower : Nat} (child : a.IncludesFrom b (lower + 1)) :
    (originalTextRelations ctx a kind).IncludesFrom (originalTextRelations ctx b kind) lower :=
  textRelations_include (textGrammar_include child)

end Silver.ScalarFunctions.Occurrence.Mixed
