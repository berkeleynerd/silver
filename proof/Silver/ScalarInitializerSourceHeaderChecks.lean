module

public import Silver.ScalarInitializerSourceObjectSequence

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Integer Compose

/-- Static endpoints still contribute the arithmetic of their written
expressions. Parse the source at the original cursor and read its scalar
slots before any part of the declaration has been installed. -/
def staticSourceChecks (text : Silver.Source) (state : ParserState) (before : Facts) (elaborating : Bool)
    (position : Nat) : List Integer.Obligation :=
  match ScalarExpression.ArrayGrammar.parseFuel (text.length + 1) text position state.scalarNames
      state.arrayNames.table 0 0 true .allElements with
  | none => [.impossible]
  | some value => value.expression.obligations (ArrayBindings.InitializerCells.projectRanges state.arrayNames.names
      before.cells elaborating (ScalarExpression.ranges state.scalarNames))

theorem staticSourceChecks_discharge {text state before position expression result initials elaborating}
    (read : ScalarExpression.ArrayGrammar.At text state.scalarNames position expression result
      (arrays := state.arrayNames.table) (initials := initials) (elaborating := elaborating))
    (fixed : result.isStatic = true) (count : state.scalarNames.length ≤ ArrayBindings.scalarLimit) :
    Integer.discharged (staticSourceChecks text state before elaborating position) = true := by
  rw [staticSourceChecks, read.grammar]
  exact Integer.Expr.obligations_discharge (staticArrayIndex_inferred read fixed count before.cells)

def integerConstraintChecks (text : Silver.Source) (state : ParserState) (before : Facts) (typeAfter : Nat) :
    List Integer.Obligation :=
  let start := fixedAfter text typeAfter "range" true
  if start = 0 then [] else
    let lower := ScalarExpression.ArrayGrammar.read text start state.scalarNames state.arrayNames.table
    staticSourceChecks text state before false start ++
      staticSourceChecks text state before false (fixedAfter text lower.after ".." false)

theorem integerConstraintChecks_discharge {text state before typeAfter base result}
    (read : ScalarConstraintAt (arrays := state.arrayNames.table) text state.scalarNames typeAfter base result)
    (count : state.scalarNames.length ≤ ArrayBindings.scalarLimit) :
    Integer.discharged (integerConstraintChecks text state before typeAfter) = true := by
  cases read with
  | absent empty => simp only [integerConstraintChecks, empty, ↓reduceIte]; rfl
  | present range low _ high loStatic hiStatic _ _ _ _ _ =>
    simp only [integerConstraintChecks, range, ↓reduceIte, ScalarExpression.ArrayGrammar.read_complete low,
      Integer.discharged_append, staticSourceChecks_discharge low loStatic count,
      staticSourceChecks_discharge high hiStatic count, Bool.true_and]

def arrayBoundChecks (text : Silver.Source) (state : ParserState) (before : Facts)
    (parts : ArrayDeclarationParts) : List Integer.Obligation :=
  if parts.typeId = 0 then
    staticSourceChecks text state before true (fixedAfter text parts.arrayAfter "(" false) ++
      staticSourceChecks text state before true (fixedAfter text parts.lower.after ".." false)
  else []

def arrayChoiceChecks (text : Silver.Source) (state : ParserState) (before : Facts)
    (parts : ArrayDeclarationParts) : List Integer.Obligation :=
  if parts.length = 1 then staticSourceChecks text state before true parts.position else []

private theorem arrayBoundChecks_discharge {text state before} {parts : ArrayDeclarationParts}
    (fromSource : arrayDeclarationParts text state = parts) (low : parts.lower.after ≠ 0)
    (high : parts.upper.after ≠ 0) (loStatic : parts.lower.isStatic = true) (hiStatic : parts.upper.isStatic = true)
    (count : state.scalarNames.length ≤ ArrayBindings.scalarLimit) :
    Integer.discharged (arrayBoundChecks text state before parts) = true := by
  unfold arrayBoundChecks
  split
  · rename_i anonymous
    obtain ⟨_, _, lo, hi⟩ := arrayIndexSources parts fromSource anonymous low high
    rw [Integer.discharged_append, staticSourceChecks_discharge lo loStatic count,
      staticSourceChecks_discharge hi hiStatic count, Bool.true_and]
  · rfl

private theorem arrayChoiceChecks_discharge {text state before parts position}
    (source : ArrayAggregateAt text state parts position) (count : state.scalarNames.length ≤ ArrayBindings.scalarLimit) :
    Integer.discharged (arrayChoiceChecks text state before parts) = true := by
  cases source with
  | positional multiple => simp only [arrayChoiceChecks, multiple, ↓reduceIte]; rfl
  | singleton one read fixed _ _ _ _ =>
    exact (by simpa only [arrayChoiceChecks, one, ↓reduceIte] using
      staticSourceChecks_discharge (before := before) read fixed count)

def StoredObject.headerChecks (file : OriginalFile) (state : ParserState) (before : Facts) : StoredObject → List Integer.Obligation
  | .integer r => integerConstraintChecks file.prefixBytes state before r.head.typeMark.after
  | .array _ =>
    let parts := arrayDeclarationParts file.prefixBytes state
    arrayBoundChecks file.prefixBytes state before parts ++ arrayChoiceChecks file.prefixBytes state before parts
  | .boolean _ | .text .. => []

theorem StoredObject.headerChecks_discharge {file arguments state before ctx s g r}
    (read : StoredObject.ReadBy file arguments state before ctx s g r)
    (bounded : state.position ≤ file.prefixBytes.length + 1)
    (seed : StoredPrefix file ctx state before) : Integer.discharged (r.headerChecks file state before) = true := by
  cases r with
  | boolean | text => rfl
  | integer r =>
    have row := readIntegerDeclaration_iff.mp read
    have header := IntegerHeader.constraint_source (row.header ▸ row.visible)
    rw [StoredObject.headerChecks, row.header]
    exact integerConstraintChecks_discharge header.constraint seed.scalars.count
  | array r =>
    have pos := (Expressions.model_arrayParts_valid _ _ bounded seed.subtypes seed.arrays.environment.1.1).position
    have original := (readArrayDeclaration_iff pos).mp read
    cases r <;> obtain ⟨ready, aggregate, _⟩ := original <;>
      exact (Integer.discharged_append ..).trans (by
        rw [arrayBoundChecks_discharge rfl ready.2.2.2.2.2.1 ready.2.2.2.2.2.2.1
            ready.2.2.2.2.2.2.2.1 ready.2.2.2.2.2.2.2.2.1 seed.scalars.count,
          arrayChoiceChecks_discharge (arrayAggregate_sound pos aggregate.positive) seed.scalars.count, Bool.true_and])

end Silver.ScalarFunctions.Initializers
