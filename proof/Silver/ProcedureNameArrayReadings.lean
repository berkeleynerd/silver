module

public import Silver.ProcedureNameAttributes
public import Silver.ProcedureNameScalarReadings
public import Silver.ScalarArrayGrammarSyntax

@[expose] public section

namespace Silver.Predicate
open Compose ScalarProcedures

/-- A bounds query traverses its prefix and the full attribute designator.
All admitted designators are long enough to exclude a Character literal at the tick. -/
theorem ActualNameFreeTrace.arrayAttribute {text : Source} {names : ScalarExpression.Environment}
    {arrays : ArrayBindings.Table} {position maskFirst maskAfter limit targetFirst targetAfter : Nat}
    {rangeQuery : Bool} {query : ScalarExpression.ArrayAttributes.ParsedQuery}
    (trace : ActualNameFreeTrace text limit targetFirst targetAfter position)
    (source : ScalarExpression.ArrayAttributes.At text names arrays position maskFirst maskAfter rangeQuery query)
    (positionBound : position ≤ text.length + 1) (finishBound : query.after ≤ limit) :
    ActualNameFreeTrace text limit targetFirst targetAfter query.after := by
  cases source with
  | @read prefixBytes prefixEnd tickEnd designator finish shape query positive identifier _ _ _ tick _ spelling word =>
      change finish ≤ limit at finishBound
      have start := ScalarExpression.skip_bounds text position positionBound
      have prefixBounds := Named.identifier_bounds identifier
      have tickStart := ScalarExpression.skip_bounds text prefixEnd prefixBounds.2.2.2
      rcases tick with ⟨_, tickWithin, tickByte, rfl⟩
      have wordStart := ScalarExpression.skip_bounds text (ScalarExpression.skip text prefixEnd + 1) (by omega)
      have nameBounds := Named.identifier_bounds spelling
      have matched := word.2
      simp only [Named.nameIs, Bool.and_eq_true, decide_eq_true_eq] at matched
      have wordLength : 2 ≤ query.word.length := by cases query <;> decide
      have longName : 2 ≤ designator.length := by omega
      have afterPrefix := (trace.identifier (first := ScalarExpression.skip text position)
        (by omega) rfl positive identifier (by omega) (.ofByte (by
          change Cursor.byteAt text (ScalarExpression.skip text prefixEnd) ≠ 46
          omega))).2
      exact afterPrefix.attribute (by omega) rfl tickWithin tickByte spelling longName finishBound

private theorem tableAtom_first {text names arrays maskFirst maskAfter Child mode p v}
    (item : ScalarExpression.ArrayGrammar.TableAtomAt text names arrays maskFirst maskAfter Child mode p v) :
    Cursor.byteAt text (ScalarExpression.skip text p) ≠ 46 := by
  cases item with
  | ordinary _ _ atom => exact scalarAtom_skip_not_dot atom
  | shape _ _ _ query => cases query with | read _ identifier => exact identifier_not_dot identifier
  | indexed _ _ _ _ _ identifier => exact identifier_not_dot identifier

private theorem tableTrace {text names arrays maskFirst maskAfter limit targetFirst targetAfter target}
    (targetFound : ScalarExpression.lookup text names targetFirst targetAfter = target)
    (targetBound : target ≤ ArrayBindings.scalarLimit)
    (Child : ScalarExpression.ArrayReadMode → Nat → ScalarExpression.Parsed → Prop)
    (children : ∀ mode, ScalarTraceGrammar text limit targetFirst targetAfter target (Child mode)) (mode) :
    ScalarTraceGrammar text limit targetFirst targetAfter target
      (ScalarExpression.ArrayGrammar.TableAtomAt text names arrays maskFirst maskAfter Child mode) where
  bounds := ScalarExpression.ArrayGrammar.tableAtom_source_bounds (fun mode => (children mode).bounds) mode
  first := tableAtom_first
  traverse := by
    intro p v source positionBound finishBound trace
    cases source with
    | ordinary positive _ atom =>
      have first := ScalarExpression.skip_bounds text p positionBound
      have progress := ScalarExpression.atom_bounds first.2 (ScalarExpression.atom_complete first.2 atom)
      have atName := trace.skipped positive (by change ScalarExpression.skip text p < limit; omega) positionBound
      exact atName.scalarAtom atom first.2 finishBound targetFound
    | shape _ _ _ query =>
      exact ⟨rfl, trace.arrayAttribute query positionBound finishBound⟩
    | @indexed bytes after arrayTarget opened closed index
        positive _ _ _ _ identifier _ _ _ _ _ _ _ opening child closing _ =>
      change closed ≤ limit at finishBound
      have first := ScalarExpression.skip_bounds text p positionBound
      have nameBounds := Named.identifier_bounds identifier
      have openStart := ScalarExpression.skip_bounds text after nameBounds.2.2.2
      have openEnd := opening.2.2.2
      have openedWithin := opening.2.1
      have childTrace := children .noElements
      have indexBounds := childTrace.bounds _ _ (by omega) child
      have closeStart := ScalarExpression.skip_bounds text index.after indexBounds.2
      have closeEnd := closing.2.2.2
      have afterName := (trace.identifier (first := ScalarExpression.skip text p)
        (by omega) rfl positive identifier (by omega) (.ofByte (by
          have startByte := opening.2.2.1
          change Cursor.byteAt text (ScalarExpression.skip text after) ≠ 46
          omega))).2
      have afterOpen := afterName.scalarSymbol opening (by unfold OrdinarySymbol; decide)
        nameBounds.2.2.2 (by omega)
      obtain ⟨indexFree, afterIndex⟩ := childTrace.traverse child (by omega) (by omega) afterOpen
      have apart : ¬(ArrayBindings.binding arrays.items arrayTarget).viewDescriptor.ContainsCell target := by
        unfold ArrayBindings.Binding.viewDescriptor
        split <;> simp only [ArrayBindings.Binding.descriptor, Integer.ArrayDescriptor.ContainsCell] <;> omega
      refine ⟨?_, afterIndex.scalarSymbol closing (by unfold OrdinarySymbol; decide) indexBounds.2 finishBound⟩
      simp only [integerMentions, apart, decide_false, Bool.false_or, indexFree]

theorem arraySyntax_boundary {text names arrays maskFirst maskAfter mode allowSign position value limit}
    (source : ScalarExpression.ArrayGrammar.SourceAt text names arrays maskFirst maskAfter mode allowSign position value) :
    NameBoundary text position limit := by
  obtain ⟨depth, reading⟩ := source
  cases depth with
  | zero => cases reading
  | succ depth =>
    apply NameBoundary.ofByte
    apply precedenceExpression_first _ reading
    intro p v primary
    cases primary with
    | grouped opening _ _ => have byte := opening.2.2.1; omega
    | atom _ item => exact tableAtom_first item

/-- Traverse each scanner-visible token in all array modes, including the
original source of a subscript, its mask and the selected descriptor. -/
theorem ActualNameFreeTrace.arraySyntax {text : Source} {names : ScalarExpression.Environment}
    {arrays : ArrayBindings.Table} {mode : ScalarExpression.ArrayReadMode}
    {maskFirst maskAfter position target limit targetFirst targetAfter : Nat}
    {allowSign : Bool} {value : ScalarExpression.Parsed}
    (trace : ActualNameFreeTrace text limit targetFirst targetAfter position)
    (source : ScalarExpression.ArrayGrammar.SourceAt text names arrays maskFirst maskAfter mode allowSign position value)
    (positionBound : position ≤ text.length + 1) (finishBound : value.after ≤ limit)
    (targetFound : ScalarExpression.lookup text names targetFirst targetAfter = target)
    (targetBound : target ≤ ArrayBindings.scalarLimit) :
    integerMentions target value.expression = false ∧ ActualNameFreeTrace text limit targetFirst targetAfter value.after := by
  obtain ⟨depth, reading⟩ := source
  exact (ScalarTraceGrammar.nested (tableTrace targetFound targetBound) depth mode allowSign).traverse
    reading positionBound finishBound trace

theorem ActualNameFreeTrace.scalar {text : Source} {names : ScalarExpression.Environment}
    {arrays : ArrayBindings.Table} {initials : ArrayBindings.Initials} {elaborating allowSign : Bool}
    {mode : ScalarExpression.ArrayReadMode} {maskFirst maskAfter position target limit targetFirst targetAfter : Nat}
    {expression : Integer.Expr} {result : ScalarExpression.Result}
    (trace : ActualNameFreeTrace text limit targetFirst targetAfter position)
    (source : ScalarExpression.ArrayGrammar.At text names position expression result maskFirst maskAfter allowSign
      arrays initials elaborating mode)
    (finishBound : result.after ≤ limit) (targetFound : ScalarExpression.lookup text names targetFirst targetAfter = target)
    (targetBound : target ≤ ArrayBindings.scalarLimit) :
    integerMentions target expression = false ∧
      ActualNameFreeTrace text limit targetFirst targetAfter result.after :=
  trace.arraySyntax source.source source.positionBound finishBound targetFound targetBound

end Silver.Predicate
