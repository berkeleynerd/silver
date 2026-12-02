module

public import Silver.ScalarCallReadCounts
public import Silver.ScalarCallMixedPrimaries
public import Silver.ScalarOutputBindingQualifier
public import Silver.ScalarInitializerSourceFlow

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
open Predicate PackageBindings ScalarReadEffects ScalarExpression ScalarExpression.Native OutputReader

/-- The scalar reader passes the original rows, both masks, the reached flow
and the complete physical interval storage to its subscript callback. -/
def atomFrame (ctx : ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan)
    (watch : WatchedObject) (facts : ActiveFlow) (cells : ArrayBindings.InitializerCells.Storage) : AtomSource.Frame :=
  ⟨ctx.scalarNames, mask.first, mask.after, ctx.arrayTable, cells, ctx.elaborating,
    facts, ctx.declarationCount, ctx, catalog, watch⟩

theorem point_ranges_model {names : ScalarExpression.Environment} {declarations : Nat} {facts : ActiveFlow}
    (compatible : ScalarMetadata.OverlayCompatible names declarations facts) :
    FlowReader.pointRanges names facts declarations = facts.model.scalars := by
  rw [← FlowReader.projected_ranges, FlowReader.covering_full compatible.count]
  exact ScalarMetadata.readingNames_ranges compatible

theorem literal_atom (origin : ReadEffects.Context) (bodies : Bodies) (flow : Flow) (n : ScalarLiteral.Result)
    (positive : n.after ≠ 0) :
    fullLiteralResult n false = integerResult origin bodies flow
      (some (scalarAtom ⟨n.after, .literal (signedValue n.value false)⟩)) := by
  have noEffects (value : Int) :
      ReadEffects.complete origin (.integer (.existing (.literal value))) [] = noReads :=
    unionReads_empty_right _ noReads_canonical
  change (⟨literalResult n false, noReads⟩ : FullResult) = _
  simp only [integerResult, scalarAtom, IntegerOperand.readCount, leaves, positive,
    show ¬ maxOperands < 1 by decide, or_self, ↓reduceIte, IntegerOperand.infer, Integer.Expr.infer,
    IntegerOperand.sourceStatic, isStatic, literalResult, Integer.accepted, false_or, noEffects]
  cases safe : (Integer.checked (.singleton (signedValue n.value false))).safe <;> rfl

private theorem full_eq {a b : FullResult} (value : a.toResult = b.toResult) (effects : a.reads = b.reads) : a = b := by
  cases a; cases b; congr

private theorem scalar_canonical (origin : ReadEffects.Context) (slot : Nat) :
    (ReadEffects.scalarRead origin slot).Canonical := by
  unfold ReadEffects.scalarRead
  split
  · let row := binding origin.names.scalarNames slot
    let qualified := decide (row.qualifierFirst ≠ 0)
    let definition : NameSpan := ⟨row.first, row.after⟩
    change (ReadEffects.bindingRead origin definition .integer qualified).Canonical
    have object : (objectRead origin.catalog.library origin.watch definition .integer qualified).Canonical := by
      cases qualified with
      | true => exact noReads_canonical
      | false =>
        change (if privateStateOf origin.catalog.library (some (definition, .integer)) = 0 then emptyStateSet
          else emptyStateSet.set (privateStateOf origin.catalog.library (some (definition, .integer)) - 1) true).length = maxStates
        split <;> simp [emptyStateSet]
    cases role : origin.catalog.role <;> simp only [ReadEffects.bindingRead, role]
    all_goals first | exact object | simp [ReadEffect.Canonical, emptyStateSet]
  · exact noReads_canonical

theorem scalar_atom (user array) (f : AtomSource.Frame) (text : Source) (p : Nat) (mode : ArrayReadMode)
    (loc : AtomSource.Locals) (num : ScalarLiteral.Result) (bodies : Bodies) (flow : Flow)
    (identities : f.execContext.scalarNames = f.names)
    (selected : ScalarExpression.lookup text f.names loc.reference.first loc.reference.after loc.reference.qualifierFirst loc.reference.qualifierAfter = loc.index)
    (present : loc.index ≠ 0) (after : loc.reference.after ≠ 0)
    (ranges : flow.scalars loc.index = some (FlowReader.bindingAt f.names f.facts f.declarationCount loc.index).bounds)
    (bounded : (FlowReader.bindingAt f.names f.facts f.declarationCount loc.index).bounds.Bounded) :
    AtomSource.Value.scalar.eval (AtomSource.modelCalls user array) f text p loc mode num =
      integerResult ⟨f.execContext, f.catalog, f.watch⟩ bodies flow (some (scalarAtom ⟨loc.reference.after, .name loc.index⟩)) := by
  let origin : ReadEffects.Context := ⟨f.execContext, f.catalog, f.watch⟩
  have inferred : (IntegerOperand.existing (.name loc.index)).infer
      (checkAt (expressionActualOps (callerAt origin.names)) [] bodies) flow =
      some (FlowReader.bindingAt f.names f.facts f.declarationCount loc.index).bounds.normalize := by
    simp only [IntegerOperand.infer, Integer.Expr.infer, ranges, Option.bind_some, checked_bounded_normalize bounded, Integer.accepted, ↓reduceIte]
  rw [integerResult_read origin bodies flow (scalarAtom ⟨loc.reference.after, .name loc.index⟩) _ after (show 1 ≤ maxOperands by decide) inferred]
  have read := AtomSource.scalar_effect f text p mode loc user array num f.execContext identities selected present
  have collected : ReadEffects.complete origin (.integer (.existing (.name loc.index))) [] = ReadEffects.scalarRead origin loc.index :=
    unionReads_empty_right _ (scalar_canonical origin loc.index)
  apply full_eq
  · change (⟨loc.reference.after, _, 1, (binding f.names loc.index).isStatic⟩ : Result) =
      ⟨loc.reference.after, _, 1, (binding f.execContext.scalarNames loc.index).isStatic⟩
    rw [identities]
    rfl
  · exact read.trans collected.symm

theorem attribute_atom {text : Source} (origin : ReadEffects.Context) (bodies : Bodies) (flow : Flow)
    (names : ScalarExpression.Environment) (arrays : ArrayBindings.Table) (metadata : ArrayBindings.ValidTable text arrays)
    (p first after : Nat) (bound : p ≤ text.length + 1) :
    (⟨ArrayAttributes.read text p names arrays first after false, noReads⟩ : FullResult) =
      integerResult origin bodies flow ((ArrayAttributes.parse text p names arrays first after false).map shapeAtom) := by
  unfold ArrayAttributes.read
  cases found : ArrayAttributes.parse text p names arrays first after false with
  | none => rfl
  | some q =>
    have endPos := ArrayAttributes.parse_bounds bound found
    have single := q.query.scalar_singleton (ArrayAttributes.parse_scalar found) q.shape
    have safe := (q.query.bounds_bounded (ArrayAttributes.parse_shape metadata found)).1
    have bounded : (Integer.Interval.singleton (q.query.bounds q.shape).lower).Bounded := ⟨safe, safe⟩
    have notEmpty : (Integer.Interval.singleton (q.query.bounds q.shape).lower).isEmpty = false := by
      simp [Integer.Interval.singleton, Integer.Interval.isEmpty]
    have inferred : (IntegerOperand.existing (.literal (q.query.bounds q.shape).lower)).infer
        (checkAt (expressionActualOps (callerAt origin.names)) [] bodies) flow =
        some (Integer.Interval.singleton (q.query.bounds q.shape).lower) := by
      simp only [IntegerOperand.infer, Integer.Expr.infer, Integer.checked, notEmpty, Bool.false_eq_true, bounded, ↓reduceIte, Integer.accepted]
    simp only [Option.map_some]
    rw [integerResult_read origin bodies flow (shapeAtom q) _ (show q.after ≠ 0 by omega) (show 1 ≤ maxOperands by decide) inferred]
    apply full_eq
    · exact congrArg (fun interval => (⟨q.after, interval, 1, true⟩ : Result)) single
    · exact (unionReads_empty_right _ noReads_canonical).symm

end Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
