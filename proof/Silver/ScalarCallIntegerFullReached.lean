module

public import Silver.ScalarCallIntegerFullGroupedSource
public import Silver.ScalarCallReachedDepth

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
open Predicate ScalarExpression ScalarExpression.Native

theorem counted_projection {text : Source} (origin : ReadEffects.Context) (bodies : Bodies) (flow : Flow)
    (g : Grammar text IntegerOperand) (p : Nat) :
    integerResult origin bodies flow ((countedInteger g).read p) = integerResult origin bodies flow (g.read p) := by
  simp only [countedInteger, Nat.add_zero]
  cases read : g.read p with
  | none => rfl
  | some value =>
    change integerResult origin bodies flow
      (if value.value.term.readCount ≤ maxOperands then some value else none) = _
    split
    · rfl
    · rename_i over
      simp only [integerResult, Nat.lt_of_not_ge over, or_true, ↓reduceIte]

theorem grammar_read_eq {text : Source} {α : Type} {a b : Grammar text α} {low p : Nat}
    (forward : a.IncludesFrom b low) (backward : b.IncludesFrom a low)
    (start : low ≤ p) (bound : p ≤ text.length + 1) : a.read p = b.read p := by
  cases left : a.read p with
  | none =>
    cases right : b.read p with
    | none => rfl
    | some v =>
      have found := (a.recognizes bound).mpr (backward start bound ((b.recognizes bound).mp right))
      rw [left] at found
      contradiction
  | some v =>
    exact ((b.recognizes bound).mpr (forward start bound ((a.recognizes bound).mp left))).symm

noncomputable def reachedAtom (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (mask : PackageBindings.NameSpan) (model : ActiveFlow → Flow) (bodies : Bodies)
    (lengths : ConditionGrammar file.prefixBytes) (mode : ArrayReadMode) (facts : ActiveFlow) :
    Grammar file.prefixBytes IntegerOperand :=
  let readers := reachedSource file ctx catalog mask model bodies lengths
  let plain := unmasked ⟨ctx.maskFirst, ctx.maskAfter⟩ (objects file.prefixBytes ctx.scalarNames ctx.arrayTable mask)
  let indexed := elements ctx.scalarNames ctx.arrayTable mask ⟨ctx.maskFirst, ctx.maskAfter⟩ mode plain (readers.integer .noElements facts)
  primaries file ctx catalog mask (integerCallGuard file ctx catalog mask ctx.scalarNames)
    ((readers.atFlow ctx mask model bodies facts).input mode) .integer indexed

noncomputable def reachedPrimary (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (mask : PackageBindings.NameSpan) (model : ActiveFlow → Flow) (bodies : Bodies)
    (lengths : ConditionGrammar file.prefixBytes) (mode : ArrayReadMode) (facts : ActiveFlow) :
    Grammar file.prefixBytes IntegerOperand :=
  groups (reachedAtom file ctx catalog mask model bodies lengths mode facts)
    ((reachedSource file ctx catalog mask model bodies lengths).integer mode facts) (IntegerOperand.unary .grouped)

theorem reached_primary_original {file : OriginalFile} {ctx : ParseContext} {catalog mask model bodies lengths}
    (ready : ReachedContext (file := file) ctx model bodies lengths) (mode : ArrayReadMode) (facts : ActiveFlow)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (path : facts.path.Bounded) :
    (reachedPrimary file ctx catalog mask model bodies lengths mode facts).Original (callerAt ctx) ExpressionActual.integer := by
  have prior := reachedDepth_valid (catalog := catalog) (mask := mask) ready (file.prefixBytes.length + 2)
  have children := prior.atFlow mask compatible path
  apply groups_original
  · exact primaries_original ready.original
      (elements_original (unmasked_original objects_original) (children.2 .noElements)) (children.1 mode)
  · exact children.2 mode
  · exact fun _ _ => trivial
  · exact fun _ _ h => h

/-- One unfolding of the saturated reached reader preserves success and
failure, including its independent operand-budget rejection. -/
theorem reached_unfold {file : OriginalFile} {ctx : ParseContext} {catalog mask model bodies lengths}
    (mode : ArrayReadMode) (facts : ActiveFlow) {p : Nat} (bound : p ≤ file.prefixBytes.length + 1) :
    ((reachedSource file ctx catalog mask model bodies lengths).integer mode facts).read p =
      (countedInteger (integers (reachedPrimary file ctx catalog mask model bodies lengths mode facts) true)).read p := by
  have pair := reachedSource_unfold (file := file) (ctx := ctx) (catalog := catalog) (mask := mask)
    (model := model) (bodies := bodies) (lengths := lengths)
  exact grammar_read_eq (pair.1.integer mode facts) (pair.2.integer mode facts) (Nat.zero_le _) bound

theorem reached_result_unfold {file : OriginalFile} {ctx : ParseContext} {catalog mask model bodies lengths}
    (watch : ScalarReadEffects.WatchedObject) (mode : ArrayReadMode) (facts : ActiveFlow)
    {p : Nat} (bound : p ≤ file.prefixBytes.length + 1) :
    integerResult ⟨ctx, catalog, watch⟩ bodies (model facts)
        (((reachedSource file ctx catalog mask model bodies lengths).integer mode facts).read p) =
      integerResult ⟨ctx, catalog, watch⟩ bodies (model facts)
        ((integers (reachedPrimary file ctx catalog mask model bodies lengths mode facts) true).read p) := by
  rw [reached_unfold mode facts bound, counted_projection]

theorem reached_expression {file : OriginalFile} {ctx : ParseContext} {catalog mask model bodies lengths}
    (ready : ReachedContext (file := file) ctx model bodies lengths)
    (watch : ScalarReadEffects.WatchedObject) (mode : ArrayReadMode) (facts : ActiveFlow)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (path : facts.path.Bounded) {p : Nat} (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) :
    OutputReader.expression file.prefixBytes
        (fun q => integerResult ⟨ctx, catalog, watch⟩ bodies (model facts)
          ((reachedPrimary file ctx catalog mask model bodies lengths mode facts).read q)) p true =
      integerResult ⟨ctx, catalog, watch⟩ bodies (model facts)
        (((reachedSource file ctx catalog mask model bodies lengths).integer mode facts).read p) := by
  rw [reached_result_unfold watch mode facts bound]
  exact expression_projection _ _ _ _ (reached_primary_original ready mode facts compatible path) start bound true

end Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
