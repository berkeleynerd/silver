module

public import Silver.ScalarCallConditionNativeBooleanLeaf
public import Silver.ScalarOutputEmbeddedText
public import Silver.ScalarInitializerFlatMasks

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Compose Predicate PackageBindings ScalarReadEffects ScalarExpression.Native

private theorem fixed_symbol {text : Source} {p byte : Nat} {word : String}
    (spelling : word.toList.map Char.toNat = [byte]) (punctuation : byte < 65)
    (unchanged : lowercase byte = byte) (bound : p ≤ text.length + 1) :
    fixedAfter text p word false = ScalarExpression.symbol text p byte := by
  by_cases present : fixedAfter text p word false = 0
  · rw [present]
    apply Classical.byContradiction
    intro different
    exact OutputStatement.no_symbol_of_fixed spelling unchanged present
      ⟨_, ScalarExpression.symbolAt_iff.mpr ⟨rfl, Ne.symm different⟩⟩
  · exact (ScalarExpression.symbolAt_iff.mp (OutputStatement.symbol_of_fixed spelling punctuation bound rfl present)).1.symm

/-- The array branch can only be entered after a successful unqualified
reference and array lookup. The two mask checks are executed by the outer leaf. -/
theorem component_selection {file : OriginalFile} {ctx catalog mask p}
    (selected : flagKind file ctx catalog mask p = .component) :
    let r := QualifiedNames.read file.prefixBytes p
    r.after ≠ 0 ∧ r.qualifierFirst = 0 ∧ arrayIndex file.prefixBytes ctx.arrayTable r ≠ 0 := by
  simp only [flagKind] at selected
  dsimp only
  repeat' split at selected
  all_goals simp_all

private theorem mask_name {text : Source} {p : Nat} (mask : NameSpan)
    (valid : ScalarExpression.Native.ValidText text) (state : ScalarExpression.ValidMask text mask.first mask.after)
    (present : (QualifiedNames.read text p).after ≠ 0) (bare : (QualifiedNames.read text p).qualifierFirst = 0) :
    let r := QualifiedNames.read text p
    QualifiedNames.masked text r mask.first mask.after = sameName ⟨1, text⟩ ⟨r.first, r.after⟩ mask := by
  dsimp only
  rw [← ScalarExpression.Native.OutputReader.AtomSource.headMask valid state present]
  simp only [ScalarFunctions.Initializers.PackageNoCalls.head, bare, ↓reduceIte]
  apply Bool.eq_iff_iff.mpr
  simp only [sameName, Bool.and_eq_true]
  exact ⟨fun h => ⟨⟨h.1.2, h.1.1⟩, Predicate.equalName_symm h.2⟩,
    fun h => ⟨⟨h.1.2, h.1.1⟩, Predicate.equalName_symm h.2⟩⟩

def componentInput (file : OriginalFile) (ctx : ParseContext) (cells : ArrayBindings.InitializerCells.Storage)
    (catalog : Visibility.Catalog) (policy : NativeInput.Policy) (p : Nat) (facts : ActiveFlow) :
    ArrayWriteNative.ComponentInput ArrayBindings.InitializerCells.Storage :=
  let r := QualifiedNames.read file.prefixBytes p
  ⟨file.prefixBytes, ctx, p, r, arrayIndex file.prefixBytes ctx.arrayTable r, facts, catalog, policy, cells⟩

theorem component_head {file : OriginalFile} (ctx : ParseContext) (cells : ArrayBindings.InitializerCells.Storage)
    (catalog : Visibility.Catalog) (policy : NativeInput.Policy) {p : Nat} (facts : ActiveFlow)
    (selected : flagKind file ctx catalog policy.mask p = .component) (bound : p ≤ file.prefixBytes.length + 1)
    (valid : ScalarExpression.Native.ValidText file.prefixBytes)
    (mask : ScalarExpression.ValidMask file.prefixBytes policy.mask.first policy.mask.after)
    (contextMask : ScalarExpression.ValidMask file.prefixBytes ctx.maskFirst ctx.maskAfter) :
    let i := componentInput file ctx cells catalog policy p facts
    readArrayHead file.prefixBytes (ctx.readingNames facts) ctx.arrayTable policy.mask ⟨ctx.maskFirst, ctx.maskAfter⟩
      policy.mode p true = if i.blocked then none else some ⟨i.opened, i.item⟩ := by
  let r := QualifiedNames.read file.prefixBytes p
  let i := componentInput file ctx cells catalog policy p facts
  obtain ⟨present, bare, found⟩ := component_selection selected
  have span := QualifiedNames.read_success file.prefixBytes p bound present
  change r.after ≠ 0 at present
  change r.qualifierFirst = 0 at bare
  change arrayIndex file.prefixBytes ctx.arrayTable r ≠ 0 at found
  have pm : QualifiedNames.masked file.prefixBytes r policy.mask.first policy.mask.after =
      sameName file.text ⟨r.first, r.after⟩ policy.mask := mask_name policy.mask valid mask present bare
  have cm : QualifiedNames.masked file.prefixBytes r ctx.maskFirst ctx.maskAfter =
      sameName file.text ⟨r.first, r.after⟩ ⟨ctx.maskFirst, ctx.maskAfter⟩ :=
    mask_name ⟨ctx.maskFirst, ctx.maskAfter⟩ valid contextMask present bare
  have opening : i.opened = ScalarExpression.symbol file.prefixBytes r.after 40 :=
    fixed_symbol (word := "(") (by decide) (by decide) (by decide) span.2.2.2
  have advances : i.opened ≠ 0 ↔ p < i.opened := by
    rw [opening]
    exact ⟨fun h => Nat.lt_trans span.2.2.1 (ScalarExpression.symbol_bounds span.2.2.2 h).1,
      fun h => Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) h)⟩
  have clear : (arrayAllowed file.prefixBytes (ctx.readingNames facts) ctx.arrayTable policy.mask ⟨ctx.maskFirst, ctx.maskAfter⟩
      policy.mode r true ∧ ScalarExpression.symbol file.prefixBytes r.after 40 ≠ 0) ↔ ¬ i.blocked := by
    rw [← opening, advances]
    change ((r.after ≠ 0 ∧ r.qualifierFirst = 0 ∧ ScalarExpression.lookup file.prefixBytes (ctx.readingNames facts) r.first r.after = 0 ∧
      QualifiedNames.masked file.prefixBytes r policy.mask.first policy.mask.after = false ∧
      QualifiedNames.masked file.prefixBytes r ctx.maskFirst ctx.maskAfter = false ∧ arrayIndex file.prefixBytes ctx.arrayTable r ≠ 0 ∧
      i.item.isBoolean = true ∧ policy.mode ≠ .noElements ∧ (policy.mode = .mutableElements → i.item.mutable = true)) ∧ p < i.opened) ↔
      ¬ (i.opened ≤ p ∨ i.item.isBoolean = false ∨ sameName file.text ⟨r.first, r.after⟩ policy.mask = true ∨
      sameName file.text ⟨r.first, r.after⟩ ⟨ctx.maskFirst, ctx.maskAfter⟩ = true ∨
      ScalarExpression.lookup file.prefixBytes ctx.scalarNames r.first r.after ≠ 0 ∨ policy.mode = .noElements ∨
      (policy.mode = .mutableElements ∧ i.item.mutable = false))
    simp only [bare, ParseContext.readingNames, ScalarMetadata.readingNames_lookup, pm, cm, true_and]
    grind only
  let condition := arrayAllowed file.prefixBytes (ctx.readingNames facts) ctx.arrayTable policy.mask ⟨ctx.maskFirst, ctx.maskAfter⟩
    policy.mode r true ∧ ScalarExpression.symbol file.prefixBytes r.after 40 ≠ 0
  change (if condition then some (⟨ScalarExpression.symbol file.prefixBytes r.after 40, i.item⟩ : ArrayHead) else none) =
    if i.blocked then none else some (⟨i.opened, i.item⟩ : ArrayHead)
  by_cases blocked : i.blocked
  · rw [ite_eq_right (show ¬ condition from fun h => (clear.mp h) blocked), ite_eq_left blocked]
  · rw [ite_eq_left (show condition from clear.mpr blocked), ite_eq_right blocked, opening]

private theorem indexed_fields (origin : ReadEffects.Context) (facts : ActiveFlow)
    (item : ArrayBindings.Binding) (value : Parsed IntegerOperand) (after : Nat) :
    effects origin ⟨value.unary (.indexed item.booleanDescriptor) after, facts, facts⟩ =
      ReadEffects.complete origin (.integer value.value.term) value.value.entries := rfl

/-- The checked Boolean operand infers its original subscript on the incoming
flow. Its declared array contains that interval exactly when the native bounds
test succeeds, and both truth branches retain that flow. -/
theorem indexed_outcomes (ctx : ParseContext) (model : ActiveFlow → Flow) (bodies : Bodies)
    (facts : ActiveFlow) (item : ArrayBindings.Binding) (value : Parsed IntegerOperand) (after : Nat)
    (member : item ∈ ctx.arrayNames) (boolean : item.isBoolean = true) (valid : ArrayBindings.ValidBinding item) :
    opaqueOutcomes ctx model bodies facts (value.unary (.indexed item.booleanDescriptor) after) =
      (value.value.term.infer (checkAt (expressionActualOps (callerAt ctx)) value.value.entries bodies) (model facts)).bind
        fun b => if ArrayBindings.contains item b then some (facts, facts) else none := by
  have initialized : item.booleanDescriptor.initialized (callerAt ctx).booleans = true :=
    ArrayBindings.booleanAnalysis_initialized member boolean (BooleanBindings.analysis ctx.booleanNames)
  have layout : item.booleanDescriptor.layout.Valid := ArrayBindings.binding_booleanDescriptor_valid valid
  have test (b : Integer.Interval) : Integer.arrayIndexCheck item.booleanDescriptor.layout b = ArrayBindings.contains item b := by
    simp only [Integer.arrayIndexCheck, layout, true_and]
    rfl
  simp only [opaqueOutcomes, Parsed.unary, BooleanOperand.analyze, initialized, test, Bool.true_and]
  cases inferred : value.value.term.infer (checkAt (expressionActualOps (callerAt ctx)) value.value.entries bodies) (model facts) with
  | none => rfl
  | some bounds =>
    simp only [Option.bind_some]
    cases inside : ArrayBindings.contains item bounds <;> rfl

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
