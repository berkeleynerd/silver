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

private def indexReading (text : Source) (ctx : ParseContext) (model : ActiveFlow → Flow) (bodies : Bodies)
    (facts : ActiveFlow) (item : ArrayBindings.Binding) (v : Parsed IntegerOperand) : Option ConditionReading :=
  let close := ScalarExpression.symbol text v.after 41
  if v.value.term.readCount + 1 ≤ ScalarExpression.maxOperands ∧ close ≠ 0 then do
    let b ← v.value.term.infer (checkAt (expressionActualOps (callerAt ctx)) v.value.entries bodies) (model facts)
    if ArrayBindings.contains item b then some ⟨v.unary (.indexed item.booleanDescriptor) close, facts, facts⟩ else none
  else none

private theorem index_grammar {file : OriginalFile} {ctx : ParseContext} {mask mode}
    (indices : Grammar file.prefixBytes IntegerOperand) (model : ActiveFlow → Flow) (bodies : Bodies)
    (facts : ActiveFlow) {p : Nat} {h : ArrayHead}
    (head : readArrayHead file.prefixBytes (ctx.readingNames facts) ctx.arrayTable mask ⟨ctx.maskFirst, ctx.maskAfter⟩
      mode p true = some h) (member : h.item ∈ ctx.arrayNames) (boolean : h.item.isBoolean = true) (valid : ArrayBindings.ValidBinding h.item) :
    (checkedRelations (fun f => flagElement file ctx f mask mode indices) (opaqueOutcomes ctx model bodies)).read facts p =
      (indices.read h.opened).bind (indexReading file.prefixBytes ctx model bodies facts h.item) := by
  simp only [checkedRelations, flagElement, elementsOf, emptyGrammar, booleanComponent, head, countedInteger,
    Option.bind_eq_bind, Option.bind_some]
  cases parsed : indices.read h.opened with
  | none => rfl
  | some v =>
    by_cases count : v.value.term.readCount + 1 ≤ ScalarExpression.maxOperands
    · by_cases closed : ScalarExpression.symbol file.prefixBytes v.after 41 = 0
      · simp [count, closed, indexReading]
      · simp only [count, closed, indexReading, ne_eq, not_false_eq_true, and_self, ↓reduceIte, Option.bind_some,
          indexed_outcomes ctx model bodies facts h.item v _ member boolean valid]
        cases v.value.term.infer (checkAt (expressionActualOps (callerAt ctx)) v.value.entries bodies) (model facts) with
        | none => rfl
        | some b => cases endIndex : ArrayBindings.contains h.item b <;> simp [endIndex]
    · simp [count, indexReading]

private theorem invalid_close (i : ArrayWriteNative.ComponentInput ArrayBindings.InitializerCells.Storage) :
    i.closed fullInvalid = 0 := by
  change fixedAfter i.text 0 ")" false = 0
  rfl

private theorem physical_index (i : ArrayWriteNative.ComponentInput ArrayBindings.InitializerCells.Storage)
    (origin : ReadEffects.Context) (model : ActiveFlow → Flow) (bodies : Bodies) (g : Grammar i.text IntegerOperand)
    (same : i.ctx = origin.names) (start : i.position < i.opened) (bound : i.opened ≤ i.text.length + 1) :
    let raw := integerResult origin bodies (model i.facts) (g.read i.opened)
    (if i.invalidIndex raw then NativeInput.invalid else ⟨i.closed raw, raw.reads⟩) =
      leafProjection origin ((g.read i.opened).bind (indexReading i.text i.ctx model bodies i.facts i.item)) := by
  dsimp only
  cases parsed : g.read i.opened with
  | none =>
    have invalid : i.invalidIndex fullInvalid := Or.inl ((invalid_close i) ▸ Nat.zero_le _)
    exact ite_eq_left invalid
  | some v =>
    have span := g.bounds bound ((g.recognizes bound).mp parsed)
    have vpos : v.after ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) span.1)
    have close := fixed_symbol (word := ")") (byte := 41) (by decide) (by decide) (by decide) span.2
    have advances : ScalarExpression.symbol i.text v.after 41 ≠ 0 ↔ i.position < ScalarExpression.symbol i.text v.after 41 :=
      ⟨fun h => Nat.lt_trans start (Nat.lt_trans span.1 (ScalarExpression.symbol_bounds span.2 h).1),
       fun h => Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) h)⟩
    have invalid : i.invalidIndex fullInvalid := Or.inl ((invalid_close i) ▸ Nat.zero_le _)
    by_cases count : v.value.term.readCount ≤ ScalarExpression.maxOperands
    · simp only [integerResult, vpos, Nat.not_lt.mpr count, false_or, ↓reduceIte, Option.bind_some,
        indexReading, same]
      cases inferResult : v.value.term.infer (checkAt (expressionActualOps (callerAt origin.names)) v.value.entries bodies) (model i.facts) with
      | none =>
        rw [ite_eq_left invalid]
        split <;> rfl
      | some b =>
        let raw : FullResult := ⟨⟨v.after, b, v.value.term.readCount, v.value.term.sourceStatic origin.names.scalarNames⟩,
          ReadEffects.complete origin (.integer v.value.term) v.value.entries⟩
        have closed : i.closed raw = ScalarExpression.symbol i.text v.after 41 := close
        by_cases positive : ScalarExpression.symbol i.text v.after 41 ≠ 0
        · by_cases fit : ArrayBindings.contains i.item b = true
          · have after : i.position < i.closed raw := closed ▸ (advances.mp positive)
            have budget := component_index_budget i raw count after fit
            by_cases room : v.value.term.readCount + 1 ≤ ScalarExpression.maxOperands
            · rw [ite_eq_right (budget.mpr room)]
              rw [ite_eq_left (And.intro room positive)]
              simp only [Option.bind_eq_bind, Option.bind_some, fit, ↓reduceIte, leafProjection]
              change (⟨i.closed raw, raw.reads⟩ : NativeInput.Result) =
                ⟨ScalarExpression.symbol i.text v.after 41, _⟩
              rw [closed, indexed_fields]
            · have exhausted : i.invalidIndex raw := Classical.not_not.mp (fun ok => room (budget.mp ok))
              rw [ite_eq_left exhausted]
              simp [room, leafProjection]
          · have outside : ArrayBindings.contains i.item raw.bounds = false := Bool.eq_false_iff.mpr fit
            rw [ite_eq_left (show i.invalidIndex raw from Or.inr (Or.inr outside))]
            split <;> simp [outside, raw, leafProjection]
        · have missing := Classical.not_not.mp positive
          have blocked : i.invalidIndex raw := Or.inl (closed ▸ missing ▸ Nat.zero_le _)
          rw [ite_eq_left blocked]
          simp [missing, leafProjection]
    · have excess : ScalarExpression.maxOperands < v.value.term.readCount := Nat.lt_of_not_ge count
      have whole : ¬ v.value.term.readCount + 1 ≤ ScalarExpression.maxOperands := by omega
      simp [integerResult, excess, invalid, indexReading, whole, leafProjection]

/-- On an array-selected leaf the native call projects exactly the original
Boolean component, including missing heads, rejected indices and watched reads. -/
theorem boolean_component_projection {file : OriginalFile} (ctx : ParseContext) (cells : ArrayBindings.InitializerCells.Storage)
    (catalog : Visibility.Catalog) (policy : NativeInput.Policy) (p : Nat) (facts : ActiveFlow)
    (indices : Grammar file.prefixBytes IntegerOperand) (model : ActiveFlow → Flow) (bodies : Bodies)
    (calls : BooleanLeafCalls) (selected : flagKind file ctx catalog policy.mask p = .component)
    (bound : p ≤ file.prefixBytes.length + 1) (valid : ScalarExpression.Native.ValidText file.prefixBytes)
    (mask : ScalarExpression.ValidMask file.prefixBytes policy.mask.first policy.mask.after)
    (contextMask : ScalarExpression.ValidMask file.prefixBytes ctx.maskFirst ctx.maskAfter) (arrays : ctx.ArraysReady file.prefixBytes)
    (integer : ∀ q, p < q → q ≤ file.prefixBytes.length + 1 →
      calls.integer file.prefixBytes ctx q facts catalog {policy with mode := .noElements} cells =
        integerResult ⟨ctx, catalog, policy.watch⟩ bodies (model facts) (indices.read q)) :
    let f : Frame := ⟨file.prefixBytes, ctx, cells, catalog, policy⟩
    let r := QualifiedNames.read file.prefixBytes p
    booleanComponentResult calls f p facts r (arrayIndex file.prefixBytes ctx.arrayTable r) =
      leafProjection ⟨ctx, catalog, policy.watch⟩
        ((checkedRelations (fun f => flagElement file ctx f policy.mask policy.mode indices) (opaqueOutcomes ctx model bodies)).read facts p) := by
  let i := componentInput file ctx cells catalog policy p facts
  let origin : ReadEffects.Context := ⟨ctx, catalog, policy.watch⟩
  have head : readArrayHead file.prefixBytes (ctx.readingNames facts) ctx.arrayTable policy.mask
      ⟨ctx.maskFirst, ctx.maskAfter⟩ policy.mode p true =
        if i.blocked then none else some ⟨i.opened, i.item⟩ :=
    component_head ctx cells catalog policy facts selected bound valid mask contextMask
  change (if i.blocked then NativeInput.invalid else
    if i.invalidIndex (i.readIndex (calls.integer i.text)) then NativeInput.invalid else
      ⟨i.closed (i.readIndex (calls.integer i.text)), (i.readIndex (calls.integer i.text)).reads⟩) = _
  by_cases blocked : i.blocked
  · rw [ite_eq_left blocked]
    rw [ite_eq_left blocked] at head
    simp only [checkedRelations, flagElement, elementsOf, emptyGrammar, booleanComponent, head, Option.bind_eq_bind, Option.bind_none]
    rfl
  · rw [ite_eq_right blocked]
    rw [ite_eq_right blocked] at head
    have obtained := readArrayHead_iff.mp head
    have extent := obtained.extent bound
    have kind : i.item.isBoolean = true := by
      rcases obtained with ⟨r, _, ok, _, item⟩
      dsimp only at item
      rw [item]
      exact ok.2.2.2.2.2.2.1
    have present := (component_selection selected).2.2
    have member : i.item ∈ ctx.arrayNames := ArrayBindings.binding_mem (Nat.pos_of_ne_zero present) (ArrayBindings.lookup_bound ..)
    have itemValid := (arrays.member_valid member).2.1.1
    rw [index_grammar indices model bodies facts head member kind itemValid]
    have index : i.readIndex (calls.integer i.text) = integerResult origin bodies (model facts) (indices.read i.opened) :=
      integer i.opened extent.1 extent.2
    rw [index]
    exact physical_index i origin model bodies indices rfl extent.1 extent.2

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
