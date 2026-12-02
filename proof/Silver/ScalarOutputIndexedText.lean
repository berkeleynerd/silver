module

public import Silver.ScalarOutputEmbeddedText

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement
open Compose Initializers Predicate ScalarReadEffects ScalarExpression.Native NativeText.IndexedAtom
open ScalarExpression (SymbolAt)

structure IndexHeadAt {text : Source} (ctx : ParseContext) (p : Nat) (name : ResolvedTextName text ctx p) (element : Bool) : Prop where
  found : resolveTextName text ctx p = some name
  id : name.target = (headAt text ctx p).target
  row : name.info = (headAt text ctx p).info
  string : name.info.isCharacter = false
  fixed : name.info.dynamic = false
  openAt : SymbolAt text name.after 40 (headAt text ctx p).start
  mark : GroupScan.contains text (headAt text ctx p).start .indexRange ≠ element

private theorem index_head {text : Source} {ctx : ParseContext} {p : Nat} {element : Bool}
    (bounded : p ≤ text.length + 1) (ready : tests.any (Test.eval text ctx p (headAt text ctx p) element) = false) :
    ∃ name, IndexHeadAt (text := text) ctx p name element := by
  let h := headAt text ctx p
  have clear (t : Test) (member : t ∈ tests) : t.eval text ctx p h element = false :=
    Bool.eq_false_iff.mpr (List.any_eq_false.mp ready t member)
  have pos : h.target ≠ 0 := of_decide_eq_false (clear .absent (by simp [tests]))
  have visible : ScalarExpression.lookup text ctx.scalarNames h.first h.after = 0 :=
    Classical.not_not.mp (of_decide_eq_false (clear .scalar (by simp [tests])))
  have fixed : h.info.dynamic = false := clear .dynamic (by simp [tests])
  have str : h.info.isCharacter = false := clear .character (by simp [tests])
  have advance : p < h.start := Nat.lt_of_not_ge (of_decide_eq_false (clear .noProgress (by simp [tests])))
  have mark : GroupScan.contains text h.start .indexRange ≠ element := of_decide_eq_false (clear .wrongMark (by simp [tests]))
  obtain ⟨name, found, after, slot, info⟩ := resolved_name pos visible
  have span := name.source.extent bounded
  have opening : fixedAfter text name.after "(" false = h.start := by rw [after]; rfl
  exact ⟨name, found, slot, info, info ▸ str, info ▸ fixed,
    symbol_of_fixed (by decide) (by decide) span.2 opening (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advance)), mark⟩

private theorem capture_full {text : Source} {g : Grammar text IntegerOperand} {origin bodies flow i parsed result checker}
    (read : IntegerAt g origin bodies flow i parsed result) (nonempty : result.bounds.isEmpty = false)
    (same : parsed.value.term.infer (checkAt (expressionActualOps (callerAt origin.names)) parsed.value.entries bodies) flow =
      parsed.value.term.infer checker flow) :
    captureInteger checker flow .full parsed.value.term = some result.bounds := by
  have bounds := inferred_bounded read.inferred
  have full : result.bounds.included .full = true := by
    simp [Integer.Interval.included, Integer.Interval.full, bounds.1.1, bounds.2.2]
  simp [captureInteger, ← same, read.inferred, nonempty, full]

private theorem slice_bounds {text ctx p following info lo hi}
    (low : lo.bounds.isEmpty = false) (valid : rejectsSlice text ctx p following info lo hi = false) :
    hi.bounds.isEmpty = false ∧ StringIndexing.sliceCheck info.firstIndex (BindingInfo.objectBounds info).length lo.bounds hi.bounds = true := by
  simp only [rejectsSlice, decide_eq_false_iff_not] at valid
  have high : hi.bounds.isEmpty = false := Bool.eq_false_iff.mpr (by intro empty; exact valid (Or.inr (Or.inl empty)))
  refine ⟨high, ?_⟩
  simp only [Integer.Interval.isEmpty, decide_eq_false_iff_not] at low high
  apply decide_eq_true
  change _ ∧ _ ∧ _ ∧ (_ ∨ (_ ∧ _))
  simp only [BindingInfo.objectBounds, StringObjectBounds.Bounds.length]
  omega

theorem integer_source_fields {text : Source} (g : Grammar text IntegerOperand) (origin : ReadEffects.Context)
    (bodies : Bodies) (flow : Flow) {p v} (bound : p ≤ text.length + 1)
    (positive : (integerResult origin bodies flow (g.read p)).after ≠ 0)
    (seen : IntegerAt g origin bodies flow p v (integerResult origin bodies flow (g.read p))) :
    let raw := integerResult origin bodies flow (g.read p)
    raw.isStatic = v.value.term.sourceStatic origin.names.scalarNames ∧ raw.operands = v.value.term.readCount := by
  have found := (g.recognizes bound).mpr seen.source
  by_cases bad : v.after = 0 ∨ v.value.term.readCount > ScalarExpression.maxOperands
  · exact False.elim (positive (by rw [found, integerResult, ite_eq_left bad]; rfl))
  have raw := integerResult_read origin bodies flow v _ (fun h => bad (Or.inl h))
    (Nat.le_of_not_gt (fun h => bad (Or.inr h))) seen.inferred
  dsimp only
  rw [found, raw]
  exact ⟨rfl, rfl⟩

/-- A disallowed written endpoint rejects its physical slice for every
cursor, interval and operand count, including a dynamic singleton. -/
theorem rejects_slice_endpoints {text : Source} {ctx : ParseContext} {p : Nat} {lo hi : FullResult}
    {a b : IntegerOperand} (after : Nat) (info : BindingInfo)
    (lower : lo.isStatic = a.sourceStatic ctx.scalarNames) (upper : hi.isStatic = b.sourceStatic ctx.scalarNames)
    (bad : sliceEndpointsAllowed text ctx p a b = false) : rejectsSlice text ctx p after info lo hi = true := by
  have guarded : ((!lo.isStatic || !hi.isStatic) && guardedAt text ctx.contextFirst p 0 false false) = true := by
    simpa only [sliceEndpointsAllowed, Bool.not_eq_false', ← lower, ← upper] using bad
  exact decide_eq_true (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl guarded)))))

private theorem element_bounds {p following info lo}
    (low : lo.bounds.isEmpty = false) (valid : rejectsElement p following info lo = false) :
    StringIndexing.indexCheck info.firstIndex (BindingInfo.objectBounds info).length lo.bounds = true := by
  simp only [rejectsElement, decide_eq_false_iff_not] at valid
  simp only [Integer.Interval.isEmpty, decide_eq_false_iff_not] at low
  apply decide_eq_true
  change _ ∧ _ ∧ _
  simp only [BindingInfo.objectBounds, StringObjectBounds.Bounds.length]
  omega

private theorem slice_reads (origin : ReadEffects.Context) (target after : Nat) (lo hi : Initializers.Component IntegerOperand) :
    textReads origin ((TextReading.slice target lo hi).parsed after) =
      unionReads (ReadEffects.complete origin (.integer lo.term) lo.parsed.value.entries)
        (ReadEffects.complete origin (.integer hi.term) hi.parsed.value.entries) := by
  simp only [textReads, TextReading.parsed, TextReading.slice, ReadEffects.text, componentEntries, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_append, collectReads_append, ReadEffects.complete, ReadEffects.actual]
  rw [unionReads_assoc, ← unionReads_assoc _ _ (collectReads _), unionReads_comm
    (ReadEffects.integer origin hi.term) (collectReads _), unionReads_assoc, unionReads_assoc]

theorem slice_leaf {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) (p : Nat) (bound : p ≤ text.length + 1)
    (noQuote : (literalAt text (skipAt text p)).after = 0)
    (positive : (read text origin.names p false (fun i => integerResult origin bodies flow (g.read i))).after ≠ 0) :
    ∃ v, OriginalLeaf origin.names g origin bodies flow .string p v
      (read text origin.names p false (fun i => integerResult origin bodies flow (g.read i))) := by
  let ctx := origin.names
  let h := headAt text ctx p
  let integer := fun i => integerResult origin bodies flow (g.read i)
  let lo := integer h.start
  let mid := fixedAfter text lo.after ".." false
  let hi := integer mid
  let stop := fixedAfter text hi.after ")" false
  change (read text ctx p false integer).after ≠ 0 at positive
  unfold NativeText.IndexedAtom.read at positive
  dsimp only at positive
  split at positive
  · exact False.elim (positive rfl)
  rename_i ready
  split at positive
  · exact False.elim (positive rfl)
  rename_i low
  simp only [Bool.false_eq_true, ↓reduceIte] at positive
  split at positive
  · exact False.elim (positive rfl)
  rename_i delimiter
  split at positive
  · exact False.elim (positive rfl)
  rename_i accept
  split at positive
  · exact False.elim (positive rfl)
  rename_i fits
  have present : lo.after ≠ 0 := fun missing => low (Or.inl missing)
  have loOk : lo.bounds.isEmpty = false := Bool.eq_false_iff.mpr (fun empty => low (Or.inr empty))
  have finish : stop ≠ 0 := positive
  have hiPos : hi.after ≠ 0 := by intro zero; exact finish (by simp [stop, zero, fixedAfter])
  obtain ⟨name, headRead⟩ := index_head bound (Bool.eq_false_iff.mpr ready)
  have accepted : rejectsSlice text ctx p stop name.info lo hi = false := by rw [headRead.row]; exact Bool.eq_false_iff.mpr accept
  obtain ⟨hiOk, bounds⟩ := slice_bounds loOk accepted
  have opening := (ScalarExpression.symbolAt_iff.mp headRead.openAt).1
  have startBound := (symbol_extent (name.source.extent bound).2 headRead.openAt).2
  obtain ⟨l, lowAt⟩ := integer_at g origin bodies flow startBound present
  have range : PunctuationAt text l.after ".." mid := (punctuation_iff (by decide)).mpr
    ⟨by change fixedAfter text l.after ".." false = fixedAfter text lo.after ".." false; rw [lowAt.cursor], delimiter⟩
  have midBound := (rangeAfter_extent (g.bounds startBound lowAt.source).2 range).2
  obtain ⟨u, highAt⟩ := integer_at g origin bodies flow midBound hiPos
  have allowed : sliceEndpointsAllowed text ctx p l.value.term u.value.term = true := by
    cases valid : sliceEndpointsAllowed text ctx p l.value.term u.value.term with
    | true => rfl
    | false =>
      have a := (integer_source_fields g origin bodies flow startBound present lowAt).1
      have b := (integer_source_fields g origin bodies flow midBound hiPos highAt).1
      have impossible := (rejects_slice_endpoints stop name.info a b valid).symm.trans accepted
      contradiction
  have close : SymbolAt text u.after 41 stop := symbol_of_fixed (word := ")") (by decide) (by decide)
    (g.bounds midBound highAt.source).2 (by change fixedAfter text u.after ")" false = fixedAfter text hi.after ")" false; rw [highAt.cursor]) finish
  have mark : GroupScan.contains text h.start .indexRange = true  := by
    cases chosen : GroupScan.contains text h.start .indexRange with
    | false => exact False.elim (headRead.mark chosen)
    | true => rfl
  have native : read text ctx p false integer = sliceResult h.target stop lo hi := by
    simp only [NativeText.IndexedAtom.read, ite_eq_right ready, ite_eq_right low, Bool.false_eq_true, ↓reduceIte, ite_eq_right delimiter,
      ite_eq_right accept, ite_eq_right fits]
    rfl
  change ∃ _, OriginalLeaf _ _ _ _ _ _ _ _ (read text ctx p false integer)
  rw [native]
  let a : Initializers.Component IntegerOperand := ⟨h.start, l⟩
  let b : Initializers.Component IntegerOperand := ⟨mid, u⟩
  refine ⟨(TextReading.slice name.target a b).parsed stop, ?_, rfl, ?_, ?_⟩
  · change ∃ head, stringHead text ctx p = some head ∧ head.At g _
    have opened : fixedAfter text name.after "(" false ≠ 0 := by
      rw [NativeText.ImageAtom.fixed_of_symbol (by decide) (by decide) headRead.openAt]
      exact (ScalarExpression.symbolAt_iff.mp headRead.openAt).2
    have symbol := ScalarExpression.symbolAt_iff.mp headRead.openAt
    have valid : name.info.dynamic = false ∧ (headAt text ctx p).start ≠ 0 ∧ GroupScan.contains text (headAt text ctx p).start .indexRange = true :=
      ⟨headRead.fixed, symbol.2, mark⟩
    rw [stringHead, dite_eq_right (missing_literal noQuote)]
    simp only [headRead.found, dite_eq_left headRead.string, dite_eq_right opened, opening,
      dite_eq_left valid]
    exact ⟨_, rfl, l, lowAt.source, mid, range, u, highAt.source, stop, close, allowed, rfl⟩
  · rw [slice_reads]
    change unionReads lo.reads hi.reads = _
    rw [lowAt.mask, highAt.mask]
    rfl
  · intro checker covered
    have lc := capture_full lowAt loOk (covered a List.mem_cons_self)
    have hc := capture_full highAt hiOk (covered b (List.mem_cons_of_mem _ List.mem_cons_self))
    have base : (TextNames.ofBindings ctx.names).fixed name.target = some (BindingInfo.objectBounds name.info) := by
      simp [TextNames.fixed, TextNames.ofBindings, name.source.typed, headRead.fixed]
    change ((TextTerm.slice name.target l.value.term u.value.term).check (TextNames.ofBindings ctx.names) (callerAt ctx) checker flow).map _ = _
    change captureInteger checker flow .full l.value.term = some lo.bounds at lc
    change captureInteger checker flow .full u.value.term = some hi.bounds at hc
    change StringIndexing.sliceCheck (BindingInfo.objectBounds name.info).first (BindingInfo.objectBounds name.info).length lo.bounds hi.bounds = true at bounds
    simp only [TextTerm.check, base, Bind.bind, Option.bind, lc, hc, bounds, ↓reduceIte, Option.map_some]
    rfl

theorem value_leaf {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) (p : Nat) (bound : p ≤ text.length + 1) (names : NamesBoundsValid origin.names.names)
    (positive : (NativeText.ValueAtom.read text origin.names p (fun i => integerResult origin bodies flow (g.read i))).after ≠ 0)
    (capacity : (NativeText.ValueAtom.read text origin.names p (fun i => integerResult origin bodies flow (g.read i))).staticLength ≤ maxSourceLength) :
    ∃ v, OriginalLeaf origin.names g origin bodies flow .string p v
      (NativeText.ValueAtom.read text origin.names p (fun i => integerResult origin bodies flow (g.read i))) := by
  let ctx := origin.names
  let h := headAt text ctx p
  let integer := fun i => integerResult origin bodies flow (g.read i)
  let quoted := literalAt text h.first
  let raw := NativeText.ValueAtom.read text ctx p integer
  change raw.after ≠ 0 at positive
  change raw.staticLength ≤ maxSourceLength at capacity
  change ∃ v, OriginalLeaf ctx g origin bodies flow .string p v raw
  by_cases quote : quoted.after ≠ 0
  · have native : raw = ⟨quoted, noReads⟩ := by
      simp only [raw, NativeText.ValueAtom.read, NativeText.ValueAtom.choose, NativeText.ValueAtom.branches,
        NativeText.ValueAtom.Branches.select, NativeText.ValueAtom.Guard.test, ← show h = headAt text ctx p from rfl,
        ← show quoted = literalAt text h.first from rfl, decide_eq_true_eq, ite_eq_left quote]
    rw [native] at capacity ⊢
    exact OriginalLeaf.of_all bound (fun checker => quoted_leaf g origin checker flow p quote capacity)
  · have absent := Classical.not_not.mp quote
    by_cases slice : h.target ≠ 0 ∧ h.info.isCharacter = false ∧ h.start ≠ 0
    · have native : raw = NativeText.IndexedAtom.read text ctx p false integer := by
        simp only [raw, NativeText.ValueAtom.read, NativeText.ValueAtom.choose, NativeText.ValueAtom.branches,
          NativeText.ValueAtom.Branches.select, NativeText.ValueAtom.Guard.test, ← show h = headAt text ctx p from rfl,
          ← show quoted = literalAt text h.first from rfl, decide_eq_true_eq, ite_eq_right quote, ite_eq_left slice]
      rw [native] at positive ⊢
      exact slice_leaf origin g bodies flow p bound absent positive
    · by_cases named : h.target ≠ 0 ∧ h.info.isCharacter = false ∧ ScalarExpression.lookup text ctx.scalarNames h.first h.after = 0
      · have native : raw = NativeText.ValueAtom.reference h := by
          simp only [raw, NativeText.ValueAtom.read, NativeText.ValueAtom.choose, NativeText.ValueAtom.branches,
            NativeText.ValueAtom.Branches.select, NativeText.ValueAtom.Guard.test, ← show h = headAt text ctx p from rfl,
            ← show quoted = literalAt text h.first from rfl, decide_eq_true_eq, ite_eq_right quote, ite_eq_right slice, ite_eq_left named]
        have plain : h.start = 0 := Classical.byContradiction (fun openParen => slice ⟨named.1, named.2.1, openParen⟩)
        rw [native]
        exact OriginalLeaf.of_all bound (fun checker => string_name_leaf g origin checker flow p names absent named.2.1 named.1 plain named.2.2)
      · have native : raw = NativeText.ImageAtom.read text ctx p integer := by
          simp only [raw, NativeText.ValueAtom.read, NativeText.ValueAtom.choose, NativeText.ValueAtom.branches,
            NativeText.ValueAtom.Branches.select, NativeText.ValueAtom.Guard.test, ← show h = headAt text ctx p from rfl,
            ← show quoted = literalAt text h.first from rfl, decide_eq_true_eq, ite_eq_right quote, ite_eq_right slice, ite_eq_right named]
        rw [native] at positive ⊢
        exact image_leaf origin g bodies flow p absent named positive

/-- The same physical index read supplies the Character result and the
assignment address. Both views retain the native lower bound, integer
occurrence table and original closing delimiter. -/
structure ElementTargetAt {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) (p : Nat) (name : ResolvedTextName text origin.names p)
    (c : Initializers.Component IntegerOperand) (lo : FullResult) (stop : Nat) : Prop where
  head : IndexHeadAt (text := text) origin.names p name true
  start : c.start = (headAt text origin.names p).start
  index : IntegerAt g origin bodies flow c.start c.parsed lo
  nonempty : lo.bounds.isEmpty = false
  bounds : StringIndexing.indexCheck name.info.firstIndex (BindingInfo.objectBounds name.info).length lo.bounds = true
  closing : SymbolAt text c.parsed.after 41 stop
  native : NativeText.IndexedAtom.read text origin.names p true (fun i => integerResult origin bodies flow (g.read i)) =
    elementResult (headAt text origin.names p).target stop lo

theorem element_target {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) (p : Nat) (bound : p ≤ text.length + 1)
    (positive : (NativeText.IndexedAtom.read text origin.names p true (fun i => integerResult origin bodies flow (g.read i))).after ≠ 0) :
    ∃ name c lo stop, ElementTargetAt origin g bodies flow p name c lo stop := by
  let ctx := origin.names
  let h := headAt text ctx p
  let integer := fun i => integerResult origin bodies flow (g.read i)
  let lo := integer h.start
  let stop := fixedAfter text lo.after ")" false
  change (NativeText.IndexedAtom.read text ctx p true integer).after ≠ 0 at positive
  unfold NativeText.IndexedAtom.read at positive
  dsimp only at positive
  split at positive
  · exact False.elim (positive rfl)
  rename_i ready
  split at positive
  · exact False.elim (positive rfl)
  rename_i low
  simp only [↓reduceIte] at positive
  split at positive
  · exact False.elim (positive rfl)
  rename_i accept
  have present : lo.after ≠ 0 := fun zero => low (Or.inl zero)
  have nonempty : lo.bounds.isEmpty = false := Bool.eq_false_iff.mpr (fun e => low (Or.inr e))
  have finish : stop ≠ 0 := positive
  obtain ⟨name, headRead⟩ := index_head bound (Bool.eq_false_iff.mpr ready)
  have accepted : rejectsElement p stop name.info lo = false := by rw [headRead.row]; exact Bool.eq_false_iff.mpr accept
  have bounds := element_bounds nonempty accepted
  have startBound := (symbol_extent (name.source.extent bound).2 headRead.openAt).2
  obtain ⟨index, readIndex⟩ := integer_at g origin bodies flow startBound present
  have close : SymbolAt text index.after 41 stop := symbol_of_fixed (word := ")") (by decide) (by decide)
    (g.bounds startBound readIndex.source).2 (by change fixedAfter text index.after ")" false = fixedAfter text lo.after ")" false; rw [readIndex.cursor]) finish
  have native : NativeText.IndexedAtom.read text ctx p true integer = elementResult h.target stop lo := by
    simp only [NativeText.IndexedAtom.read, ite_eq_right ready, ite_eq_right low, ↓reduceIte, ite_eq_right accept]
    rfl
  exact ⟨name, ⟨h.start, index⟩, lo, stop, headRead, rfl, readIndex, nonempty, bounds, close, native⟩

/-- The element reader supplies its actual mutable or immutable prefix, the
original index expression, the checked index range and its full read mask. -/
theorem element_leaf {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) (p : Nat) (bound : p ≤ text.length + 1)
    (noQuote : characterLiteralAfter text (skipAt text p) = 0)
    (positive : (NativeText.IndexedAtom.read text origin.names p true (fun i => integerResult origin bodies flow (g.read i))).after ≠ 0) :
    ∃ v, OriginalLeaf origin.names g origin bodies flow .character p v
      (NativeText.IndexedAtom.read text origin.names p true (fun i => integerResult origin bodies flow (g.read i))) := by
  let h := headAt text origin.names p
  let integer := fun i => integerResult origin bodies flow (g.read i)
  obtain ⟨name, ⟨start, index⟩, lo, stop, headRead, atHead, readIndex, nonempty, bounds, close, native⟩ :=
    element_target origin g bodies flow p bound positive
  change start = h.start at atHead
  subst start
  change IntegerAt g origin bodies flow h.start index lo at readIndex
  change SymbolAt text index.after 41 stop at close
  have opening := ScalarExpression.symbolAt_iff.mp headRead.openAt
  have mark : GroupScan.contains text h.start .indexRange = false := Bool.eq_false_iff.mpr headRead.mark
  change ∃ _, OriginalLeaf _ _ _ _ _ _ _ _ (NativeText.IndexedAtom.read text origin.names p true integer)
  rw [native]
  let c : Initializers.Component IntegerOperand := ⟨h.start, index⟩
  refine ⟨(TextReading.element name.target c).parsed stop, ?_, rfl, ?_, ?_⟩
  · change ∃ head, characterHead text origin.names p = some head ∧ head.At g _
    have valid : name.info.dynamic = false ∧ (headAt text origin.names p).start ≠ 0 ∧ GroupScan.contains text (headAt text origin.names p).start .indexRange = false :=
      ⟨headRead.fixed, opening.2, mark⟩
    simp only [characterHead, noQuote, ne_self_iff_false, ↓reduceDIte, headRead.found, Bind.bind, Option.bind,
      headRead.string, Bool.false_eq_true, opening.1, dite_eq_left valid]
    exact ⟨_, rfl, index, readIndex.source, stop, close, rfl⟩
  · change lo.reads = _
    rw [readIndex.mask]
    simp only [textReads, TextReading.parsed, TextReading.element, ReadEffects.text, componentEntries, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, ReadEffects.complete, ReadEffects.actual, c, Initializers.Component.term]
  · intro checker covered
    have captured := capture_full readIndex nonempty (covered c List.mem_cons_self)
    have base : (TextNames.ofBindings origin.names.names).fixed name.target = some (BindingInfo.objectBounds name.info) := by
      simp [TextNames.fixed, TextNames.ofBindings, name.source.typed, headRead.fixed]
    change captureInteger checker flow .full index.value.term = some lo.bounds at captured
    change StringIndexing.indexCheck (BindingInfo.objectBounds name.info).first (BindingInfo.objectBounds name.info).length lo.bounds = true at bounds
    change ((TextTerm.characterAt name.target index.value.term).check (TextNames.ofBindings origin.names.names) (callerAt origin.names) checker flow).map _ = _
    simp only [TextTerm.check, base, Bind.bind, Option.bind, captured, bounds, ↓reduceIte, Option.map_some]
    rfl

end Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement
