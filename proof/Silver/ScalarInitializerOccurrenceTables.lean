module

public import Silver.ScalarInitializerOriginalComponents

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence

/-- A component's native source window, translated into its original unit. -/
def Component.Covers (c : Component α) (file : OriginalFile) (site : Site) : Prop :=
  site.unit = file.kind ∧ (file.site ⟨c.start, c.parsed.after⟩).span.first ≤ site.span.first ∧
    site.span.first < site.span.after ∧ site.span.after ≤ (file.site ⟨c.start, c.parsed.after⟩).span.after

private theorem covered_nested {file : OriginalFile} {c : Component α} {outer inner : Site}
    (covered : c.Covers file outer) (nested : inner.Nested outer) : c.Covers file inner :=
  ⟨nested.1.trans covered.1, Nat.le_trans covered.2.1 (Nat.le_of_lt nested.2.1), nested.2.2.1,
    Nat.le_trans nested.2.2.2 covered.2.2.2⟩

private theorem either_before {r : α → α → Prop} {xs : List α} (ordered : xs.Pairwise r)
    {c d : α} (cm : c ∈ xs) (dm : d ∈ xs) : c = d ∨ r c d ∨ r d c := by
  induction xs with
  | nil => cases cm
  | cons h t ih =>
    obtain ⟨first, later⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp cm with rfl | ct
    · rcases List.mem_cons.mp dm with rfl | dt
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (first _ dt))
    · rcases List.mem_cons.mp dm with rfl | dt
      · exact Or.inr (Or.inr (first _ ct))
      · exact ih later ct dt

private theorem covers_disjoint {file : OriginalFile} {c d : Component α} {site : Site}
    (separated : c.parsed.after ≤ d.start) (left : c.Covers file site) (right : d.Covers file site) : False := by
  have gap : (file.site ⟨c.start, c.parsed.after⟩).span.after ≤ (file.site ⟨d.start, d.parsed.after⟩).span.first :=
    Nat.sub_le_sub_right separated _
  exact Nat.not_lt_of_ge (Nat.le_trans left.2.2.2 (Nat.le_trans gap right.2.1)) left.2.2.1

theorem component_lookup {file : OriginalFile} {caller : Caller} {embed : α → ExpressionActual}
    {cs : List (Component α)} (original : ∀ c ∈ cs, Mixed.Facts file caller embed c.start c.parsed)
    (ordered : cs.Pairwise (fun c d => c.parsed.after ≤ d.start)) {c : Component α} (member : c ∈ cs)
    {k : Key} (covered : c.Covers file k.site) :
    Occurrence.lookup c.parsed.value.entries k = Occurrence.lookup (componentEntries cs) k := by
  have componentUnique := (original c member).unique
  have totalUnique := component_tables_unique original ordered
  cases single : Occurrence.lookup c.parsed.value.entries k with
  | some e =>
    obtain ⟨present, key⟩ := (lookup_unique_iff componentUnique).mp single
    exact ((lookup_unique_iff totalUnique).mpr ⟨List.mem_flatMap.mpr ⟨c, member, present⟩, key⟩).symm
  | none =>
    cases total : Occurrence.lookup (componentEntries cs) k with
    | none => rfl
    | some e =>
      obtain ⟨present, key⟩ := (lookup_unique_iff totalUnique).mp total
      obtain ⟨d, dm, listed⟩ := List.mem_flatMap.mp present
      have inside : d.Covers file k.site := key ▸ (original d dm).inside e listed
      rcases either_before ordered member dm with rfl | left | right
      · have found := (lookup_unique_iff componentUnique).mpr ⟨listed, key⟩
        change Occurrence.lookup c.parsed.value.entries k = some e at found
        rw [single] at found; cases found
      · exact False.elim (covers_disjoint left covered inside)
      · exact False.elim (covers_disjoint right inside covered)

private theorem within_window {file : OriginalFile} {c : Component α} {outer : Key} (window : c.Covers file outer.site)
    (actual : Payload β) {a b : σ → Key → Option γ}
    (agree : ∀ k, c.Covers file k.site → ∀ x, a x k = b x k) :
    withinActual outer actual a = withinActual outer actual b := by
  funext x child
  unfold withinActual
  split
  · rename_i inside
    exact agree child (covered_nested window inside.1) x
  · rfl

/-- Adding source-disjoint sibling tables preserves every nested argument
lookup, including absent keys. This applies throughout the original call
recursion and at each reached short-circuit flow. -/
private theorem call_in_window {file : OriginalFile} {c : Component α} {a b : List (Occurrence.Entry β)}
    (lookupEq : ∀ k, c.Covers file k.site → Occurrence.lookup a k = Occurrence.lookup b k)
    (ops : Operations β) (static reached : Bodies) (fuel : Nat) :
    (∀ k, c.Covers file k.site → ∀ flow, check ops a static fuel flow k = check ops b static fuel flow k) ∧
    (∀ k, c.Covers file k.site → ∀ state, evaluate ops a reached fuel state k = evaluate ops b reached fuel state k) := by
  induction fuel with
  | zero => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | succ fuel ih =>
    constructor
    · intro k inside flow
      have inputs (actual : Payload β) := within_window inside actual ih.1
      simp only [check, resolve, lookupEq k inside, inputs]
    · intro k inside state
      have inputs (actual : Payload β) := within_window inside actual ih.2
      simp only [evaluate, resolve, lookupEq k inside, inputs]

def SameCalls (keys : List Key) (a b : σ → Key → Option γ) : Prop :=
  ∀ k ∈ keys, ∀ x, a x k = b x k

private theorem same_left {left right : List Key} {a b : σ → Key → Option γ} (same : SameCalls (left ++ right) a b) :
    SameCalls left a b := fun k m => same k (List.mem_append_left _ m)

private theorem same_right {left right : List Key} {a b : σ → Key → Option γ} (same : SameCalls (left ++ right) a b) :
    SameCalls right a b := fun k m => same k (List.mem_append_right _ m)

theorem component_calls {file : OriginalFile} {caller : Caller} {embed : α → ExpressionActual}
    {cs : List (Component α)} (original : ∀ c ∈ cs, Mixed.Facts file caller embed c.start c.parsed)
    (ordered : cs.Pairwise (fun c d => c.parsed.after ≤ d.start)) {c : Component α} (member : c ∈ cs)
    (ops : Operations ExpressionActual) (static reached : Bodies) :
    SameCalls (embed c.term).calls (checkAt ops c.parsed.value.entries static) (checkAt ops (componentEntries cs) static) ∧
    SameCalls (embed c.term).calls (evaluateAt ops c.parsed.value.entries reached) (evaluateAt ops (componentEntries cs) reached) := by
  have eq := fun (k : Key) (covered : c.Covers file k.site) => component_lookup original ordered member covered
  have cover (k : Key) (used : k ∈ (embed c.term).calls) : c.Covers file k.site := by
    obtain ⟨e, listed, key⟩ := (original c member).calls k used
    exact key ▸ (original c member).inside e listed
  exact ⟨fun k used => (call_in_window eq ops static reached (k.site.width + 1)).1 k (cover k used),
    fun k used => (call_in_window eq ops static reached (k.site.width + 1)).2 k (cover k used)⟩

theorem integer_calls_congr {a b : Checker} {ea eb : Evaluator} (t : IntegerOperand)
    (checks : SameCalls t.calls a b) (runs : SameCalls t.calls ea eb) (flow : Predicate.Flow) (state : State) :
    t.infer a flow = t.infer b flow ∧ t.evaluate ea state = t.evaluate eb state := by
  induction t with
  | existing => exact ⟨rfl, rfl⟩
  | call k =>
    simp only [IntegerOperand.infer, IntegerOperand.evaluate, checks k List.mem_cons_self flow, runs k List.mem_cons_self state, and_self]
  | indexed array index ih =>
    have same := ih checks runs
    simp only [IntegerOperand.infer, IntegerOperand.evaluate, same.1, same.2, and_self]
  | unary op t ih =>
    have same := ih checks runs
    simp only [IntegerOperand.infer, IntegerOperand.evaluate, same.1, same.2, and_self]
  | binary op l r il ir =>
    have left := il (same_left checks) (same_left runs)
    have right := ir (same_right checks) (same_right runs)
    simp only [IntegerOperand.infer, IntegerOperand.evaluate, left.1, left.2, right.1, right.2, and_self]

private theorem same_text_operand {t : TextTerm} {operand : IntegerOperand} {a b : σ → Key → Option γ}
    (same : SameCalls t.calls a b) (member : operand ∈ t.integerOperands) : SameCalls operand.calls a b :=
  fun key used => same key (List.mem_flatMap.mpr ⟨operand, member, used⟩)

theorem text_calls_congr (names : TextNames) (caller : Caller) {a b : Checker} {ea eb : Evaluator}
    (t : TextTerm) (checks : SameCalls t.calls a b) (runs : SameCalls t.calls ea eb)
    (flow : Predicate.Flow) (store : TextStore) (state : State) :
    t.inferLength names caller a flow = t.inferLength names caller b flow ∧
      t.evaluateBytes store ea state = t.evaluateBytes store eb state := by
  induction t with
  | literal | reference | argument => exact ⟨rfl, rfl⟩
  | image operand =>
    have member : operand ∈ (TextTerm.image operand).integerOperands := List.mem_cons_self
    have values := integer_calls_congr operand (same_text_operand checks member) (same_text_operand runs member) flow state
    simp only [TextTerm.inferLength, TextTerm.evaluateBytes, TextTerm.evaluate, values.1, values.2, and_self]
  | characterAt target operand =>
    have member : operand ∈ (TextTerm.characterAt target operand).integerOperands := List.mem_cons_self
    have values := integer_calls_congr operand (same_text_operand checks member) (same_text_operand runs member) flow state
    simp only [TextTerm.inferLength, TextTerm.evaluateBytes, TextTerm.check, captureInteger, TextTerm.evaluate,
      values.1, values.2, and_self]
  | slice target lo hi =>
    have lower : lo ∈ (TextTerm.slice target lo hi).integerOperands := List.mem_cons_self
    have upper : hi ∈ (TextTerm.slice target lo hi).integerOperands := List.mem_cons_of_mem _ List.mem_cons_self
    have l := integer_calls_congr lo (same_text_operand checks lower) (same_text_operand runs lower) flow state
    have r := integer_calls_congr hi (same_text_operand checks upper) (same_text_operand runs upper) flow state
    simp only [TextTerm.inferLength, TextTerm.evaluateBytes, TextTerm.check, captureInteger, TextTerm.evaluate,
      l.1, l.2, r.1, r.2, and_self]
  | concatenate l r il ir =>
    simp only [TextTerm.calls, TextTerm.integerOperands, List.flatMap_append] at checks runs
    have left := il (same_left checks) (same_left runs)
    have right := ir (same_right checks) (same_right runs)
    simp only [TextTerm.inferLength, TextTerm.evaluateBytes, left.1, left.2, right.1, right.2, and_self]

theorem boolean_calls_congr (caller : Caller) {a b : Checker} {ea eb : Evaluator} (t : BooleanOperand)
    (checks : SameCalls t.calls a b) (runs : SameCalls t.calls ea eb) (flow : Predicate.Flow) (state : State) :
    t.analyze caller a flow = t.analyze caller b flow ∧ t.evaluate ea state = t.evaluate eb state := by
  induction t generalizing flow with
  | existing => exact ⟨rfl, rfl⟩
  | call k => simp only [BooleanOperand.analyze, BooleanOperand.evaluate, checks k List.mem_cons_self flow,
      runs k List.mem_cons_self state, and_self]
  | scalarCompare op l r =>
    have left := integer_calls_congr l (same_left checks) (same_left runs) flow state
    have right := integer_calls_congr r (same_right checks) (same_right runs) flow state
    simp only [BooleanOperand.analyze, BooleanOperand.evaluate, left.1, left.2, right.1, right.2, and_self]
  | textCompare rel =>
    have left := text_calls_congr rel.names caller rel.left (same_left checks) (same_left runs)
      flow (rel.names.byteStore state.values) state
    have right := text_calls_congr rel.names caller rel.right (same_right checks) (same_right runs)
      flow (rel.names.byteStore state.values) state
    simp only [BooleanOperand.analyze, BooleanOperand.evaluate, TextRelation.analyze, TextRelation.evaluate,
      left.1, left.2, right.1, right.2, and_self]
  | indexed array idx =>
    have same := integer_calls_congr idx checks runs flow state
    simp only [BooleanOperand.analyze, BooleanOperand.evaluate, same.1, same.2, and_self]
  | grouped t ih => exact ih checks runs flow
  | negated t ih =>
    have same := ih checks runs flow
    simp only [BooleanOperand.analyze, BooleanOperand.evaluate, same.1, same.2, and_self]
  | shortCircuit reachesOn l r il ir =>
    have left := il (same_left checks) (same_left runs) flow
    have right (next : Predicate.Flow) := ir (same_right checks) (same_right runs) next
    simp only [BooleanOperand.analyze, BooleanOperand.evaluate, left.1, left.2, fun next => (right next).1, (right flow).2, and_self]
  | eager op l r il ir =>
    have left := il (same_left checks) (same_left runs) flow
    have right := ir (same_right checks) (same_right runs) flow
    simp only [BooleanOperand.analyze, BooleanOperand.evaluate, left.1, left.2, right.1, right.2, and_self]

/-- Component-wise native checks and evaluations may use just that parsed
operand's table. The joint ordered row returns exactly the same results. -/
theorem integer_component_results {file : OriginalFile} {caller : Caller} {cs : List (Component IntegerOperand)}
    (original : ∀ c ∈ cs, Mixed.Facts file caller ExpressionActual.integer c.start c.parsed)
    (ordered : cs.Pairwise (fun c d => c.parsed.after ≤ d.start)) {c : Component IntegerOperand} (member : c ∈ cs)
    (static reached : Bodies) (flow : Predicate.Flow) (state : State) :
    let ops := expressionActualOps caller
    c.term.infer (checkAt ops c.parsed.value.entries static) flow = c.term.infer (checkAt ops (componentEntries cs) static) flow ∧
    c.term.evaluate (evaluateAt ops c.parsed.value.entries reached) state = c.term.evaluate (evaluateAt ops (componentEntries cs) reached) state := by
  have calls := component_calls original ordered member (expressionActualOps caller) static reached
  exact integer_calls_congr _ calls.1 calls.2 flow state

theorem boolean_component_results {file : OriginalFile} {caller : Caller} {cs : List (Component BooleanOperand)}
    (original : ∀ c ∈ cs, Mixed.Facts file caller ExpressionActual.boolean c.start c.parsed)
    (ordered : cs.Pairwise (fun c d => c.parsed.after ≤ d.start)) {c : Component BooleanOperand} (member : c ∈ cs)
    (static reached : Bodies) (flow : Predicate.Flow) (state : State) :
    let ops := expressionActualOps caller
    c.term.analyze caller (checkAt ops c.parsed.value.entries static) flow =
      c.term.analyze caller (checkAt ops (componentEntries cs) static) flow ∧
    c.term.evaluate (evaluateAt ops c.parsed.value.entries reached) state = c.term.evaluate (evaluateAt ops (componentEntries cs) reached) state := by
  have calls := component_calls original ordered member (expressionActualOps caller) static reached
  exact boolean_calls_congr caller _ calls.1 calls.2 flow state

end Silver.ScalarFunctions.Initializers
