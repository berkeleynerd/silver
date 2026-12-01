module

public import Silver.ScalarProcedureCallNativeDispatch
public import Silver.ScalarArrayAssignmentOperands
public import Silver.ScalarCallProcedurePayload

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Compose Predicate PackageBindings ScalarReadEffects ApplicationPackages

abbrev Sources := ArrayWriteNative.Sources

noncomputable def originalRead {file : OriginalFile} (s : Sources file) : ReadInput :=
  fun ctx p facts catalog formal policy initials =>
    NativeInput.implementation.eval (NativeInput.callsAt file ctx catalog policy facts (s.model initials ctx)
      (s.bodies catalog) (s.lengths initials ctx)) formal p

noncomputable def originalArgument {file : OriginalFile} (s : Sources file) (c : Site)
    (p : Nat) (f : ProcedureBindings.Formal) :=
  NativeInput.readAt file c.ctx c.catalog NativeInput.ordinary c.before.scan.facts
    (s.model [] c.ctx) (s.bodies c.catalog) (s.lengths [] c.ctx) (procedureInputFormal f) p

attribute [local irreducible] NativeInput.readAt NativeInput.callsAt ReadEffects.complete reachedSource

theorem original_input {file : OriginalFile} (s : Sources file) {c : Site} {p f}
    (bounded : p ≤ file.prefixBytes.length + 1) (input : f.mode = .input)
    (positive : (payloadBody.eval c (originalRead s) p f).after ≠ 0) :
    ∃ a, originalArgument s c p f = some a ∧ p < a.after ∧ a.after ≤ file.prefixBytes.length + 1 ∧
      payloadBody.eval c (originalRead s) p f =
        {first := p, after := a.after, reads := (ReadEffects.complete ⟨c.ctx, c.catalog, none⟩ a.value.term a.value.nested).stateReads} := by
  let value := c.input (originalRead s) p f NativeInput.ordinary
  obtain ⟨present, row⟩ := input_rows input positive
  have projection : value = NativeInput.projected ⟨c.ctx, c.catalog, none⟩ (originalArgument s c p f) :=
    NativeInput.reached_projection bounded
  cases parsed : originalArgument s c p f with
  | none =>
    rw [parsed] at projection
    have zero := congrArg NativeInput.Result.after projection
    exact False.elim (present zero)
  | some a =>
    rw [parsed] at projection
    have same : value = NativeInput.parsedResult ⟨c.ctx, c.catalog, none⟩ a := projection
    let readers := reachedSource file c.ctx c.catalog NativeInput.ordinary.mask (s.model [] c.ctx) (s.bodies c.catalog) (s.lengths [] c.ctx)
    let grammar := reachedInputs file c.ctx NativeInput.ordinary.mask c.before.scan.facts (s.model [] c.ctx)
      (s.bodies c.catalog) (readers.integer .allElements c.before.scan.facts) (readers.condition .allElements)
    have read : grammar.read (procedureInputFormal f) p = some a := by
      unfold originalArgument NativeInput.readAt at parsed
      exact parsed
    have span := grammar.bounds bounded ((grammar.recognizes _ _ _ bounded).mp read)
    change payloadBody.eval c (originalRead s) p f = {first := p, after := value.after, reads := value.reads.stateReads} at row
    rw [same] at row
    exact ⟨a, rfl, span.1, span.2, row⟩

theorem target_span {c : Site} {p f} (bounded : p ≤ c.text.bytes.length + 1) (present : (c.target p f).after ≠ 0) :
    p < (c.target p f).after ∧ (c.target p f).after ≤ c.text.bytes.length + 1 := by
  refine ⟨?_, procedureTargetActual_after_bound ..⟩
  have start := (ScalarExpression.skip_bounds c.text.bytes p bounded).1
  have name := Expressions.model_name_advances c.text.bytes (skipAt c.text.bytes p)
  unfold Site.target procedureTargetActual at present ⊢
  dsimp only at present ⊢
  split at present
  · exact False.elim (present rfl)
  · rename_i valid
    rw [ite_eq_right valid]
    split at present <;> rename_i kind
    · rw [ite_eq_left kind]
      split at present
      · exact False.elim (present rfl)
      · rename_i accepted
        rw [ite_eq_right accepted]
        exact Nat.lt_of_le_of_lt start (name present).2
    · rw [ite_eq_right kind]
      split at present
      · exact False.elim (present rfl)
      · rename_i accepted
        rw [ite_eq_right accepted]
        exact Nat.lt_of_le_of_lt start (name present).2

theorem selection_span {text : Text} {catalog locals id cursor first last ordinal named}
    (bound : cursor ≤ text.bytes.length + 1) (window : first ≤ ordinal ∧ ordinal ≤ last)
    (found : (association text catalog locals id cursor first last ordinal named).formal ≠ 0) :
    cursor ≤ (association text catalog locals id cursor first last ordinal named).payloadFirst ∧
      (association text catalog locals id cursor first last ordinal named).payloadFirst ≤ text.bytes.length + 1 := by
  cases id with
  | localProcedure => exact ⟨procedureAssociation_payload_order bound found, procedureAssociation_payload_bound _ _ _ _ _ _ _ bound⟩
  | libraryProcedure i =>
    let chosen := inputAssociation text catalog (.packageFunction i) cursor first last ordinal named
    have positive : chosen.formal ≠ 0 := found
    have native := readSelection_native text catalog (.packageFunction i) cursor first last ordinal named
    change _ = (if chosen.formal = 0 then none else some chosen) at native
    rw [ite_eq_right positive] at native
    obtain ⟨selection, physical, same⟩ := Option.map_eq_some_iff.mp native
    have range := ((readSelection_iff (Nat.le_trans window.1 window.2)).mp physical).bounds bound window
    exact ⟨congrArg ActualAssociation.payloadFirst same ▸ range.1,
      congrArg ActualAssociation.payloadFirst same ▸ range.2.1⟩

structure Located (file : OriginalFile) (r : Written) : Prop where
  start : file.first ≤ r.selection.payloadFirst
  bounded : r.selection.payloadFirst ≤ file.prefixBytes.length + 1
  later : r.selection.payloadFirst < r.actual.after
  stop : r.actual.after ≤ file.prefixBytes.length + 1

theorem RowsAt.reached {file : OriginalFile} (s : Sources file) {c : Site} {id after first last b order entries finish}
    (trace : RowsAt c (originalRead s) id after first last b order entries finish)
    (text : c.text.bytes = file.prefixBytes) (start : file.first ≤ b.cursor)
    (bounded : b.cursor ≤ file.prefixBytes.length + 1)
    (window : ∀ i ∈ order, first ≤ i ∧ i ≤ last) :
    ∀ r ∈ entries, Located file r ∧ ∃ before, RowAt c (originalRead s) id after first last before r.ordinal r := by
  induction trace with
  | done => simp
  | @next b ordinal more tail r finish row trace ih =>
    have bound : r.cursor ≤ c.text.bytes.length + 1 := by rw [row.cursor, text]; exact bounded
    have inside : first ≤ r.ordinal ∧ r.ordinal ≤ last := row.written ▸ window ordinal List.mem_cons_self
    have selected := selection_span (text := c.text) (catalog := c.catalog) (locals := c.locals) (id := id)
      (first := first) (last := last) (named := r.namedBefore) bound inside (row.selected ▸ row.nonzero)
    rw [← row.selected, text] at selected
    have payloadStart : file.first ≤ r.selection.payloadFirst := Nat.le_trans (row.cursor ▸ start) selected.1
    let f := formal c.catalog c.locals (some (id, after)) r.selection.formal
    have positive : (payloadBody.eval c (originalRead s) r.selection.payloadFirst f).after ≠ 0 := row.payload ▸ row.present
    have span : r.selection.payloadFirst < r.actual.after ∧ r.actual.after ≤ file.prefixBytes.length + 1 := by
      by_cases input : f.mode = .input
      · obtain ⟨a, _, later, endBound, original⟩ := original_input s selected.2 input positive
        have same := congrArg Actual.after (row.payload.trans original)
        exact ⟨same ▸ later, same ▸ endBound⟩
      · obtain ⟨present, _, target⟩ := writable_row input positive
        have same := congrArg Actual.after (row.payload.trans target)
        have range := target_span (text ▸ selected.2) present
        rw [text] at range
        exact ⟨same ▸ range.1, same ▸ range.2⟩
    have located : Located file r := ⟨payloadStart, selected.2, span.1, span.2⟩
    have punctuation := row.punctuation
    unfold delimiter at punctuation
    let spelling := if r.ordinal = last then ")" else ","
    have nonempty : 0 < spelling.toList.length := by dsimp only [spelling]; split <;> decide
    have token : fixedAfter c.text.bytes r.actual.after spelling false ≠ 0 := punctuation ▸ row.nextPresent
    have physical : r.actual.after ≤ c.text.bytes.length + 1 := text ▸ span.2
    have advanced := Expressions.model_fixed_advances c.text.bytes _ spelling false physical nonempty token
    have tokenBound := Expressions.model_fixed_valid c.text.bytes r.actual.after spelling false physical
    change r.actual.after < fixedAfter c.text.bytes r.actual.after spelling false at advanced
    rw [← punctuation] at advanced tokenBound
    rw [text] at tokenBound
    intro entry member
    rcases List.mem_cons.mp member with rfl | future
    · exact ⟨located, b, row.written ▸ row⟩
    · exact ih (show file.first ≤ r.next from Nat.le_trans payloadStart (Nat.le_of_lt (Nat.lt_trans span.1 advanced))) tokenBound (fun i hit => window i (List.mem_cons_of_mem _ hit)) entry future

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
