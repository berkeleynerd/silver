module

public import Silver.ScalarOutputUserCall

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.UserCall
open PackageBindings ScalarAssociations ScalarReadEffects NativeArguments

private abbrev InputsAtOrAfter (read reference : FunctionBindings.Formal → Nat → NativeInput.Result)
    (lower upper : Nat) : Prop := ∀ formal q, lower < q → q ≤ upper → read formal q = reference formal q

private theorem step_agrees (text : Text) (catalog : Visibility.Catalog) (callee : Callee) {lower}
    {read reference : FunctionBindings.Formal → Nat → NativeInput.Result}
    (same : InputsAtOrAfter read reference lower (text.bytes.length + 1))
    (first last cursor ordinal : Nat) (named : Bool) (seen : FormalSet) (final : Bool)
    (started : lower < cursor) (bounded : cursor ≤ text.bytes.length + 1) (window : first ≤ ordinal ∧ ordinal ≤ last) :
    stepAt text catalog callee first last cursor ordinal named seen final read =
      stepAt text catalog callee first last cursor ordinal named seen final reference := by
  let assoc := inputAssociation text catalog callee cursor first last ordinal named
  have found := readSelection_native text catalog callee cursor first last ordinal named
  change _ = if assoc.formal = 0 then none else some assoc at found
  change stepBody.eval text.bytes assoc seen final (fun i => read (sourceFormal catalog callee i)) =
    stepBody.eval text.bytes assoc seen final (fun i => reference (sourceFormal catalog callee i))
  cases picked : readSelection text catalog callee cursor first last ordinal named with
  | none =>
    have zero : assoc.formal = 0 := by
      apply Classical.byContradiction
      intro live
      simp [picked, live] at found
    simp [StepBody.eval, stepBody, NativeArguments.Guard.denote, zero]
  | some selection =>
    have live : assoc.formal ≠ 0 := by intro zero; simp [picked, zero] at found
    have identity : selection.association = assoc := by simpa [picked, live] using found
    have span := ((readSelection_iff (Nat.le_trans window.1 window.2)).mp picked).bounds bounded window
    rw [← identity]
    have value := same (sourceFormal catalog callee selection.association.formal) selection.association.payloadFirst
      (Nat.lt_of_lt_of_le started span.1) span.2.1
    simp only [StepBody.eval, value]

private theorem loop_agrees (text : Text) (catalog : Visibility.Catalog) (callee : Callee)
    (g : InputGrammar text.bytes ReadExpression) (effects : ReadEffects.Context) {lower}
    {read reference : FunctionBindings.Formal → Nat → NativeInput.Result}
    (same : InputsAtOrAfter read reference lower (text.bytes.length + 1))
    (source : ∀ f q, q ≤ text.bytes.length + 1 → reference f q = NativeInput.projected effects (g.read f q))
    (first last : Nat) (steps : List Nat) (window : ∀ n ∈ steps, first ≤ n ∧ n ≤ last)
    (s : Iteration) (started : lower < s.cursor) (bounded : s.cursor ≤ text.bytes.length + 1) :
    run updates (loopStep text catalog callee first last read) last steps s =
      run updates (loopStep text catalog callee first last reference) last steps s := by
  induction steps generalizing s with
  | nil => rfl
  | cons n tail ih =>
    have room := window n (List.mem_cons_self ..)
    have one : loopStep text catalog callee first last read n s = loopStep text catalog callee first last reference n s :=
      step_agrees text catalog callee same first last s.cursor n s.named s.seen _ started bounded room
    simp only [run, one]
    split
    · rfl
    · rename_i live
      split
      · rfl
      · have raw := step_projection text catalog callee g effects reference source first last s.cursor n s.named s.seen
          (decide (n = last)) bounded room
        change loopStep text catalog callee first last reference n s = _ at raw
        cases parsed : readInputStep text catalog callee g.read first last s.cursor n s.named s.seen (decide (n = last)) with
        | none => exact (live (by rw [raw, parsed]; rfl)).elim
        | some step =>
          have span := ((readInputStep_iff bounded room).mp parsed).bounds bounded room
          have cursor : (loopStep text catalog callee first last reference n s).after = step.next := by
            rw [raw, parsed]; rfl
          apply ih (fun i m => window i (List.mem_cons_of_mem n m))
          · change lower < (loopStep text catalog callee first last reference n s).after
            rw [cursor]; omega
          · change (loopStep text catalog callee first last reference n s).after ≤ _
            rw [cursor]; exact span.2.2.2

/-- The argument traversal depends only on the payload suffix of its actual
opening. This applies to ordinary and protected heads alike, including every
failed selector, argument and delimiter. -/
theorem arguments_suffix (text : Text) (catalog : Visibility.Catalog) (callee : Callee)
    (g : InputGrammar text.bytes ReadExpression) (effects : ReadEffects.Context)
    {read reference : FunctionBindings.Formal → Nat → NativeInput.Result} {p nameAfter opening}
    (source : ∀ f q, q ≤ text.bytes.length + 1 → reference f q = NativeInput.projected effects (g.read f q))
    (same : ∀ f q, p < q → q ≤ text.bytes.length + 1 → read f q = reference f q)
    (selected : OpeningAt text.bytes catalog callee p nameAfter opening)
    (name : p < nameAfter) (bounded : nameAfter ≤ text.bytes.length + 1) :
    arguments text catalog callee read nameAfter opening = arguments text catalog callee reference nameAfter opening := by
  cases opening with
  | bare => rfl
  | inputs start first count =>
    have limits := selected.bounds bounded
    have begun : p < start := Nat.lt_trans name limits.1
    let last := first + count - 1
    by_cases single : count = 1
    · simp only [arguments, ite_eq_left single, oneInput]
      rw [step_agrees text catalog callee same last last start last false noFormals true begun limits.2.1
        ⟨Nat.le_refl _, Nat.le_refl _⟩]
    · simp only [arguments, ite_eq_right single]
      apply loop_agrees text catalog callee g effects same source first last
      · intro n mem
        obtain ⟨i, limit, eq⟩ := List.mem_range'.mp mem
        simp only [Nat.one_mul] at eq
        dsimp [last]; omega
      · exact begun
      · exact limits.2.1

/-- The implementation reads each actual strictly after the call's position.
A failing selector, delimiter or argument contributes no future dependency. -/
theorem input_suffix {file : OriginalFile} (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (watch : WatchedObject) (g : InputGrammar file.prefixBytes ReadExpression)
    {read reference : FunctionBindings.Formal → Nat → NativeInput.Result} {p : Nat} (kind : FunctionBindings.ScalarKind)
    (source : ∀ f q, q ≤ file.prefixBytes.length + 1 → reference f q = NativeInput.projected ⟨ctx, catalog, watch⟩ (g.read f q))
    (same : ∀ f q, p < q → q ≤ file.prefixBytes.length + 1 → read f q = reference f q)
    (bounded : p ≤ file.prefixBytes.length + 1) :
    implementation.eval file ctx catalog mask watch p kind read = implementation.eval file ctx catalog mask watch p kind reference := by
  unfold Body.eval
  rw [head_eq]
  cases chosen : readHeader file.text ctx catalog mask p kind with
  | none => rfl
  | some head =>
    have selected := (readHeader_iff bounded).mp chosen
    have name := head_bounds bounded selected.head
    apply congrArg (returned catalog watch head.callee kind)
    exact arguments_suffix file.text catalog head.callee g ⟨ctx, catalog, watch⟩ source same selected.opening name.1 name.2

end Silver.ScalarFunctions.Occurrence.Mixed.UserCall
