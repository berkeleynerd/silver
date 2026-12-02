module

public import Silver.ScalarInitializerTextBoundLeaves
public import Silver.ScalarCallTextComparisons

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Compose Predicate Occurrence StringObjectBounds

/-- Each regrouping has a successful bounds-aware Ada evaluation in both
stores. The original and regrouped expressions have the same bytes; a
nonnull result also has the same endpoints in the two stores. -/
def TextTerm.SiteBounds (names : Bindings.BindingEnvironment) (actual : TextStore) (evaluator : Evaluator)
    (state : State) (term : TextTerm) (bytes : Source) : Prop :=
  term.evaluateBytes (headerTextModel names state) evaluator state = some bytes ∧
  ∀ grouped : TextTerm, grouped.leaves = term.leaves →
    ∃ a b, grouped.evaluate actual evaluator state = some a ∧ grouped.evaluate (headerTextModel names state) evaluator state = some b ∧
      a.bytes = bytes ∧ b.bytes = bytes ∧ a.Valid ∧ b.Valid ∧ a.bounds.NullEquivalent b.bounds

theorem HeaderTextFrame.operand {names store state caller checker evaluator flow}
    (frame : HeaderTextFrame names store state) (calls : Agrees caller.Allows checker evaluator)
    (allowed : caller.Allows flow state) (printable : Bindings.Printable state.input) (cap : state.input.length ≤ maxSourceLength)
    (term : TextTerm) {summary bytes} (checked : term.inferLength (TextNames.ofBindings names) caller checker flow = some summary)
    (read : term.evaluateBytes (headerTextModel names state) evaluator state = some bytes) (room : bytes.length ≤ maxSourceLength) :
    term.SiteBounds names store evaluator state bytes := by
  have leaves := frame.leaves calls allowed printable cap term checked read room
  have size := term.leafBytes_eq read
  have endpoint : EndpointBound (namesBoundCeiling names) bytes.length := by
    intro first positive upper
    have ceiling := namesBoundCeiling_upper frame.count
    omega
  refine ⟨read, ?_⟩
  intro grouped order
  obtain ⟨a, b, x, y, bytesA, bytesB, av, bv, eq, _⟩ :=
    grouped.groupBounds (order.symm ▸ leaves) (by simpa only [order, size] using room) (by simpa only [order, size] using endpoint)
  rw [order, size] at bytesA
  exact ⟨a, b, x, y, bytesA, bytesB.trans bytesA, av, bv, eq⟩

theorem TextTerm.bytes_of_evaluate {store evaluator state} (term : TextTerm) {v : TextValue}
    (read : term.evaluate store evaluator state = some v) : term.evaluateBytes store evaluator state = some v.bytes := by
  induction term generalizing v with
  | concatenate left right ihl ihr =>
    obtain ⟨a, first, more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨b, next, done⟩ := Option.bind_eq_some_iff.mp more
    unfold TextValue.concatenate at done
    split at done <;> cases done
    simp only [evaluateBytes, ihl first, ihr next, Bind.bind, Option.bind]
  | literal | reference | argument | image | slice | characterAt => exact Option.map_eq_some_iff.mpr ⟨_, read, rfl⟩

private theorem checkedLength {names caller checker flow} (term : TextTerm) {e}
    (checked : term.check names caller checker flow = some e) : ∃ size, term.inferLength names caller checker flow = some size := by
  induction term generalizing e with
  | concatenate l r il ir =>
    obtain ⟨a, lhs, more⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, rhs, _⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨x, first⟩ := il lhs
    obtain ⟨y, next⟩ := ir rhs
    exact ⟨x.add y, by simp [TextTerm.inferLength, first, next]⟩
  | image term =>
    obtain ⟨b, captured, _⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨x, inferred, _⟩ := Option.bind_eq_some_iff.mp captured
    exact ⟨LengthSummary.ofImage x, by simp [TextTerm.inferLength, inferred]⟩
  | literal | reference | argument | slice | characterAt => exact ⟨_, Option.map_eq_some_iff.mpr ⟨_, checked, rfl⟩⟩

/-- A text initializer uses the site's actual pre-write store. After the
target domain fixes its length, the modeled read and every actual regrouping
produce the bytes installed by the written RHS. -/
theorem HeaderTextFrame.initializer {names store state caller checker evaluator flow}
    (frame : HeaderTextFrame names store state) (calls : Agrees caller.Allows checker evaluator)
    (allowed : caller.Allows flow state) (printable : Bindings.Printable state.input) (cap : state.input.length ≤ maxSourceLength)
    (term : TextTerm) {e domain value}
    (checked : term.check (TextNames.ofBindings names) caller checker flow = some e) (domainCheck : e.accepts domain = true)
    (read : term.evaluate store evaluator state = some value) (room : domain.lengthBound.length state.input.length ≤ maxSourceLength) :
    term.SiteBounds names store evaluator state value.bytes := by
  have described := TextNames.ofBindings_describes frame.metadata
  have fits : Bindings.Fits names.shape state.input state.values := by
    rw [← described.shape_eq, ← show (fun i => (store i).bytes) = state.values from funext frame.bytes]
    exact frame.fits.shape
  obtain ⟨m, modeled, sound⟩ := term.sound calls allowed (described.fits fits cap) printable cap checked
  have exactSize := e.accepts_sound domainCheck sound
  have length : m.bytes.length = domain.lengthBound.length state.input.length := by
    cases domain with
    | argument => exact exactSize.2
    | fixed b => exact exactSize.1.length.trans (congrArg Bounds.length exactSize.2)
  obtain ⟨size, summarized⟩ := checkedLength _ checked
  have cert := frame.operand calls allowed printable cap term summarized (term.bytes_of_evaluate modeled) (length.symm ▸ room)
  obtain ⟨a, _, ran, _, equal, _⟩ := cert.2 term rfl
  cases Option.some.inj (ran.symm.trans read)
  rw [equal]
  exact cert

end Silver.ScalarFunctions.Initializers

namespace Silver.ScalarFunctions.Occurrence
open Compose Predicate Initializers

/-- Execute both original operands of a reached comparison with the actual
header store. The checked operator bounds the length of the operands under
this branch's facts, including the one-byte Character case. -/
theorem TextRelation.headerBounds {names store state caller checker evaluator flow branches}
    (frame : HeaderTextFrame names store state) (calls : Agrees caller.Allows checker evaluator) (allowed : caller.Allows flow state)
    (printable : Bindings.Printable state.input) (cap : state.input.length ≤ maxSourceLength) (r : TextRelation)
    (named : r.names = TextNames.ofBindings names) (readable : r.Readable caller) (checked : r.analyze caller checker flow = some branches) :
    ∃ left right, r.left.SiteBounds names store evaluator state left ∧ r.right.SiteBounds names store evaluator state right ∧
      r.evaluate evaluator state = some (r.op.compare left right) := by
  obtain ⟨a, first, remaining⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨b, second, taken⟩ := Option.bind_eq_some_iff.mp remaining
  split at taken
  · rename_i ok
    obtain ⟨bounded, operator⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨x, rx, _, lenX⟩ := r.left.length_sound readable.1 calls allowed ((textPathBounded_iff _).mp bounded) readable.2.1 first
    obtain ⟨y, ry, _, lenY⟩ := r.right.length_sound readable.1 calls allowed ((textPathBounded_iff _).mp bounded) readable.2.2 second
    obtain ⟨rej, path⟩ := allowed.2.2
    have sizes : x.length ≤ maxSourceLength ∧ y.length ≤ maxSourceLength := by
      generalize op : r.op = kind at operator
      cases kind with
      | string neq => exact TextOperator.lengths path.1 lenX lenY operator
      | character cmp =>
        have bounds := TextOperator.lengths path.1 lenX lenY operator
        exact ⟨bounds.1 ▸ (by decide : 1 ≤ maxSourceLength), bounds.2 ▸ (by decide : 1 ≤ maxSourceLength)⟩
    have result : r.evaluate evaluator state = some (r.op.compare x y) := by simp [evaluate, rx, ry]
    rw [named] at rx ry first second
    exact ⟨x, y, frame.operand calls allowed printable cap _ first rx sizes.1,
      frame.operand calls allowed printable cap _ second ry sizes.2, result⟩
  · contradiction

end Silver.ScalarFunctions.Occurrence
