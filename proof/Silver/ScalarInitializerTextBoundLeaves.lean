module

public import Silver.ScalarInitializerTextBoundGroups
public import Silver.ScalarInitializerMainDeclarationBounds

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Compose Predicate Occurrence StringObjectBounds

/-- The frame reached immediately before an initializer. Its text slot still
has the endpoints produced by its own earlier write. -/
structure HeaderTextFrame (names : Bindings.BindingEnvironment) (store : TextStore) (state : State) : Prop where
  count : names.length ≤ maxBindings
  metadata : NamesBoundsValid names
  fits : (TextNames.ofBindings names).Fits state.input store
  origins : (TextNames.ofBindings names).DynamicBounds state.input store
  bytes : ∀ i, (store i).bytes = state.values i

abbrev headerTextModel (names : Bindings.BindingEnvironment) (state : State) :=
  (TextNames.ofBindings names).byteStore state.values

private theorem value_eq {a b : TextValue} (bytes : a.bytes = b.bytes) (indices : a.bounds = b.bounds) : a = b := by
  cases a; cases b; cases bytes; cases indices; rfl

private theorem fixedSlot {names : Bindings.BindingEnvironment} {i b} (found : (TextNames.ofBindings names).fixed i = some b) :
    ∃ info, names.get i = some info ∧ info.dynamic = false ∧ Compose.BindingInfo.objectBounds info = b := by
  cases slot : names.get i with
  | none => simp [TextNames.fixed, TextNames.ofBindings, slot] at found
  | some info =>
    cases dynamic : info.dynamic with
    | true => simp [TextNames.fixed, TextNames.ofBindings, slot, dynamic] at found
    | false =>
      exact ⟨info, rfl, dynamic, by simpa [TextNames.fixed, TextNames.ofBindings, slot, dynamic] using found⟩

private theorem HeaderTextFrame.fixed {names store state} (frame : HeaderTextFrame names store state) {i b}
    (found : (TextNames.ofBindings names).fixed i = some b) :
    store i = headerTextModel names state i ∧ (store i).Valid ∧
      ((store i).bounds.length ≠ 0 → (store i).bounds.last ≤ namesBoundCeiling names) := by
  obtain ⟨valid, eq⟩ := frame.fits.fixed found
  have model : (headerTextModel names state i).bounds = b := by simp [headerTextModel, TextNames.byteStore, found]
  refine ⟨value_eq (frame.bytes i) (eq.trans model.symm), valid, ?_⟩
  obtain ⟨info, member, fixed, same⟩ := fixedSlot found
  rw [eq, ← same, BindingInfo.boundsValid_length (frame.metadata _ _ member) fixed]
  intro nonempty
  have checked := (frame.metadata _ _ member).2.2
  cases character : info.isCharacter with
  | true =>
    have fields := fixedBoundsValid_character (by simpa only [character] using checked)
    simpa only [BindingInfo.objectBounds, fields.2.2.2] using namesBoundCeiling_positive names
  | false =>
    have fields := fixedBoundsValid_nonempty (by simpa only [fixed, character] using checked) nonempty
    have slot := (selected_binding_bounds member).2
    change info.lastIndex ≤ namesBoundCeiling names
    simp only [namesBoundCeiling, maxSourceLength] at *
    omega

private theorem HeaderTextFrame.reference {names store state} (frame : HeaderTextFrame names store state) {i cell evaluator}
    (found : TextNames.ofBindings names i = some cell) :
    (TextTerm.reference i).LeafBounds store (headerTextModel names state) evaluator state (namesBoundCeiling names) := by
  obtain ⟨info, member, rfl⟩ := Option.map_eq_some_iff.mp found
  let object := TextCell.ofBinding info
  have selected : TextNames.ofBindings names i = some object := by simp [TextNames.ofBindings, member]; rfl
  have fit := frame.fits i object selected
  cases dynamic : info.dynamic with
  | false =>
    have known : (TextNames.ofBindings names).fixed i = some (Compose.BindingInfo.objectBounds info) := by
      simp [TextNames.fixed, TextNames.ofBindings, member, dynamic]
    obtain ⟨same, valid, last⟩ := frame.fixed known
    refine ⟨store i, headerTextModel names state i, rfl, rfl, frame.bytes i, valid, same ▸ valid,
      same ▸ Bounds.NullEquivalent.refl valid.bounds, ?_⟩
    cases null : (store i).bounds.isNull with
    | true => exact Or.inl null
    | false =>
      have bound := last (fun zero => Bool.noConfusion ((Bounds.null_iff_length_zero _).mpr zero |>.symm.trans null))
      have compare : ¬(store i).bounds.last < (store i).bounds.first := of_decide_eq_false null
      exact Or.inr (by omega)
  | true =>
    have domain : object.domain = .argument := by simp [object, TextCell.ofBinding, dynamic]
    have origin := frame.origins i object selected domain
    have size := fit.2
    rw [domain] at size
    change (store i).bytes.length = state.input.length at size
    have missing : (TextNames.ofBindings names).fixed i = none := by simp [TextNames.fixed, TextNames.ofBindings, member, dynamic]
    have expected : (headerTextModel names state i).bounds = .canonical state.input.length := by
      simp only [headerTextModel, TextNames.byteStore, missing, Option.getD_none, ← frame.bytes i, size]
    have relation : (store i).bounds.NullEquivalent (headerTextModel names state i).bounds := expected.symm ▸ origin
    refine ⟨_, _, rfl, rfl, frame.bytes i, fit.1,
      ⟨(show Bindings.Printable (state.values i) from (frame.bytes i) ▸ fit.1.printable), (congrArg List.length (frame.bytes i)).symm.trans (fit.1.length.trans relation.length_eq),
        relation.2.1⟩, relation, (origin.firstBound_iff _).mpr (Or.inr (namesBoundCeiling_positive names))⟩

private theorem identicalLeaf {actual model evaluator state ceiling term v}
    (a : TextTerm.evaluate actual evaluator state term = some v)
    (b : TextTerm.evaluate model evaluator state term = some v) (valid : v.Valid) (first : v.bounds.FirstBound ceiling) :
    term.LeafBounds actual model evaluator state ceiling :=
  ⟨v, v, a, b, rfl, valid, valid, Bounds.NullEquivalent.refl valid.bounds, first⟩

private theorem sliceFirst {store evaluator state i lo hi v ceiling}
    (base : (store i : TextValue).Valid) (bounded : (store i).bounds.length ≠ 0 → (store i).bounds.last ≤ ceiling)
    (read : (TextTerm.slice i lo hi).evaluate store evaluator state = some v) : v.bounds.FirstBound ceiling := by
  obtain ⟨a, _, rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨b, _, result⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at result
  split at result
  · rename_i guard
    cases result
    rcases guard with null | inside
    · exact Or.inl (decide_eq_true null)
    · by_cases null : b < a
      · exact Or.inl (decide_eq_true null)
      · rw [base.length] at inside
        have positive : (store i).bounds.length ≠ 0 := by omega
        have actual := (store i).bounds.nonnull_length (Bool.eq_false_iff.mpr (fun h => positive ((Bounds.null_iff_length_zero _).mp h)))
        have last := bounded positive
        exact Or.inr (show a ≤ ceiling by omega)
  · contradiction

/-- The actual and modeled stores give each written leaf the same bytes.
Indices and slice endpoints come from running the reached Integer operands.
Only a dynamic null name may retain different endpoints. -/
theorem HeaderTextFrame.leaves {names store state caller checker evaluator flow}
    (frame : HeaderTextFrame names store state) (calls : Agrees caller.Allows checker evaluator)
    (allowed : caller.Allows flow state) (printable : Bindings.Printable state.input) (cap : state.input.length ≤ maxSourceLength)
    (term : TextTerm) {summary bytes}
    (checked : term.inferLength (TextNames.ofBindings names) caller checker flow = some summary)
    (read : term.evaluateBytes (headerTextModel names state) evaluator state = some bytes) (within : bytes.length ≤ maxSourceLength) :
    ∀ atom ∈ term.leaves, atom.LeafBounds store (headerTextModel names state) evaluator state (namesBoundCeiling names) := by
  have sound (t : TextTerm) {est : TextEstimate} (parsed : t.check (TextNames.ofBindings names) caller checker flow = some est) :=
    t.sound calls allowed frame.fits printable cap parsed
  induction term generalizing summary bytes with
  | concatenate l r il ir =>
    obtain ⟨_, lhs, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨_, rhs, _⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨x, rx, rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨y, ry, same⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj same
    simp only [List.length_append] at within
    exact fun a member => (List.mem_append.mp member).elim (il lhs rx (by omega) a) (ir rhs ry (by omega) a)
  | literal text =>
    intro t member; cases List.mem_singleton.mp member
    obtain ⟨_, parsed, _⟩ := Option.map_eq_some_iff.mp checked
    obtain ⟨v, ran, fit⟩ := sound _ parsed
    cases ran
    exact identicalLeaf rfl rfl fit.1 (Or.inr (namesBoundCeiling_positive names))
  | argument =>
    intro t member; cases List.mem_singleton.mp member
    obtain ⟨_, parsed, _⟩ := Option.map_eq_some_iff.mp checked
    obtain ⟨v, ran, fit⟩ := sound _ parsed
    cases ran
    exact identicalLeaf rfl rfl fit.1 (Or.inr (namesBoundCeiling_positive names))
  | reference i =>
    intro t member; cases List.mem_singleton.mp member
    obtain ⟨_, parsed, _⟩ := Option.map_eq_some_iff.mp checked
    obtain ⟨_, selected, _⟩ := Option.map_eq_some_iff.mp parsed
    exact frame.reference selected
  | image term =>
    intro t member; cases List.mem_singleton.mp member
    obtain ⟨v, ran, same⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨i, found, sameValue⟩ := Option.map_eq_some_iff.mp ran
    cases sameValue; cases same
    have actual (s : TextStore) : (TextTerm.image term).evaluate s evaluator state = some (.canonical (Integer.Image.bytes i)) := by
      simp [TextTerm.evaluate, found]
    exact identicalLeaf (actual _) (actual _) ⟨image_printable _, (Bounds.canonical_length _).symm, canonical_bounds_valid within⟩
      (Or.inr (namesBoundCeiling_positive names))
  | slice i lo hi =>
    intro t member; cases List.mem_singleton.mp member
    obtain ⟨_, parsed, _⟩ := Option.map_eq_some_iff.mp checked
    obtain ⟨v, ran, fit⟩ := sound _ parsed
    obtain ⟨_, lookup, _⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨same, valid, bound⟩ := frame.fixed lookup
    have other : (TextTerm.slice i lo hi).evaluate (headerTextModel names state) evaluator state = some v := by
      simpa only [TextTerm.evaluate, ← same] using ran
    exact identicalLeaf ran other fit.1 (sliceFirst valid bound ran)
  | characterAt i index =>
    intro t member; cases List.mem_singleton.mp member
    obtain ⟨_, parsed, _⟩ := Option.map_eq_some_iff.mp checked
    obtain ⟨v, ran, fit⟩ := sound _ parsed
    obtain ⟨_, lookup, _⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨same, _, _⟩ := frame.fixed lookup
    have other : (TextTerm.characterAt i index).evaluate (headerTextModel names state) evaluator state = some v := by
      simpa only [TextTerm.evaluate, ← same] using ran
    have first : v.bounds.first = 1 := by
      obtain ⟨i, read, result⟩ := Option.bind_eq_some_iff.mp ran
      dsimp only at result
      split at result <;> cases result <;> rfl
    exact identicalLeaf ran other fit.1 (Or.inr (first ▸ namesBoundCeiling_positive names))

end Silver.ScalarFunctions.Initializers
