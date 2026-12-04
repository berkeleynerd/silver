module

public import Silver.ScalarCallSourceHeader

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open PackageBindings

structure Label where
  name : NameSpan
  payloadFirst : Nat
  deriving DecidableEq, Repr

def readLabel (text : Source) (position : Nat) : Option Label :=
  let first := Compose.skipAt text position
  let after := Compose.nameAfter text first
  let payload := Compose.fixedAfter text after "=>" false
  if payload = 0 then none else some ⟨⟨first, after⟩, payload⟩

structure LabelAt (text : Source) (position : Nat) (label : Label) : Prop where
  start : label.name.first = Compose.skipAt text position
  positive : 0 < label.name.first
  identifier : ∃ bytes, Named.IdentifierAt text label.name.first bytes label.name.after
  arrow : PunctuationAt text label.name.after "=>" label.payloadFirst

theorem readLabel_iff {text position label} : readLabel text position = some label ↔ LabelAt text position label := by
  constructor
  · intro found
    unfold readLabel at found
    dsimp only at found
    split at found
    · contradiction
    · rename_i arrow
      cases found
      have named := Compose.Expressions.model_fixed_input_nonzero text _ "=>" false arrow
      have first := (Compose.Expressions.model_name_advances text _ named).1
      have eq : Compose.nameAfter text (Compose.skipAt text position) = Named.identifierEnd text (Compose.skipAt text position) :=
        ite_eq_right (Nat.ne_of_gt first)
      obtain ⟨bytes, parsed⟩ := Named.identifierEnd_sound text _ (eq ▸ named)
      exact ⟨rfl, first, ⟨bytes, eq ▸ parsed⟩, (punctuation_iff (by decide)).mpr ⟨rfl, arrow⟩⟩
  · intro written
    obtain ⟨bytes, identifier⟩ := written.identifier
    have name : Compose.nameAfter text (Compose.skipAt text position) = label.name.after := by
      rw [← written.start, Compose.nameAfter, ite_eq_right (Nat.ne_of_gt written.positive)]
      exact Named.identifierEnd_complete identifier
    obtain ⟨arrow, present⟩ := (punctuation_iff (by decide)).mp written.arrow
    simp only [readLabel, name, arrow, present, ↓reduceIte]
    rw [← written.start]

theorem LabelAt.bounds {text position label} (bounded : position ≤ text.length + 1) (written : LabelAt text position label) :
    position ≤ label.name.first ∧ label.name.first < label.name.after ∧ label.name.after < label.payloadFirst ∧
      label.payloadFirst ≤ text.length + 1 := by
  obtain ⟨_, identifier⟩ := written.identifier
  have name := (Named.identifier_bounds identifier).2.2
  obtain ⟨token, present⟩ := (punctuation_iff (by decide)).mp written.arrow
  have after := Compose.Expressions.model_fixed_advances text _ "=>" false name.2 (by decide) (token ▸ present)
  have limit := Compose.Expressions.model_fixed_valid text _ "=>" false name.2
  rw [token] at after limit
  exact ⟨written.start ▸ (ScalarExpression.skip_bounds text position bounded).1, name.1, after, limit⟩

def localLabel (text : Source) (locals : FunctionBindings.Metadata) (name : NameSpan) (slot : Nat) : Bool :=
  let formal := FunctionBindings.parameter locals slot
  Named.equalName text formal.first formal.after name.first name.after

theorem localSlot_iff {text locals name first last slot}
    (ordered : first ≤ last) (positive : 0 < slot) (valid : 0 < name.first ∧ name.first < name.after) :
    Predicate.functionFormalModel text locals first last name.first name.after = slot ↔
      first ≤ slot ∧ slot ≤ last ∧ localLabel text locals name slot = true ∧
        ∀ i, first ≤ i → i < slot → localLabel text locals name i = false := by
  rw [Predicate.functionFormalModel, ite_eq_right (show ¬(name.first = 0 ∨ name.after ≤ name.first) by omega)]
  change (if localLabel text locals name first then first else _) = slot ↔ _
  by_cases hit : localLabel text locals name first = true
  · rw [ite_eq_left hit]
    constructor
    · rintro rfl
      exact ⟨Nat.le_refl _, ordered, hit, fun i lower upper => by omega⟩
    · rintro ⟨lower, _, _, earlier⟩
      apply Classical.byContradiction
      intro different
      have excluded := earlier first (Nat.le_refl _) (by omega)
      simp [hit] at excluded
  · rw [ite_eq_right hit]
    have missed := Bool.eq_false_iff.mpr hit
    by_cases final : first = last
    · rw [ite_eq_left final]
      constructor
      · omega
      · rintro ⟨lower, upper, same, _⟩
        have eq : slot = first := by omega
        exact False.elim (hit (eq ▸ same))
    · have earlier : first < last := by omega
      rw [ite_eq_right final, dite_eq_left earlier, localSlot_iff (by omega) positive valid]
      constructor
      · rintro ⟨lower, upper, spelling, skipped⟩
        refine ⟨by omega, upper, spelling, ?_⟩
        intro i bound before
        by_cases same : i = first
        · exact same ▸ missed
        · exact skipped i (by omega) before
      · rintro ⟨lower, upper, spelling, skipped⟩
        have different : slot ≠ first := fun eq => hit (eq ▸ spelling)
        exact ⟨by omega, upper, spelling, fun i bound before => skipped i (by omega) before⟩
termination_by last - first

def labelSlot (text : Text) (catalog : Visibility.Catalog) (callee : Callee) (name : NameSpan) (first last : Nat) : Nat :=
  match callee with
  | .localFunction _ => Predicate.functionFormalModel text.bytes catalog.locals first last name.first name.after
  | .packageFunction _ => lastSlot (packageLabel text catalog.library name) first (last + 1 - first)

/-- Raw local metadata selects the lowest matching slot. Package metadata
selects the highest. Both searches stay inside the selected declaration. -/
def SelectsLabel (text : Text) (catalog : Visibility.Catalog) (callee : Callee)
    (name : NameSpan) (first last slot : Nat) : Prop :=
  0 < slot ∧ first ≤ slot ∧ slot ≤ last ∧ match callee with
  | .localFunction _ => localLabel text.bytes catalog.locals name slot = true ∧
      ∀ i, first ≤ i → i < slot → localLabel text.bytes catalog.locals name i = false
  | .packageFunction _ => packageLabel text catalog.library name slot = true ∧
      ∀ i, slot < i → i ≤ last → packageLabel text catalog.library name i = false

theorem labelSlot_iff {text catalog callee name first last slot}
    (ordered : first ≤ last) (valid : 0 < name.first ∧ name.first < name.after) :
    (labelSlot text catalog callee name first last = slot ∧ slot ≠ 0) ↔
      SelectsLabel text catalog callee name first last slot := by
  by_cases positive : 0 < slot
  · have present := Nat.ne_of_gt positive
    have drop (p : Prop) : (p ∧ slot ≠ 0) ↔ p := ⟨And.left, fun h => ⟨h, present⟩⟩
    rw [drop]
    cases callee with
    | localFunction =>
      simp only [labelSlot, SelectsLabel, positive, true_and]
      exact localSlot_iff ordered positive valid
    | packageFunction =>
      simp only [labelSlot, SelectsLabel, positive, true_and, lastSlot_iff positive]
      have endEq : first + (last + 1 - first) = last + 1 := by omega
      simp only [endEq, Nat.lt_succ_iff]
  · have zero : slot = 0 := by omega
    simp [SelectsLabel, zero]

structure SelectedInput where
  formal : Nat
  selector : Option NameSpan
  payloadFirst : Nat
  deriving DecidableEq, Repr

def readSelection (text : Text) (catalog : Visibility.Catalog) (callee : Callee)
    (position first last ordinal : Nat) (named : Bool) : Option SelectedInput := do
  if position = 0 then none else
    match readLabel text.bytes position with
    | none => if named ∨ ordinal = 0 then none else some ⟨ordinal, none, position⟩
    | some label =>
      let slot := labelSlot text catalog callee label.name first last
      if slot = 0 then none else some ⟨slot, some label.name, label.payloadFirst⟩

inductive AssociationAt (text : Text) (catalog : Visibility.Catalog) (callee : Callee)
    (position first last ordinal : Nat) (named : Bool) : SelectedInput → Prop
  | positional : position ≠ 0 → (¬ ∃ label, LabelAt text.bytes position label) → named = false → ordinal ≠ 0 →
      AssociationAt text catalog callee position first last ordinal named ⟨ordinal, none, position⟩
  | selected {label slot} : position ≠ 0 → LabelAt text.bytes position label →
      SelectsLabel text catalog callee label.name first last slot →
      AssociationAt text catalog callee position first last ordinal named ⟨slot, some label.name, label.payloadFirst⟩

theorem noLabel_iff {text position} : (¬ ∃ label, LabelAt text position label) ↔ readLabel text position = none := by
  simp only [← readLabel_iff]
  cases readLabel text position <;> simp

theorem readSelection_iff {text catalog callee position first last ordinal named selection}
    (ordered : first ≤ last) :
    readSelection text catalog callee position first last ordinal named = some selection ↔
      AssociationAt text catalog callee position first last ordinal named selection := by
  constructor
  · intro read
    unfold readSelection at read
    split at read
    · contradiction
    · rename_i present
      cases found : readLabel text.bytes position with
      | none =>
        simp only [found] at read
        split at read
        · contradiction
        · rename_i allowed
          cases read
          exact .positional present (noLabel_iff.mpr found) (Bool.of_not_eq_true (fun h => allowed (.inl h)))
            (fun h => allowed (.inr h))
      | some label =>
        simp only [found] at read
        split at read
        · contradiction
        · rename_i positive
          cases read
          have source := readLabel_iff.mp found
          have progress := (Named.identifier_bounds source.identifier.choose_spec).2.2.1
          exact .selected present source ((labelSlot_iff ordered ⟨source.positive, progress⟩).mp ⟨rfl, positive⟩)
  · intro written
    cases written with
    | positional present absent unnamed positive =>
      simp [readSelection, present, noLabel_iff.mp absent, unnamed, positive]
    | selected present label selected =>
      have progress := (Named.identifier_bounds label.identifier.choose_spec).2.2.1
      obtain ⟨slot, positive⟩ := (labelSlot_iff ordered ⟨label.positive, progress⟩).mpr selected
      simp [readSelection, present, readLabel_iff.mpr label, slot, positive]

theorem AssociationAt.bounds {text : Text} {catalog callee position first last ordinal named selection}
    (source : AssociationAt text catalog callee position first last ordinal named selection)
    (bounded : position ≤ text.bytes.length + 1) (window : first ≤ ordinal ∧ ordinal ≤ last) :
    position ≤ selection.payloadFirst ∧ selection.payloadFirst ≤ text.bytes.length + 1 ∧
      0 < selection.formal ∧ first ≤ selection.formal ∧ selection.formal ≤ last := by
  cases source with
  | positional _ _ _ positive => exact ⟨Nat.le_refl _, bounded, Nat.pos_of_ne_zero positive, window⟩
  | selected _ label selected =>
    obtain ⟨start, name, arrow, limit⟩ := label.bounds bounded
    exact ⟨by dsimp only; omega, limit, selected.1, selected.2.1, selected.2.2.1⟩

theorem AssociationAt.unique {text catalog callee position first last ordinal named a b}
    (ordered : first ≤ last) (left : AssociationAt text catalog callee position first last ordinal named a)
    (right : AssociationAt text catalog callee position first last ordinal named b) : a = b :=
  Option.some.inj (((readSelection_iff ordered).mpr left).symm.trans ((readSelection_iff ordered).mpr right))

def SelectedInput.association (selection : SelectedInput) : Predicate.ActualAssociation :=
  ⟨selection.formal, selection.payloadFirst, selection.selector.isSome⟩

/-- A failed local named lookup still retains its native payload cursor. The
enclosing input step rejects every zero slot before inspecting that cursor. -/
theorem readSelection_native (text : Text) (catalog : Visibility.Catalog) (callee : Callee)
    (position first last ordinal : Nat) (named : Bool) :
    (readSelection text catalog callee position first last ordinal named).map SelectedInput.association =
      let result := inputAssociation text catalog callee position first last ordinal named
      if result.formal = 0 then none else some result := by
  by_cases zero : position = 0
  · cases callee <;> simp [readSelection, inputAssociation, zero, Predicate.invalidAssociation]
  · let start := Compose.skipAt text.bytes position
    let after := Compose.nameAfter text.bytes start
    by_cases missing : Compose.fixedAfter text.bytes after "=>" false = 0
    · dsimp only [after, start] at missing
      cases callee <;> cases named <;> by_cases noOrdinal : ordinal = 0 <;>
        simp_all [readSelection, readLabel, inputAssociation, Predicate.functionAssociation,
          SelectedInput.association, Predicate.invalidAssociation]
    · cases callee with
      | localFunction id =>
        by_cases unknown : Predicate.functionFormalModel text.bytes catalog.locals first last start after = 0 <;>
          dsimp only [after, start] at missing unknown <;>
          simp_all [readSelection, readLabel, inputAssociation, Predicate.functionAssociation, labelSlot, SelectedInput.association]
      | packageFunction id =>
        by_cases unknown : lastSlot (packageLabel text catalog.library ⟨start, after⟩) first (last + 1 - first) = 0 <;>
          dsimp only [after, start] at missing unknown <;>
          simp_all [readSelection, readLabel, inputAssociation, labelSlot, SelectedInput.association, Predicate.invalidAssociation]

end Silver.ScalarFunctions.Occurrence
