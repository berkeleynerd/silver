module

public import Silver.ScalarCallWrittenAssociation

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open PackageBindings ScalarAssociations

structure ParsedInput (α : Type) where
  after : Nat
  value : α

structure InputGrammar (text : Source) (α : Type) where
  read : FunctionBindings.Formal → Nat → Option (ParsedInput α)
  At : FunctionBindings.Formal → Nat → ParsedInput α → Prop
  recognizes : ∀ formal cursor input, cursor ≤ text.length + 1 → (read formal cursor = some input ↔ At formal cursor input)
  bounds : ∀ {formal cursor input}, cursor ≤ text.length + 1 → At formal cursor input →
    cursor < input.after ∧ input.after ≤ text.length + 1

structure WrittenInput (α : Type) where
  selection : SelectedInput
  input : ParsedInput α

def WrittenInput.actual (arg : WrittenInput α) : ScalarAssociations.Entry (Payload α) :=
  (arg.selection.formal, ⟨⟨arg.selection.payloadFirst, arg.input.after⟩, arg.input.value⟩)

structure InputStep (α : Type) where
  arg : WrittenInput α
  next : Nat

def separator (last : Bool) : String := if last then ")" else ","

private theorem separator_nonempty (last : Bool) : 0 < (separator last).toList.length := by
  cases last <;> decide

def readInputStep (text : Text) (catalog : Visibility.Catalog) (callee : Callee)
    (read : FunctionBindings.Formal → Nat → Option (ParsedInput α))
    (first last position ordinal : Nat) (named : Bool) (seen : FormalSet) (final : Bool) : Option (InputStep α) := do
  let selection ← readSelection text catalog callee position first last ordinal named
  if seen selection.formal then none else
    let input ← read (sourceFormal catalog callee selection.formal) selection.payloadFirst
    let next := Compose.fixedAfter text.bytes input.after (separator final) false
    if next = 0 then none else some ⟨⟨selection, input⟩, next⟩

structure InputStepAt (text : Text) (catalog : Visibility.Catalog) (callee : Callee) (g : InputGrammar text.bytes α)
    (first last position ordinal : Nat) (named : Bool) (seen : FormalSet) (final : Bool) (step : InputStep α) : Prop where
  selected : AssociationAt text catalog callee position first last ordinal named step.arg.selection
  fresh : seen step.arg.selection.formal = false
  payload : g.At (sourceFormal catalog callee step.arg.selection.formal) step.arg.selection.payloadFirst step.arg.input
  delimiter : PunctuationAt text.bytes step.arg.input.after (separator final) step.next

theorem readInputStep_iff {text : Text} {catalog callee} {g : InputGrammar text.bytes α}
    {first last position ordinal named seen final step}
    (bounded : position ≤ text.bytes.length + 1) (window : first ≤ ordinal ∧ ordinal ≤ last) :
    readInputStep text catalog callee g.read first last position ordinal named seen final = some step ↔
      InputStepAt text catalog callee g first last position ordinal named seen final step := by
  constructor
  · intro accepted
    obtain ⟨selection, selected, accepted⟩ := Option.bind_eq_some_iff.mp accepted
    have original := (readSelection_iff (Nat.le_trans window.1 window.2)).mp selected
    have bounds := original.bounds bounded window
    change (if seen selection.formal then none else _) = some step at accepted
    split at accepted
    · contradiction
    · rename_i fresh
      obtain ⟨input, payload, accepted⟩ := Option.bind_eq_some_iff.mp accepted
      change (if Compose.fixedAfter text.bytes input.after (separator final) false = 0 then none else _) = some step at accepted
      split at accepted
      · contradiction
      · rename_i closed
        cases accepted
        exact ⟨original, Bool.of_not_eq_true fresh, (g.recognizes _ _ _ bounds.2.1).mp payload,
          (punctuation_iff (separator_nonempty final)).mpr ⟨rfl, closed⟩⟩
  · intro written
    obtain ⟨selected, fresh, payload, delimiter⟩ := written
    have bounds := selected.bounds bounded window
    obtain ⟨token, present⟩ := (punctuation_iff (separator_nonempty final)).mp delimiter
    simp only [readInputStep, (readSelection_iff (Nat.le_trans window.1 window.2)).mpr selected,
      Option.bind_eq_bind, Option.bind_some, fresh, Bool.false_eq_true, ↓reduceIte, (g.recognizes _ _ _ bounds.2.1).mpr payload,
      token, present]

theorem InputStepAt.bounds {text : Text} {catalog callee} {g : InputGrammar text.bytes α}
    {first last position ordinal named seen final step}
    (written : InputStepAt text catalog callee g first last position ordinal named seen final step)
    (bounded : position ≤ text.bytes.length + 1) (window : first ≤ ordinal ∧ ordinal ≤ last) :
    position ≤ step.arg.selection.payloadFirst ∧ step.arg.selection.payloadFirst < step.arg.input.after ∧
      step.arg.input.after < step.next ∧ step.next ≤ text.bytes.length + 1 := by
  have selection := written.selected.bounds bounded window
  have payload := g.bounds selection.2.1 written.payload
  obtain ⟨token, present⟩ := (punctuation_iff (separator_nonempty final)).mp written.delimiter
  have progress := Compose.Expressions.model_fixed_advances text.bytes _ (separator final) false payload.2
    (separator_nonempty final) (token ▸ present)
  have limit := Compose.Expressions.model_fixed_valid text.bytes _ (separator final) false payload.2
  exact ⟨selection.1, payload.1, token ▸ progress, token ▸ limit⟩

structure Inputs (α : Type) where
  written : List (WrittenInput α)
  after : Nat

def readInputList (text : Text) (catalog : Visibility.Catalog) (callee : Callee)
    (read : FunctionBindings.Formal → Nat → Option (ParsedInput α)) (first last : Nat) :
    List Nat → Nat → Bool → FormalSet → Option (Inputs α)
  | [], position, _, _ => some ⟨[], position⟩
  | ordinal :: rest, position, named, seen => do
    let step ← readInputStep text catalog callee read first last position ordinal named seen rest.isEmpty
    let tail ← readInputList text catalog callee read first last rest step.next step.arg.selection.selector.isSome
      (markFormal seen step.arg.selection.formal)
    some ⟨step.arg :: tail.written, tail.after⟩

/-- Written order threads only the cursor, selector mode and set of supplied
formals. The payload grammar, including its incoming expression flow, is fixed. -/
inductive InputsAt (text : Text) (catalog : Visibility.Catalog) (callee : Callee)
    (g : InputGrammar text.bytes α) (first last : Nat) : List Nat → Nat → Bool → FormalSet → Inputs α → Prop
  | nil {p named seen} : InputsAt text catalog callee g first last [] p named seen ⟨[], p⟩
  | cons {ordinal rest position named seen step tail} :
      InputStepAt text catalog callee g first last position ordinal named seen rest.isEmpty step →
      InputsAt text catalog callee g first last rest step.next step.arg.selection.selector.isSome
        (markFormal seen step.arg.selection.formal) tail →
      InputsAt text catalog callee g first last (ordinal :: rest) position named seen ⟨step.arg :: tail.written, tail.after⟩

theorem readInputList_iff {text : Text} {catalog callee} {g : InputGrammar text.bytes α}
    {first last ordinals position named seen inputs}
    (bounded : position ≤ text.bytes.length + 1) (window : ∀ i ∈ ordinals, first ≤ i ∧ i ≤ last) :
    readInputList text catalog callee g.read first last ordinals position named seen = some inputs ↔
      InputsAt text catalog callee g first last ordinals position named seen inputs := by
  induction ordinals generalizing position named seen inputs with
  | nil =>
    constructor
    · intro read
      cases read
      exact .nil
    · intro source
      cases source
      rfl
  | cons ordinal rest ih =>
    have selected := window ordinal List.mem_cons_self
    have remaining := fun i member => window i (List.mem_cons_of_mem ordinal member)
    constructor
    · intro read
      obtain ⟨step, next, more⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨tail, parsed, someEq⟩ := Option.bind_eq_some_iff.mp more
      cases someEq
      have stepAt := (readInputStep_iff bounded selected).mp next
      exact .cons stepAt ((ih (stepAt.bounds bounded selected).2.2.2 remaining).mp parsed)
    · intro written
      cases written with
      | cons stepAt tailAt =>
        have start := (readInputStep_iff bounded selected).mpr stepAt
        have tail := (ih (stepAt.bounds bounded selected).2.2.2 remaining).mpr tailAt
        simp only [readInputList, start, Option.bind_eq_bind, Option.bind_some, tail]

theorem InputsAt.length {text catalog callee} {g : InputGrammar text.bytes α}
    {first last ordinals position named seen inputs}
    (source : InputsAt text catalog callee g first last ordinals position named seen inputs) :
    inputs.written.length = ordinals.length := by
  induction source with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

theorem InputsAt.fresh {text catalog callee} {g : InputGrammar text.bytes α}
    {first last ordinals position named seen inputs}
    (source : InputsAt text catalog callee g first last ordinals position named seen inputs) :
    FreshSelections seen (inputs.written.map fun arg => arg.selection.formal) := by
  induction source with
  | nil => exact .nil
  | cons step _ ih => exact .cons step.fresh ih

theorem InputsAt.extents {text : Text} {catalog callee} {g : InputGrammar text.bytes α}
    {first last ordinals position named seen inputs}
    (source : InputsAt text catalog callee g first last ordinals position named seen inputs)
    (bounded : position ≤ text.bytes.length + 1) (window : ∀ i ∈ ordinals, first ≤ i ∧ i ≤ last) :
    position ≤ inputs.after ∧ inputs.after ≤ text.bytes.length + 1 ∧
      ∀ arg ∈ inputs.written, first ≤ arg.selection.formal ∧ arg.selection.formal ≤ last ∧
        position ≤ arg.selection.payloadFirst ∧ arg.selection.payloadFirst < arg.input.after ∧ arg.input.after < inputs.after := by
  induction source with
  | nil => exact ⟨Nat.le_refl _, bounded, by simp⟩
  | @cons ordinal rest position named seen step tail stepAt _ ih =>
    have index := window ordinal List.mem_cons_self
    have current := stepAt.bounds bounded index
    have slot := (stepAt.selected.bounds bounded index).2.2.2
    have later := ih current.2.2.2 (fun i mem => window i (List.mem_cons_of_mem _ mem))
    refine ⟨by dsimp only; omega, later.2.1, ?_⟩
    intro arg member
    rcases List.mem_cons.mp member with rfl | following
    · exact ⟨slot.1, slot.2, current.1, current.2.1, Nat.lt_of_lt_of_le current.2.2.1 later.1⟩
    · obtain ⟨lower, upper, start, progress, finish⟩ := later.2.2 arg following
      exact ⟨lower, upper, by omega, progress, finish⟩

theorem InputsAt.permutation {text : Text} {catalog callee} {g : InputGrammar text.bytes α}
    {first count position named seen inputs} (positive : 0 < count)
    (source : InputsAt text catalog callee g first (first + count - 1) (List.range' first count) position named seen inputs)
    (bounded : position ≤ text.bytes.length + 1) :
    (inputs.written.map fun arg => arg.selection.formal).Perm (List.range' first count) := by
  have window : ∀ i ∈ List.range' first count, first ≤ i ∧ i ≤ first + count - 1 := by
    intro i mem
    obtain ⟨offset, inside, rfl⟩ := List.mem_range'.mp mem
    exact ⟨by omega, by omega⟩
  have extents := source.extents bounded window
  apply selections_complete source.fresh.nodup
  · simp only [List.length_map, source.length, List.length_range']
  · intro formal present
    obtain ⟨arg, member, rfl⟩ := List.mem_map.mp present
    have inside := extents.2.2 arg member
    exact ⟨inside.1, by omega⟩

end Silver.ScalarFunctions.Occurrence
