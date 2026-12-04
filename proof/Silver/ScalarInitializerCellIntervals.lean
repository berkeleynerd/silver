module

public import Silver.ArrayBindingsRead

@[expose] public section

namespace Silver.ArrayBindings.InitializerCells
open Integer

/-- Raw physical slots can contain arbitrary pairs of machine endpoints. Source
    aggregates install ordered pairs only after checking the component subtype. -/
abbrev Storage := Nat → Interval

def cellBounds (raw : Interval) : Interval :=
  ⟨min raw.lower raw.upper, max raw.lower raw.upper⟩

theorem cellBounds_ordered (raw : Interval) :
    (cellBounds raw).lower ≤ (cellBounds raw).upper := by
  simp only [cellBounds]; omega

theorem cellBounds_nonempty (raw : Interval) : (cellBounds raw).isEmpty = false := by
  have ordered := cellBounds_ordered raw
  simp only [Interval.isEmpty, decide_eq_false_iff_not]; omega

theorem cellBounds_bounded {raw : Interval} (bounded : raw.Bounded) : (cellBounds raw).Bounded := by
  simp only [cellBounds, Interval.Bounded, InRange] at *; omega

theorem cellBounds_of_ordered {raw : Interval} (ordered : raw.lower ≤ raw.upper) :
    cellBounds raw = raw := by
  cases raw with
  | mk lower upper =>
    change lower ≤ upper at ordered
    change Interval.mk (min lower upper) (max lower upper) = ⟨lower, upper⟩
    rw [Int.min_eq_left ordered, Int.max_eq_right ordered]

def ofList (pairs : List Interval) : Storage := fun slot => pairs.getD (slot - 1) (.singleton 0)

theorem ofList_default (pairs : List Interval) (slot : Nat) (outside : pairs.length ≤ slot - 1) :
    ofList pairs slot = .singleton 0 := by
  simp [ofList, List.getD_eq_getElem?_getD, List.getElem?_eq_none outside]

theorem ofList_singletons (values : Initials) (slot : Nat) :
    cellBounds (ofList (values.map Interval.singleton) slot) = .singleton (initialValue values slot) := by
  simp only [ofList, initialValue, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases values[slot - 1]? <;> simp [cellBounds, Interval.singleton]

def hullFrom (cells : Storage) (first : Nat) : Nat → Interval
  | 0 => .empty
  | count + 1 => (hullFrom cells first count).join (cellBounds (cells (first + count)))

def hullModel (cells : Storage) (first last : Nat) : Interval := hullFrom cells first (last + 1 - first)

theorem hullFrom_zero (cells : Storage) (first : Nat) : hullFrom cells first 0 = .empty := rfl

theorem hullModel_step (cells : Storage) (first last : Nat) (ordered : first ≤ last) :
    hullModel cells first last = if first = last then cellBounds (cells first)
      else (hullModel cells first (last - 1)).join (cellBounds (cells last)) := by
  by_cases same : first = last
  · subst last
    simp [hullModel, hullFrom, Interval.join, Interval.normalize, show Interval.empty.isEmpty = true by decide,
      cellBounds_nonempty]
  · have count : last - 1 + 1 - first + 1 = last + 1 - first := by omega
    have slot : first + (last - 1 + 1 - first) = last := by omega
    simp only [same, ↓reduceIte, hullModel]
    rw [← count, hullFrom, slot]

theorem hullFrom_contains (cells : Storage) (first count : Nat) :
    ∀ offset < count, ∀ value, (cellBounds (cells (first + offset))).Contains value →
      (hullFrom cells first count).Contains value := by
  induction count with
  | zero => intro offset bound; omega
  | succ count ih =>
    intro offset bound value inside
    by_cases earlier : offset < count
    · exact Interval.join_left (ih offset earlier value inside)
    · have same : offset = count := by omega
      subst offset
      exact Interval.join_right inside

theorem hullFrom_nonempty (cells : Storage) (first count : Nat) (positive : 0 < count) :
    (hullFrom cells first count).isEmpty = false := by
  cases count with
  | zero => omega
  | succ n =>
    apply Interval.contains_nonempty
    apply Interval.join_right (value := (cellBounds (cells (first + n))).lower)
    exact ⟨by omega, cellBounds_ordered _⟩

theorem hullFrom_bounded (cells : Storage) (first count : Nat)
    (bounded : ∀ offset < count, (cells (first + offset)).Bounded) : (hullFrom cells first count).Bounded := by
  induction count with
  | zero => exact Interval.empty_bounded
  | succ count ih =>
    exact Interval.join_bounded (ih (fun i h => bounded i (by omega))) (cellBounds_bounded (bounded count (by omega)))

theorem hullFrom_extrema (cells : Storage) (first n : Nat) :
    (∃ i < n + 1, (hullFrom cells first (n + 1)).lower = (cellBounds (cells (first + i))).lower) ∧
    (∃ i < n + 1, (hullFrom cells first (n + 1)).upper = (cellBounds (cells (first + i))).upper) := by
  induction n with
  | zero =>
    have one : hullFrom cells first 1 = cellBounds (cells first) := by
      simp [hullFrom, Interval.join, Interval.normalize, show Interval.empty.isEmpty = true by decide,
        cellBounds_nonempty]
    exact ⟨⟨0, by omega, by simp [one]⟩, ⟨0, by omega, by simp [one]⟩⟩
  | succ n ih =>
    obtain ⟨⟨lo, hlo, low⟩, ⟨hi, hhi, high⟩⟩ := ih
    let before := hullFrom cells first (n + 1)
    let last := cellBounds (cells (first + (n + 1)))
    have joined : hullFrom cells first (n + 1 + 1) =
        ⟨min before.lower last.lower, max before.upper last.upper⟩ := by
      change before.join last = _
      simp only [Interval.join, show before.isEmpty = false from hullFrom_nonempty _ _ _ (by omega),
        show last.isEmpty = false from cellBounds_nonempty _, Bool.false_eq_true, ↓reduceIte]
    change before.lower = _ at low
    change before.upper = _ at high
    rw [joined]
    constructor
    · by_cases takeOld : before.lower ≤ last.lower
      · exact ⟨lo, by omega, by dsimp only; omega⟩
      · exact ⟨n + 1, by omega, by change min before.lower last.lower = last.lower; omega⟩
    · by_cases takeOld : last.upper ≤ before.upper
      · exact ⟨hi, by omega, by dsimp only; omega⟩
      · exact ⟨n + 1, by omega, by change max before.upper last.upper = last.upper; omega⟩

/-- The inclusive physical window contract, with no premise on the cells or
    on allocated names. Both extremes are attained even for reversed pairs. -/
theorem hullModel_contract (cells : Storage) {first last : Nat} (ordered : first ≤ last) :
    let result := hullModel cells first last
    result.isEmpty = false ∧
    (∀ i, first ≤ i → i ≤ last → ∀ v, (cellBounds (cells i)).Contains v → result.Contains v) ∧
    (∃ i, first ≤ i ∧ i ≤ last ∧ result.lower = (cellBounds (cells i)).lower) ∧
    (∃ i, first ≤ i ∧ i ≤ last ∧ result.upper = (cellBounds (cells i)).upper) := by
  have count : last + 1 - first = last - first + 1 := by omega
  obtain ⟨⟨a, ha, lo⟩, ⟨b, hb, hi⟩⟩ := hullFrom_extrema cells first (last - first)
  dsimp only [hullModel]
  rw [count]
  refine ⟨hullFrom_nonempty _ _ _ (by omega), ?_, ⟨first + a, by omega, by omega, lo⟩,
    ⟨first + b, by omega, by omega, hi⟩⟩
  intro i start stop value inside
  have same : first + (i - first) = i := by omega
  exact hullFrom_contains cells first _ (i - first) (by omega) value (by rwa [same])

def readBounds (names : Metadata) (cells : Storage) (elaborating : Bool) (target : Nat) (indices : Interval) : Interval :=
  let item := binding names target
  if elaborating then hullModel cells (elementSlot item indices.lower) (elementSlot item indices.upper)
  else item.componentBounds

def readViewBounds (names : Metadata) (cells : Storage) (elaborating : Bool) (target : Nat) (indices : Interval) : Interval :=
  readBounds names cells (elaborating && decide ((binding names target).viewSlot = 0)) target indices

theorem readViewBounds_fallback {names : Metadata} (cells : Storage) {elaborating : Bool} {target : Nat}
    (indices : Interval) (fallback : elaborating = false ∨ (binding names target).viewSlot ≠ 0) :
    readViewBounds names cells elaborating target indices = (binding names target).componentBounds := by
  rcases fallback with rfl | formal <;> simp_all [readViewBounds, readBounds]

theorem readViewBounds_nonempty {names : Metadata} (cells : Storage) (elaborating : Bool) (target : Nat)
    (indices : Interval) (valid : ValidBinding (binding names target))
    (inside : contains (binding names target) indices = true) :
    (readViewBounds names cells elaborating target indices).isEmpty = false := by
  unfold readViewBounds readBounds
  split
  · apply (hullModel_contract cells (first := elementSlot (binding names target) indices.lower)
      (last := elementSlot (binding names target) indices.upper) ?_).1
    simp only [elementSlot, contains, decide_eq_true_eq] at *; omega
  · simp only [ValidBinding, Interval.isEmpty, decide_eq_false_iff_not] at *; omega

theorem hullFrom_singletons (values : Initials) (first count : Nat) :
    hullFrom (ofList (values.map Interval.singleton)) first count = ArrayBindings.hullFrom values first count := by
  induction count with
  | zero => rfl
  | succ n ih => simp only [hullFrom, ArrayBindings.hullFrom, ih, ofList_singletons]

theorem hullModel_singletons (values : Initials) (first last : Nat) :
    hullModel (ofList (values.map Interval.singleton)) first last = ArrayBindings.hullModel values first last :=
  hullFrom_singletons _ _ _

theorem readBounds_singletons (names : Metadata) (values : Initials) (elaborating : Bool) (target : Nat) (indices : Interval) :
    readBounds names (ofList (values.map Interval.singleton)) elaborating target indices =
      ArrayBindings.readBounds names values elaborating target indices := by
  simp only [readBounds, ArrayBindings.readBounds, hullModel_singletons]

theorem readViewBounds_singletons (names : Metadata) (values : Initials) (elaborating : Bool) (target : Nat) (indices : Interval) :
    readViewBounds names (ofList (values.map Interval.singleton)) elaborating target indices =
      ArrayBindings.readViewBounds names values elaborating target indices := readBounds_singletons _ _ _ _ _

def WithinComponent (cell component : Interval) : Prop :=
  cell.lower ≤ cell.upper ∧ component.lower ≤ cell.lower ∧ cell.upper ≤ component.upper

/-- Each concrete value comes from this evaluation of the aggregate. Admission
    can use the same checked interval list for many different concrete lists. -/
structure SegmentFits (component : Interval) (pairs : List Interval) (values : List Int) : Prop where
  length : values.length = pairs.length
  fits : ∀ i (h : i < pairs.length), WithinComponent pairs[i] component ∧
    pairs[i].Contains (values.getD i 0)

/-- Install a checked suffix in a raw physical table. The prefix and unused
    tail can contain arbitrary pairs, independent of the declared component. -/
def install (before : Storage) (used : Nat) (pairs : List Interval) : Storage := fun slot =>
  if used < slot ∧ slot ≤ used + pairs.length then pairs.getD (slot - used - 1) (.singleton 0)
  else before slot

theorem install_outside (before : Storage) (used : Nat) (pairs : List Interval) {slot : Nat}
    (outside : slot ≤ used ∨ used + pairs.length < slot) : install before used pairs slot = before slot := by
  simp only [install, show ¬(used < slot ∧ slot ≤ used + pairs.length) by omega, ↓reduceIte]

theorem install_at (before : Storage) (used : Nat) (pairs : List Interval) (i : Nat) (h : i < pairs.length) :
    install before used pairs (used + 1 + i) = pairs[i] := by
  have inside : used < used + 1 + i ∧ used + 1 + i ≤ used + pairs.length := by omega
  have offset : used + 1 + i - used - 1 = i := by omega
  unfold install
  rw [ite_eq_left inside, offset]
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h, Option.getD_some]

/-- The native aggregate writes one cell at a time. This equation identifies
    that delta with the growing segment on every physical slot. -/
theorem install_append_cell (before : Storage) (used : Nat) (pairs : List Interval) (cell : Interval) :
    install before used (pairs ++ [cell]) = Integer.put (install before used pairs) (used + 1 + pairs.length) cell := by
  funext slot
  unfold Integer.put
  by_cases last : slot = used + 1 + pairs.length
  · subst slot
    rw [install_at _ _ _ pairs.length (by simp)]
    simp
  · rw [ite_eq_right last]
    by_cases old : used < slot ∧ slot ≤ used + pairs.length
    · let i := slot - used - 1
      have h : i < pairs.length := by dsimp [i]; omega
      have h' : i < (pairs ++ [cell]).length := by simp only [List.length_append, List.length_singleton]; omega
      have location : used + 1 + i = slot := by dsimp [i]; omega
      calc
        install before used (pairs ++ [cell]) slot = (pairs ++ [cell])[i] :=
          by simpa only [location] using install_at before used (pairs ++ [cell]) i h'
        _ = pairs[i] := List.getElem_append_left h
        _ = install before used pairs slot := by simpa only [location] using (install_at before used pairs i h).symm
    · have outside : slot ≤ used ∨ used + (pairs ++ [cell]).length < slot := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [install_outside before used (pairs ++ [cell]) outside,
        install_outside before used pairs (by omega)]

theorem install_partial (before : Storage) {sourceUsed parsed total : Nat} {component : Interval}
    {pairs : List Interval} (parsedBound : parsed ≤ total)
    (suffix : pairs.length = total - parsed) (space : sourceUsed + total ≤ maxElements)
    (checked : ∀ i (h : i < pairs.length), WithinComponent pairs[i] component) :
    let used := sourceUsed + parsed
    let after := install before used pairs
    used + pairs.length = sourceUsed + total ∧ used + pairs.length ≤ maxElements ∧
    (∀ slot, slot ≤ used → after slot = before slot) ∧
    (∀ i, i < pairs.length → WithinComponent (after (used + 1 + i)) component) := by
  dsimp only
  refine ⟨by omega, by omega, fun _ inside => install_outside _ _ _ (Or.inl inside), ?_⟩
  intro i h
  rw [install_at _ _ _ _ h]
  exact checked i h

theorem install_contains (before : Storage) (used : Nat) {component : Interval} {pairs : List Interval}
    {values : List Int} (checked : SegmentFits component pairs values) (i : Nat) (h : i < pairs.length) :
    (install before used pairs (used + 1 + i)).Contains (values.getD i 0) := by
  rw [install_at _ _ _ _ h]
  exact (checked.fits i h).2

theorem install_boolean_reservation (before : Storage) (used count i : Nat) (h : i < count) :
    install before used (List.replicate count (.singleton 0)) (used + 1 + i) = .singleton 0 := by
  rw [install_at _ _ _ _ (by simpa only [List.length_replicate] using h)]
  simp only [List.getElem_replicate]

def NamedFits (cells : Storage) (item : Binding) (store : Integer.Store) : Prop :=
  ∀ offset, offset < item.descriptor.length →
    let cell := cells (item.offset + 1 + offset)
    WithinComponent cell item.componentBounds ∧
      cell.Contains (item.descriptor.project store (item.bounds.lower + (offset : Int)))

theorem readViewBounds_contains_snapshot {names : Metadata} {cells : Storage} {store : Integer.Store}
    {target : Nat} {indices : Interval} {index : Int} (elaborating : Bool)
    (stored : (binding names target).viewSlot = 0) (fit : NamedFits cells (binding names target) store)
    (inside : contains (binding names target) indices = true) (selected : indices.Contains index) :
    (readViewBounds names cells elaborating target indices).Contains
      ((binding names target).descriptor.project store index) := by
  let item := binding names target
  let offset := (index - item.bounds.lower).toNat
  change contains item indices = true at inside
  simp only [contains, decide_eq_true_eq] at inside
  have within : offset < item.descriptor.length := by
    simp only [offset, Binding.descriptor, ArrayDescriptor.length, Interval.Contains] at *; omega
  have atIndex : item.bounds.lower + (offset : Int) = index := by
    simp only [offset, Interval.Contains] at *; omega
  obtain ⟨ready, concrete⟩ := fit offset within
  change WithinComponent (cells (elementSlot item index)) item.componentBounds at ready
  change (cells (elementSlot item index)).Contains (item.descriptor.project store (item.bounds.lower + (offset : Int))) at concrete
  rw [atIndex] at concrete
  cases elaborating with
  | false =>
    change item.componentBounds.Contains (item.descriptor.project store index)
    exact ⟨Int.le_trans ready.2.1 concrete.1, Int.le_trans concrete.2 ready.2.2⟩
  | true =>
    simp only [readViewBounds, stored, decide_true, Bool.and_self, readBounds, ↓reduceIte]
    have slots : elementSlot item indices.lower ≤ elementSlot item index ∧
        elementSlot item index ≤ elementSlot item indices.upper := by
      simp only [elementSlot, Interval.Contains] at *; omega
    apply (hullModel_contract cells (Nat.le_trans slots.1 slots.2)).2.1 _ slots.1 slots.2
    rwa [cellBounds_of_ordered ready.1]

theorem install_preserves_prior (before : Storage) (store : Integer.Store) (old fresh : Binding)
    (pairs : List Interval) (values : List Int) (length : values.length = fresh.descriptor.length)
    (occupied : old.offset + old.descriptor.length ≤ fresh.offset) (offset : Nat) (within : offset < old.descriptor.length) :
    install before fresh.offset pairs (old.offset + 1 + offset) = before (old.offset + 1 + offset) ∧
    old.descriptor.project (fresh.descriptor.initializeValues store values) (old.bounds.lower + (offset : Int)) =
      old.descriptor.project store (old.bounds.lower + (offset : Int)) := by
  have apart : old.descriptor.Disjoint fresh.descriptor := by
    left; simp only [Binding.descriptor] at *; omega
  exact ⟨install_outside _ _ _ (Or.inl (by omega)),
    ArrayDescriptor.initialize_preserves_other length apart (ArrayDescriptor.offset_within within)⟩

/-- The fresh named segment is computed from its checked interval rows and
    this execution's values. Earlier slots and earlier named objects keep
    their original intervals and concrete snapshots. -/
theorem install_named {before : Storage} {store : Integer.Store} {names : Metadata} {item : Binding}
    {pairs : List Interval} {values : List Int} (checked : SegmentFits item.componentBounds pairs values)
    (length : pairs.length = item.descriptor.length) (previous : ∀ old ∈ names, NamedFits before old store)
    (occupied : ∀ old ∈ names, old.offset + old.descriptor.length ≤ item.offset) :
    ∀ entry ∈ names ++ [item], NamedFits (install before item.offset pairs) entry
      (item.descriptor.initializeValues store values) := by
  intro entry member offset within
  rcases List.mem_append.mp member with old | fresh
  · obtain ⟨untouched, same⟩ := install_preserves_prior before store entry item pairs values
      (checked.length.trans length) (occupied entry old) offset within
    dsimp only
    rw [untouched, same]
    exact previous entry old offset within
  · have same := List.mem_singleton.mp fresh
    subst entry
    have index : offset < pairs.length := by omega
    have actual : offset < values.length := checked.length.symm ▸ index
    have written : item.descriptor.project (item.descriptor.initializeValues store values)
        (item.bounds.lower + (offset : Int)) = values[offset]! :=
      ArrayDescriptor.initialize_at (array := item.descriptor) actual
    dsimp only
    rw [install_at _ _ _ _ index, written]
    simpa only [getElem!_pos values offset actual, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem actual, Option.getD_some] using checked.fits offset index

end Silver.ArrayBindings.InitializerCells
