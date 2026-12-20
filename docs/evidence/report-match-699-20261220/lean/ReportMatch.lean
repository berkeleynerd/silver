/-!
Isolated #699 model for a local procedure in standalone Main.
Lists hold original bytes. Spans have one-based starts and counts.
-/

namespace Silver.ReportMatch

abbrev Bytes := List UInt8

structure Span where
  first : Nat
  count : Nat

structure Decl where
  owner : Nat
  name : Span

def Fits (p : Span) (size : Nat) : Prop :=
  1 ≤ p.first ∧ p.first ≤ size ∧ 0 < p.count ∧ p.count - 1 ≤ size - p.first

def slice (xs : Bytes) (p : Span) := (xs.drop (p.first - 1)).take p.count

def readAt (xs : Bytes) (p : Span) (j : Nat) := xs[p.first - 1 + j]?

theorem fits_iff (p : Span) (size : Nat) :
    Fits p size ↔ 1 ≤ p.first ∧ 0 < p.count ∧ p.first + (p.count - 1) ≤ size := by
  unfold Fits
  omega

theorem offset_bounds {p : Span} {size j : Nat} (h : Fits p size) (k : j < p.count) :
    1 ≤ p.first + j ∧ p.first + j ≤ size ∧
    p.first - 1 + j = (p.first + j) - 1 ∧ p.first - 1 + j < size := by
  unfold Fits at h
  omega

theorem read_exists {p : Span} {xs : Bytes} {j : Nat}
    (h : Fits p xs.length) (k : j < p.count) : ∃ b, readAt xs p j = some b := by
  have lt := (offset_bounds h k).2.2.2
  exact ⟨_, getElem?_pos xs _ lt⟩

theorem slice_length {xs : Bytes} {p : Span} (h : Fits p xs.length) :
    (slice xs p).length = p.count := by
  unfold Fits at h
  apply List.length_take_of_le
  rw [List.length_drop]
  omega

theorem slice_at (xs : Bytes) (p : Span) {j : Nat} (h : j < p.count) :
    (slice xs p)[j]? = readAt xs p j := by
  rw [slice, List.getElem?_take_of_lt h, List.getElem?_drop]
  rfl

/-- Character position of the ASCII fold. -/
def fold (b : UInt8) : Nat :=
  if 65 ≤ b.toNat ∧ b.toNat ≤ 90 then b.toNat + 32 else b.toNat

def opening : Bytes := [34, 77, 97, 105, 110, 46]

theorem opening_length : opening.length = 6 := rfl

theorem fold_byte (b : UInt8) : fold b < 256 := by
  have h : b.toNat < 256 := b.toNat_lt_size
  unfold fold
  split <;> omega

theorem quote_iff (x : Option UInt8) :
    x.map fold = some (fold 34) ↔ x = some 34 := by
  cases x with
  | none => simp
  | some b =>
    simp only [Option.map_some, Option.some.injEq]
    rw [← UInt8.toNat_inj]
    have q : fold 34 = 34 := by decide
    have n : (34 : UInt8).toNat = 34 := by decide
    rw [q, n]
    unfold fold
    split <;> omega

def Owns (src : Bytes) (owner : Nat) (item : Decl) : Prop :=
  0 < owner ∧ item.owner = owner ∧ Fits item.name src.length ∧ item.name.count ≤ 4096

def Ready (src text : Bytes) (owner : Nat) (item : Decl) (field : Span) : Prop :=
  Owns src owner item ∧ Fits field text.length ∧ field.count = (6 + item.name.count) + 1

/-- The pointwise SPARK contract, with the closing quote tested exactly. -/
def Spells (src text : Bytes) (owner : Nat) (item : Decl) (field : Span) : Prop :=
  Ready src text owner item field ∧
  readAt text field (field.count - 1) = some 34 ∧
  (∀ j < 6, (readAt text field j).map fold = opening[j]?.map fold) ∧
  (∀ j < item.name.count,
    (readAt text field (6 + j)).map fold = (readAt src item.name j).map fold)

/-- The comparison on the whole quoted token. No field width assumption. -/
def Joined (src text : Bytes) (owner : Nat) (item : Decl) (field : Span) : Prop :=
  Owns src owner item ∧ Fits field text.length ∧
  (slice text field).map fold = (opening ++ slice src item.name ++ [34]).map fold

theorem ready_bounds {src text : Bytes} {owner : Nat} {item : Decl} {field : Span}
    (h : Ready src text owner item field) :
    1 ≤ item.name.count ∧ 5 + item.name.count < 268435456 ∧ field.count ≤ 4103 ∧
    field.first + (field.count - 1) ≤ text.length ∧
    (∀ j < 6, j + 1 ≤ opening.length ∧ field.first + j ≤ text.length) ∧
    (∀ j < item.name.count, 6 + j < field.count - 1 ∧
      field.first + (6 + j) ≤ text.length ∧ item.name.first + j ≤ src.length) := by
  obtain ⟨⟨_, _, hn, cap⟩, hf, width⟩ := h
  rw [fits_iff] at hn hf
  rw [opening_length]
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
  · intro j _
    omega
  · intro j _
    omega

theorem last_position (n : Nat) (h : 0 < n) :
    Fits ⟨n, 1⟩ n ∧ ¬ n + 1 ≤ n := by
  simp [Fits]
  omega

/-- Equality with two adjacent segments and a final element. -/
theorem parts (xs a b : List Nat) (z : Nat)
    (width : xs.length = a.length + b.length + 1) :
    xs = a ++ b ++ [z] ↔
    xs[a.length + b.length]? = some z ∧
    (∀ j < a.length, xs[j]? = a[j]?) ∧
    (∀ j < b.length, xs[a.length + j]? = b[j]?) := by
  have last : (a ++ b ++ [z])[a.length + b.length]? = some z := by
    rw [← List.length_append, List.getElem?_concat_length]
  have left (j : Nat) (hj : j < a.length) : (a ++ b ++ [z])[j]? = a[j]? := by
    rw [List.getElem?_append_left (by rw [List.length_append]; omega),
        List.getElem?_append_left hj]
  have right (j : Nat) (hj : j < b.length) :
      (a ++ b ++ [z])[a.length + j]? = b[j]? := by
    rw [List.getElem?_append_left (by rw [List.length_append]; omega),
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  constructor
  · intro eq
    rw [eq]
    exact ⟨last, left, right⟩
  · rintro ⟨q, ha, hb⟩
    apply List.ext_getElem?
    intro i
    by_cases hi : i < a.length
    · exact (ha i hi).trans (left i hi).symm
    by_cases hj : i < a.length + b.length
    · have k : i - a.length < b.length := by omega
      have eq := (hb _ k).trans (right _ k).symm
      rwa [Nat.add_sub_of_le (by omega : a.length ≤ i)] at eq
    by_cases hk : i = a.length + b.length
    · rw [hk, q, last]
    rw [getElem?_neg xs i (by omega), getElem?_neg _ i (by simp; omega)]

theorem contents {src text : Bytes} {item : Decl} {field : Span}
    (hs : Fits item.name src.length) (hf : Fits field text.length)
    (w : field.count = 6 + item.name.count + 1) :
    (slice text field).map fold = (opening ++ slice src item.name ++ [34]).map fold ↔
    readAt text field (field.count - 1) = some 34 ∧
    (∀ j < 6, (readAt text field j).map fold = opening[j]?.map fold) ∧
    (∀ j < item.name.count,
      (readAt text field (6 + j)).map fold = (readAt src item.name j).map fold) := by
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [parts _ _ _ _ (by simp only [List.length_map, opening_length, slice_length hs,
    slice_length hf, w])]
  simp only [List.length_map, opening_length, slice_length hs, List.getElem?_map]
  have last : 6 + item.name.count = field.count - 1 := by omega
  have close := slice_at text field (j := 6 + item.name.count) (by omega)
  rw [close, last, quote_iff]
  apply and_congr_right
  intro _
  apply and_congr
  · apply forall_congr'
    intro j
    by_cases hj : j < 6
    · rw [slice_at text field (by omega : j < field.count)]
    · simp [hj]
  · apply forall_congr'
    intro j
    by_cases hj : j < item.name.count
    · rw [slice_at text field (by omega : 6 + j < field.count), slice_at src item.name hj]
    · simp [hj]

theorem spells_iff_joined (src text : Bytes) (owner : Nat) (item : Decl) (field : Span) :
    Spells src text owner item field ↔ Joined src text owner item field := by
  constructor
  · rintro ⟨⟨own, hf, w⟩, tests⟩
    exact ⟨own, hf, (contents own.2.2.1 hf w).mpr tests⟩
  · rintro ⟨own, hf, eq⟩
    have hs := own.2.2.1
    have w := congrArg List.length eq
    simp only [List.length_map, List.length_append, List.length_cons, List.length_nil,
      opening_length, slice_length hs, slice_length hf] at w
    exact ⟨⟨own, hf, w⟩, (contents hs hf w).mp eq⟩

/-- Unquoted expected value for the standalone Main branch. -/
def expected (src : Bytes) (item : Decl) : Bytes :=
  [77, 97, 105, 110, 46] ++ slice src item.name

/-- Shape of Raw_Case_String_Equal at Exact_Prefix = 0, with the
    proposed name guard. The difference Last - First is count - 1. -/
def Raw (src text : Bytes) (owner : Nat) (item : Decl) (field : Span) : Prop :=
  Owns src owner item ∧ Fits field text.length ∧
  (expected src item).length < 268435456 ∧
  field.count - 1 = (expected src item).length + 1 ∧
  readAt text field 0 = some 34 ∧ readAt text field (field.count - 1) = some 34 ∧
  (∀ i < (expected src item).length,
    (readAt text field (1 + i)).map fold = (expected src item)[i]?.map fold)

theorem raw_contents {text value : Bytes} {field : Span}
    (hf : Fits field text.length) (w : field.count = 1 + value.length + 1) :
    (slice text field).map fold = [fold 34] ++ value.map fold ++ [fold 34] ↔
    readAt text field 0 = some 34 ∧ readAt text field (field.count - 1) = some 34 ∧
    (∀ i < value.length, (readAt text field (1 + i)).map fold = value[i]?.map fold) := by
  have len : [fold 34].length = 1 := rfl
  rw [parts _ _ _ _ (by rw [List.length_map, len, List.length_map, slice_length hf, w])]
  simp only [len, List.length_map, List.getElem?_map]
  have last : 1 + value.length = field.count - 1 := by omega
  rw [slice_at text field (by omega : 1 + value.length < field.count), last, quote_iff]
  have first : (∀ j < 1, (readAt text field j).map fold = [fold 34][j]?) ↔
      readAt text field 0 = some 34 := by
    constructor
    · exact fun h => (quote_iff _).mp (h 0 (by decide))
    · intro h j hj
      have hj0 : j = 0 := by omega
      subst j
      exact (quote_iff _).mpr h
  rw [← first]
  constructor
  · rintro ⟨close, start, mid⟩
    refine ⟨?_, close, ?_⟩
    · intro j hj
      rw [← slice_at text field (by omega : j < field.count)]
      exact start j hj
    · intro i hi
      rw [← slice_at text field (by omega : 1 + i < field.count)]
      exact mid i hi
  · rintro ⟨start, close, mid⟩
    refine ⟨close, ?_, ?_⟩
    · intro j hj
      rw [slice_at text field (by omega : j < field.count)]
      exact start j hj
    · intro i hi
      rw [slice_at text field (by omega : 1 + i < field.count)]
      exact mid i hi

theorem joined_iff_raw (src text : Bytes) (owner : Nat) (item : Decl) (field : Span) :
    Joined src text owner item field ↔ Raw src text owner item field := by
  have token : (opening ++ slice src item.name ++ [34]).map fold =
      [fold 34] ++ (expected src item).map fold ++ [fold 34] := by
    change (([34] ++ expected src item) ++ [34]).map fold = _
    rw [List.map_append, List.map_append]
    rfl
  unfold Joined Raw
  rw [token]
  constructor
  · rintro ⟨own, hf, eq⟩
    have w := congrArg List.length eq
    simp only [List.length_map, List.length_append, List.length_cons, List.length_nil,
      slice_length hf] at w
    have cap := own.2.2.2
    have size : (expected src item).length = 5 + item.name.count := by
      rw [expected, List.length_append, slice_length own.2.2.1]
      rfl
    exact ⟨own, hf, by omega, by omega, (raw_contents hf w).mp eq⟩
  · rintro ⟨own, hf, _, diff, tests⟩
    have w : field.count = 1 + (expected src item).length + 1 := by omega
    exact ⟨own, hf, (raw_contents hf w).mpr tests⟩

/-- Preservation is required only on the selected quoted bytes. -/
def Preserved (text raw : Bytes) (field original : Span) : Prop :=
  Fits field text.length ∧ Fits original raw.length ∧ field.count = original.count ∧
  ∀ i < field.count, readAt text field i = readAt raw original i

theorem preserved_slice {text raw : Bytes} {field original : Span}
    (h : Preserved text raw field original) :
    slice text field = slice raw original := by
  obtain ⟨hf, ho, width, same⟩ := h
  apply List.ext_getElem?
  intro i
  by_cases hi : i < field.count
  · rw [slice_at text field hi, slice_at raw original (width ▸ hi), same i hi]
  · rw [getElem?_neg _ _ (by rw [slice_length hf]; omega),
        getElem?_neg _ _ (by rw [slice_length ho]; omega)]

theorem projected_iff_raw (src : Bytes) (owner : Nat) (item : Decl)
    {text raw : Bytes} {field original : Span} (h : Preserved text raw field original) :
    Spells src text owner item field ↔ Raw src raw owner item original := by
  rw [spells_iff_joined, ← joined_iff_raw]
  unfold Joined
  simp only [preserved_slice h, h.1, h.2.1]

/-- Changing bytes elsewhere can be invisible to this comparison. -/
theorem same_name {src other : Bytes} (text : Bytes) (owner : Nat) (item : Decl) (field : Span)
    (hs : Fits item.name src.length) (ho : Fits item.name other.length)
    (same : slice src item.name = slice other item.name) :
    Spells src text owner item field ↔ Spells other text owner item field := by
  rw [spells_iff_joined, spells_iff_joined]
  simp only [Joined, Owns, hs, ho, same]

end Silver.ReportMatch
