/-!
Conditional arithmetic for #689. A list contains one length for each
distinct live buffer in load order. Positions use natural numbers to test
whether the signed operations, including intermediate results, fit.
-/

namespace Silver.Discovery

/-- Least aligned extent for n bytes and the EOF at offset n. -/
def extent (n : Nat) := 4096 * (n / 4096 + 1)

theorem extent_spec (n : Nat) :
    n + 1 ≤ extent n ∧ extent n % 4096 = 0 ∧
      ∀ m : Nat, n + 1 ≤ m → m % 4096 = 0 → extent n ≤ m := by
  unfold extent
  refine ⟨by omega, by omega, ?_⟩
  intro m _ _
  omega

/-- Last written block starts at floor(EOF / 4096) * 4096.
    The loop still advances once after this write. -/
def advance (lo n : Nat) := ((lo + n) / 4096) * 4096 + 4096

/-- Next file's start, using the previous EOF plus one block before division. -/
def nextStart (lo n : Nat) := ((lo + n + 4096) / 4096) * 4096

theorem next_eq_advance (lo n : Nat) : nextStart lo n = advance lo n := by
  unfold nextStart advance
  omega

theorem advance_eq_extent (lo n : Nat) (aligned : lo % 4096 = 0) :
    advance lo n = lo + extent n := by
  unfold advance extent
  omega

theorem advance_fits (lo n : Nat) :
    advance lo n ≤ 2147483647 ↔ lo + n + 4096 ≤ 2147483647 := by
  unfold advance
  omega

/-- File length, EOF, then the write index and both increments for
    every occupied aligned block, including the block containing EOF. -/
def fileFits (lo n : Nat) : Prop :=
  n ≤ 2147483647 ∧ lo + n ≤ 2147483647 ∧
  ∀ sp : Nat, lo ≤ sp → sp ≤ lo + n → sp % 4096 = 0 →
    sp / 4096 ≤ 524288 ∧ sp + 4096 ≤ 2147483647 ∧ sp / 4096 + 1 ≤ 2147483647

theorem file_iff (lo n : Nat) (aligned : lo % 4096 = 0) :
    fileFits lo n ↔ lo + n ≤ 2147479551 := by
  constructor
  · rintro ⟨_, _, blocks⟩
    have step := (blocks (((lo + n) / 4096) * 4096)
      (by omega) (by omega) (by omega)).2.1
    have h := (advance_fits lo n).mp step
    omega
  · intro h
    refine ⟨by omega, by omega, ?_⟩
    intro sp _ _ _
    omega

/-- Starting at a representable aligned position, charge each fresh file.
    A repeated path that reuses an existing buffer adds no length here. -/
def retained (lo : Nat) : List Nat → Prop
  | [] => lo ≤ 2147483647
  | n :: ns => fileFits lo n ∧ retained (nextStart lo n) ns

def total : List Nat → Nat
  | [] => 0
  | n :: ns => extent n + total ns

theorem retained_iff (ns : List Nat) (lo : Nat) (aligned : lo % 4096 = 0) :
    retained lo ns ↔ lo + total ns ≤ 2147483647 := by
  induction ns generalizing lo with
  | nil => simp [retained, total]
  | cons n ns ih =>
    have step := advance_eq_extent lo n aligned
    have fits := advance_fits lo n
    have aligned' : nextStart lo n % 4096 = 0 := by unfold nextStart; omega
    rw [retained, file_iff lo n aligned, ih _ aligned', next_eq_advance, total]
    omega

theorem total_aligned (ns : List Nat) : total ns % 4096 = 0 := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [total]
    have h := (extent_spec n).2.1
    omega

theorem append_file (ns : List Nat) (n : Nat) :
    total (ns ++ [n]) = total ns + extent n := by
  induction ns with
  | nil => simp [total]
  | cons m ns ih =>
    simp only [List.cons_append, total, ih, Nat.add_assoc]

/-- A single inequality also pays for the entire retained prefix. -/
theorem main_iff (ns : List Nat) (n : Nat) :
    retained 0 (ns ++ [n]) ↔ total ns + n ≤ 2147479551 := by
  rw [retained_iff _ _ rfl, append_file, Nat.zero_add,
      ← advance_eq_extent _ _ (total_aligned ns), advance_fits]
  omega

theorem one_configuration (c n : Nat) (a : 4096 ≤ c) (b : c < 8192) :
    retained 0 ([541, c] ++ [n]) ↔ n ≤ 2147467263 := by
  rw [main_iff]
  simp only [total, extent]
  omega

theorem two_configurations (c d n : Nat)
    (a : 4096 ≤ c) (b : c < 8192) (e : 4096 ≤ d) (f : d < 8192) :
    retained 0 ([541, c, d] ++ [n]) ↔ n ≤ 2147459071 := by
  rw [main_iff]
  simp only [total, extent]
  omega

/-- The two observed pairs of configuration lengths and 4096-byte Main.
    The mapping from temporary directory names to lengths is external. -/
theorem two_paths :
    total [541, 8191, 8191] = 20480 ∧ total [541, 8192, 8192] = 28672 ∧
    total [541, 8191, 8191, 4096] = 28672 ∧
    total [541, 8192, 8192, 4096] = 36864 := by decide

theorem shifted_limit (n : Nat) :
    retained 0 ([541, 8192, 8192] ++ [n]) ↔ n ≤ 2147450879 := by
  rw [main_iff, two_paths.2.1]
  omega

/-- A length and EOF can both fit while the last SP increment cannot. -/
theorem first_bad_block :
    20480 + 2147459072 = 2147479552 ∧
    2147479552 / 4096 = 524287 ∧
    advance 20480 2147459072 = 2147483648 ∧
    ¬fileFits 20480 2147459072 := by
  rw [file_iff _ _ rfl]
  decide

/-- A single extra byte only costs another block when EOF leaves the
    last slot in the previous block. -/
theorem extra_byte (n : Nat) :
    extent (n + 1) = extent n + if n % 4096 = 4095 then 4096 else 0 := by
  unfold extent
  split <;> omega

/-- One generated file crosses the boundary for translation. -/
theorem translation_paths :
    total [541, 8191] = 12288 ∧ total [541, 8192] = 16384 := by decide

/-- The previous native limit now fails at EOF addition. One byte
    past the shifted limit fails later, on the block increment. -/
theorem shifted_witness :
    retained 0 ([541, 8191, 8191] ++ [2147459071]) ∧
    2147459071 ≤ 2147483647 ∧ 28672 + 2147459071 > 2147483647 ∧
    28672 + 2147450880 ≤ 2147483647 ∧ advance 28672 2147450880 = 2147483648 ∧
    ¬retained 0 ([541, 8192, 8192] ++ [2147450880]) := by
  rw [main_iff, two_paths.1, shifted_limit]
  decide

end Silver.Discovery
