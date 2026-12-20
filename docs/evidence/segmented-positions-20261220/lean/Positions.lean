/-!
Research for #684. Each logical block holds `last + 1` bytes, so the
offset type has exactly the values 0 .. last. Reads can be shorter.
One source instance has byte indices 0 .. length-1 and EOF at length.
-/

namespace Silver.Segments

structure Origin where
  unitId : Nat
  virtualId : Option Nat
  deriving DecidableEq

structure Position (last : Nat) where
  origin : Origin
  block : Nat
  offset : Fin (last + 1)
  deriving DecidableEq

variable {last : Nat}

def locate (last : Nat) (s : Origin) (i : Nat) : Position last :=
  ⟨s, i / (last + 1), ⟨i % (last + 1), Nat.mod_lt _ (by omega)⟩⟩

def index (p : Position last) : Nat :=
  (last + 1) * p.block + p.offset.val

@[simp] theorem locate_origin (s : Origin) (i : Nat) :
    (locate last s i).origin = s := rfl

@[simp] theorem index_locate (s : Origin) (i : Nat) :
    index (locate last s i) = i := Nat.div_add_mod i (last + 1)

@[simp] theorem locate_index (p : Position last) :
    locate last p.origin (index p) = p := by
  rcases p with ⟨s, b, ⟨o, ho⟩⟩
  have hdiv : ((last + 1) * b + o) / (last + 1) = b := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ho, Nat.zero_add]
  simp [locate, index, hdiv, Nat.mod_eq_of_lt ho]

theorem locate_injective (a b : Origin) (i j : Nat) :
    locate last a i = locate last b j ↔ a = b ∧ i = j := by
  constructor
  · intro h
    exact ⟨congrArg Position.origin h, by simpa using congrArg index h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Local step. No reconstruction of a single absolute index is required. -/
def advance (p : Position last) : Position last :=
  if h : p.offset.val < last then
    ⟨p.origin, p.block, ⟨p.offset.val + 1, by omega⟩⟩
  else
    ⟨p.origin, p.block + 1, 0⟩

theorem advance_correct (p : Position last) :
    advance p = locate last p.origin (index p + 1) := by
  have h : index (advance p) = index p + 1 := by
    unfold advance
    split <;> simp only [index, Nat.mul_succ, Fin.val_zero] <;> omega
  have origin : (advance p).origin = p.origin := by unfold advance; split <;> rfl
  rw [← h, ← origin, locate_index]

theorem exact_boundary (s : Origin) (b : Nat) :
    advance (⟨s, b, ⟨last, Nat.lt_succ_self last⟩⟩ : Position last) =
      ⟨s, b + 1, 0⟩ ∧
    locate last s ((last + 1) * (b + 1)) = ⟨s, b + 1, 0⟩ := by
  constructor
  · simp [advance]
  · exact locate_index (⟨s, b + 1, 0⟩ : Position last)

theorem past_any_bound (s : Origin) (limit : Nat) :
    ∃ p : Position last, p.origin = s ∧ limit < index p ∧
      advance p ≠ p ∧ index (advance p) = index p + 1 := by
  refine ⟨locate last s (limit + 1), rfl, by simp, ?_, by simp [advance_correct]⟩
  intro h
  have := congrArg index h
  simp [advance_correct] at this

/- Refinement of the block field into a group count and a local block
number. The natural group count models the depth of the SPARK chain. -/

abbrev Grouped (last top : Nat) := Position top × Fin (last + 1)

variable {top : Nat}

def group (top : Nat) (p : Position last) : Grouped last top :=
  (locate top p.origin p.block, p.offset)

def ungroup (q : Grouped last top) : Position last :=
  ⟨q.1.origin, index q.1, q.2⟩

theorem group_roundtrip (p : Position last) :
    ungroup (group top p) = p := by simp [ungroup, group]

theorem ungroup_roundtrip (q : Grouped last top) :
    group top (ungroup q) = q := by simp [ungroup, group]

def carry (q : Grouped last top) : Grouped last top :=
  if h : q.2.val < last then (q.1, ⟨q.2.val + 1, by omega⟩)
  else (advance q.1, 0)

theorem carry_correct (q : Grouped last top) :
    ungroup (carry q) = advance (ungroup q) := by
  unfold carry
  split
  · simp [ungroup, advance, *]
  · rw [advance_correct q.1]
    simp [ungroup, advance, *]

theorem carry_group (p : Position last) :
    carry (group top p) = group top (advance p) := by
  have h := carry_correct (group top p)
  rw [group_roundtrip] at h
  exact (ungroup_roundtrip _).symm.trans (congrArg (group top) h)

theorem signed_edge (s : Origin) :
    let before := group 268435455 (locate 7 s 2147483647)
    let after := group 268435455 (locate 7 s 2147483648)
    before = (⟨s, 0, ⟨268435455, by decide⟩⟩, ⟨7, by decide⟩) ∧ after = (⟨s, 1, 0⟩, 0) ∧
      carry before = after := by
  refine ⟨?_, ?_, ?_⟩
  · let q : Grouped 7 268435455 :=
      (⟨s, 0, ⟨268435455, by decide⟩⟩, ⟨7, by decide⟩)
    have h := ungroup_roundtrip q
    rw [← locate_index (ungroup q)] at h
    simp only [q, ungroup, index, Nat.mul_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceMul] at h
    exact h
  · let q : Grouped 7 268435455 := (⟨s, 1, 0⟩, 0)
    have h := ungroup_roundtrip q
    rw [← locate_index (ungroup q)] at h
    simp only [q, ungroup, index, Fin.val_zero, Nat.mul_one, Nat.add_zero,
      Nat.reduceAdd, Nat.reduceMul] at h
    exact h
  · rw [carry_group, advance_correct, locate_origin, index_locate]

/-- Even arbitrary relabeling into the inclusive interval [lo, hi]
cannot be injective if the byte count exceeds hi - lo. EOF counts too. -/
theorem one_field_limit (len : Nat) (lo hi : Int) (code : Nat → Int)
    (fits : ∀ i ≤ len, lo ≤ code i ∧ code i ≤ hi)
    (unique : ∀ i ≤ len, ∀ j ≤ len, code i = code j → i = j) :
    (len : Int) ≤ hi - lo := by
  let shifted := fun i => (code i - lo).toNat
  have nodup : ((List.range (len + 1)).map shifted).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro a b ha hb hne heq
    simp only [List.mem_range, Nat.lt_succ_iff] at ha hb
    have := fits a ha
    have := fits b hb
    apply hne
    apply unique a ha b hb
    unfold shifted at heq
    omega
  have sub : (List.range (len + 1)).map shifted ⊆ List.range ((hi - lo).toNat + 1) := by
    intro x hx
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hx
    simp only [List.mem_range, Nat.lt_succ_iff] at hi' ⊢
    have := fits i hi'
    unfold shifted
    omega
  have bound := nodup.length_le_of_subset sub
  simp only [List.length_map, List.length_range] at bound
  have := fits 0 (Nat.zero_le _)
  omega

theorem nonnegative_signed32 (code : Nat → Int)
    (fits : ∀ i ≤ 2147483648, 0 ≤ code i ∧ code i ≤ 2147483647) :
    ¬ (∀ i ≤ 2147483648, ∀ j ≤ 2147483648, code i = code j → i = j) := by
  intro h
  have := one_field_limit _ _ _ code fits h
  omega

/- The logical location counts consumed bytes. The window length is
bounded, though the consumed and unfetched parts have no global bound. -/

abbrev Bytes := List UInt8

structure Cursor (last : Nat) where
  here : Position last
  consumed : Bytes
  unread : Bytes
  unfetched : Bytes

def Invariant (s : Origin) (original : Bytes) (c : Cursor last) : Prop :=
  c.consumed ++ c.unread ++ c.unfetched = original ∧
  c.here = locate last s c.consumed.length ∧ c.unread.length ≤ last + 1

inductive Step : Cursor last → Cursor last → Prop where
  | refill (p : Position last) (done chunk rest : Bytes)
      (nonempty : 0 < chunk.length) (fits : chunk.length ≤ last + 1) :
      Step ⟨p, done, [], chunk ++ rest⟩ ⟨p, done, chunk, rest⟩
  | consume (p : Position last) (done : Bytes) (b : UInt8) (tail rest : Bytes) :
      Step ⟨p, done, b :: tail, rest⟩ ⟨advance p, done ++ [b], tail, rest⟩

def fuel (c : Cursor last) : Nat := c.unread.length + 2 * c.unfetched.length

theorem step_decreases {c d : Cursor last} (h : Step c d) : fuel d < fuel c := by
  cases h <;> simp [fuel] <;> omega

theorem initial (s : Origin) (original : Bytes) :
    Invariant s original (⟨locate last s 0, [], [], original⟩ : Cursor last) := by
  simp [Invariant]

theorem step_preserves {c d : Cursor last} (s : Origin) (original : Bytes)
    (h : Step c d) (ok : Invariant s original c) : Invariant s original d := by
  cases h with
  | refill p done chunk rest nonempty fits =>
    simpa [Invariant, fits] using ok
  | consume p done b tail rest =>
    simp only [Invariant] at ok ⊢
    obtain ⟨rfl, rfl, bound⟩ := ok
    simp only [List.length_cons] at bound
    simp [advance_correct]
    omega

theorem finished {c : Cursor last} (s : Origin) (original : Bytes)
    (ok : Invariant s original c) (hu : c.unread = []) (hf : c.unfetched = []) :
    c.consumed = original ∧ c.here = locate last s original.length := by
  simp [Invariant, hu, hf] at ok
  exact ⟨ok.1, by rw [ok.2, ok.1]⟩

/- Executable observation of a traversal. Each successful read contributes
one nonempty chunk and every element is tagged *before* stepping. -/

abbrev Trace (last : Nat) := List (Position last × UInt8) × Position last

def scan (p : Position last) : Bytes → Trace last
  | [] => ([], p)
  | b :: bs =>
      let rest := scan (advance p) bs
      ((p, b) :: rest.1, rest.2)

def traverse (p : Position last) : List Bytes → Trace last
  | [] => ([], p)
  | w :: ws =>
      let head := scan p w
      let rest := traverse head.2 ws
      (head.1 ++ rest.1, rest.2)

theorem scan_append (p : Position last) (a b : Bytes) :
    scan p (a ++ b) =
      ((scan p a).1 ++ (scan (scan p a).2 b).1, (scan (scan p a).2 b).2) := by
  induction a generalizing p with
  | nil => simp [scan]
  | cons x xs ih => simp [scan, ih]

theorem traverse_eq (p : Position last) (windows : List Bytes) :
    traverse p windows = scan p windows.flatten := by
  induction windows generalizing p with
  | nil => rfl
  | cons w ws ih => simp [traverse, ih, scan_append]

theorem scan_bytes (p : Position last) (bs : Bytes) :
    (scan p bs).1.map Prod.snd = bs := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => simp [scan, ih]

theorem scan_eof (s : Origin) (start : Nat) (bs : Bytes) :
    (scan (locate last s start) bs).2 = locate last s (start + bs.length) := by
  induction bs generalizing start with
  | nil => rfl
  | cons b bs ih =>
    simp [scan, advance_correct, ih, Nat.add_assoc, Nat.add_comm 1]

theorem scan_at (s : Origin) (start i : Nat) (bs : Bytes) :
    (scan (locate last s start) bs).1[i]? =
      bs[i]?.map (fun b => (locate last s (start + i), b)) := by
  induction bs generalizing start i with
  | nil => simp [scan]
  | cons b bs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [scan, advance_correct, ih, Nat.add_assoc, Nat.add_comm 1]

inductive Stop where
  | eof
  | fault
  deriving DecidableEq

def ValidWindows (last : Nat) (windows : List Bytes) : Prop :=
  ∀ w ∈ windows, 0 < w.length ∧ w.length ≤ last + 1

inductive Reach (start : Cursor last) : Cursor last → Prop where
  | refl : Reach start start
  | step {c d : Cursor last} : Reach start c → Step c d → Reach start d

theorem consume_all {start : Cursor last} (p : Position last) (done w rest : Bytes)
    (h : Reach start ⟨p, done, w, rest⟩) :
    Reach start ⟨(scan p w).2, done ++ w, [], rest⟩ := by
  induction w generalizing p done with
  | nil => simpa [scan] using h
  | cons b bs ih =>
    simpa [scan] using ih _ _ (h.step (.consume p done b bs rest))

/-- Every valid partition realizes a path of actual refill and consume
steps, with exactly the endpoint computed by the trace function. -/
theorem traverse_steps {start : Cursor last} (p : Position last) (done : Bytes)
    (ws : List Bytes) (valid : ValidWindows last ws)
    (h : Reach start ⟨p, done, [], ws.flatten⟩) :
    Reach start ⟨(traverse p ws).2, done ++ ws.flatten, [], []⟩ := by
  induction ws generalizing p done with
  | nil => simpa [traverse] using h
  | cons w ws ih =>
    obtain ⟨pos, fits⟩ := valid w (by simp)
    have filled := h.step (.refill p done w ws.flatten pos fits)
    have empty := consume_all p done w ws.flatten filled
    have tail : ValidWindows last ws :=
      fun v hv => valid v (List.mem_cons_of_mem _ hv)
    simpa [traverse] using ih _ _ tail empty

theorem partition_exists (original : Bytes) :
    ∃ ws, ValidWindows last ws ∧ ws.flatten = original := by
  induction original with
  | nil => exact ⟨[], by simp [ValidWindows], rfl⟩
  | cons b bs ih =>
    obtain ⟨ws, ok, eq⟩ := ih
    refine ⟨[b] :: ws, ?_, by simp [eq]⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | h
    · simp
    · exact ok w h

def observe (last : Nat) (s : Origin) (windows : List Bytes) (stop : Stop) :
    Option (Trace last) :=
  if stop = .eof ∧ (∀ w ∈ windows, 0 < w.length ∧ w.length ≤ last + 1) then
    some (traverse (locate last s 0) windows)
  else none

theorem observe_iff (s : Origin) (ws : List Bytes) (stop : Stop) (t : Trace last) :
    observe last s ws stop = some t ↔
      stop = .eof ∧ ValidWindows last ws ∧ scan (locate last s 0) ws.flatten = t := by
  unfold observe ValidWindows
  split
  · next h =>
      rw [Option.some.injEq, traverse_eq]
      exact ⟨fun eq => ⟨h.1, h.2, eq⟩, fun ok => ok.2.2⟩
  · next h =>
      constructor
      · intro heq
        contradiction
      · rintro ⟨he, hw, _⟩
        exact False.elim (h ⟨he, hw⟩)

theorem scan_identity (s r : Origin) (a b : Bytes) :
    scan (locate last s 0) a = scan (locate last r 0) b ↔ s = r ∧ a = b := by
  constructor
  · intro h
    have he := congrArg Prod.snd h
    have hb := congrArg (fun t : Trace last => t.1.map Prod.snd) h
    simp only [scan_eof, locate_injective] at he
    exact ⟨he.1, by simpa only [scan_bytes] using hb⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Compare only two completed traces. Two failures cannot qualify. -/
theorem same_observation (s r : Origin) (a b : List Bytes) (x y : Stop) :
    (∃ t, observe last s a x = some t ∧ observe last r b y = some t) ↔
    x = .eof ∧ y = .eof ∧ ValidWindows last a ∧ ValidWindows last b ∧
      s = r ∧ a.flatten = b.flatten := by
  simp only [observe_iff]
  constructor
  · rintro ⟨t, ⟨hx, ha, rfl⟩, hy, hb, eq⟩
    exact ⟨hx, hy, ha, hb, (scan_identity _ _ _ _).mp eq.symm⟩
  · rintro ⟨hx, hy, ha, hb, rfl, eq⟩
    exact ⟨_, ⟨hx, ha, rfl⟩, hy, hb, by rw [eq]⟩

theorem changed_byte (s r : Origin) (a b : List Bytes) (x y : Stop)
    (i : Nat) (change : a.flatten[i]? ≠ b.flatten[i]?) :
    ¬ ∃ t, observe last s a x = some t ∧ observe last r b y = some t := by
  intro h
  obtain ⟨_, _, _, _, _, eq⟩ := (same_observation _ _ _ _ _ _).mp h
  exact change (by rw [eq])

end Silver.Segments
