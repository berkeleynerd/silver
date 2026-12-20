/-!
Research for #686. Integers follow the two archived CVC5 range tasks.
Each cell is read once, then overwritten with the selected X. The final
assignment is evaluated only on the true branch of the guard.
-/

namespace Silver.Endpoints

structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq

def small : Interval := ⟨0, 9⟩

def Inside (r : Interval) (x : Int) : Prop := r.lo ≤ x ∧ x ≤ r.hi

abbrev Encloses (a b : Interval) : Prop := a.lo ≤ b.lo ∧ b.hi ≤ a.hi

theorem enclosed {a b : Interval} {x : Int} (h : Encloses a b) (hx : Inside b x) :
    Inside a x := ⟨Int.le_trans h.1 hx.1, Int.le_trans hx.2 h.2⟩

def InRanges : List Interval → List Int → Prop
  | [], [] => True
  | r :: rs, c :: cs => Inside r c ∧ InRanges rs cs
  | _, _ => False

def AllSmall (cs : List Int) : Prop := ∀ c ∈ cs, Inside small c

structure Goal where
  initial : Interval
  cells : List Interval
  limit : Int
  increment : Int
  deriving DecidableEq

def family (n : Nat) : Goal := ⟨small, List.replicate n small, 9, 1⟩

inductive Side where
  | lower
  | upper
  deriving DecidableEq

def conclusion : Side → Int → Prop
  | .lower, z => 0 ≤ z
  | .upper, z => z ≤ 9

def pick (x c : Int) : Int := if x < c then c else x

/-- Final X before the guard, with the new contents in cell order. -/
def update (x : Int) : List Int → Int × List Int
  | [] => (x, [])
  | c :: cs =>
      let y := pick x c
      let rest := update y cs
      (rest.1, y :: rest.2)

/-- The nested implications in the integer goals, after binding all
inputs. Intermediate branch flags and X values remain quantified. -/
def nested (g : Goal) (side : Side) (x : Int) : List Int → Prop
  | [] =>
      ∀ flag : Bool, flag = decide (x < g.limit) →
        flag = true → conclusion side (x + g.increment)
  | c :: cs =>
      ∀ (flag : Bool) (y : Int),
        (flag = decide (x < c) ∧ (if flag then y = c else y = x)) →
          nested g side y cs

theorem nested_iff (g : Goal) (side : Side) (x : Int) (cs : List Int) :
    nested g side x cs ↔
      ((update x cs).1 < g.limit → conclusion side ((update x cs).1 + g.increment)) := by
  induction cs generalizing x with
  | nil =>
    simp only [nested, update]
    constructor
    · intro h ht
      exact h true (by simp [ht]) rfl
    · intro h flag hf ht
      exact h (of_decide_eq_true (hf.symm.trans ht))
  | cons c cs ih =>
    simp only [nested, update]
    constructor
    · intro h
      apply (ih (pick x c)).mp
      apply h (decide (x < c)) _
      exact ⟨rfl, by by_cases hc : x < c <;> simp [hc, pick]⟩
    · intro h flag y hb
      obtain ⟨rfl, hstep⟩ := hb
      have eq : y = pick x c := by
        by_cases hc : x < c <;> simpa [hc, pick] using hstep
      rw [eq]
      exact (ih _).mpr h

structure Join where
  cell : Nat
  post : Interval
  deriving DecidableEq

structure Certificate where
  joins : List Join
  guarded : Interval
  shifted : Interval
  endpoints : List Side
  deriving DecidableEq

/-- Reject gaps, extras and wrong indices. Each post must cover both
incoming intervals and fit the type of the cell receiving the copy. -/
def replay (i : Nat) (prev : Interval) :
    List Interval → List Join → Option Interval
  | [], [] => some prev
  | r :: rs, j :: js =>
      if j.cell = i ∧ Encloses j.post prev ∧ Encloses j.post r ∧ Encloses small j.post
      then replay (i + 1) j.post rs js
      else none
  | _, _ => none

theorem replay_sound (i : Nat) (prev out : Interval) (rs : List Interval) (js : List Join)
    (ok : replay i prev rs js = some out)
    (x : Int) (cs : List Int) (hx : Inside prev x) (hs : InRanges rs cs) :
    Inside out (update x cs).1 ∧ AllSmall (update x cs).2 := by
  induction rs generalizing i prev js x cs with
  | nil =>
    cases cs with
    | cons => contradiction
    | nil =>
      cases js with
      | cons => contradiction
      | nil =>
        simp only [replay, Option.some.injEq] at ok
        subst out
        exact ⟨hx, by simp [update, AllSmall]⟩
  | cons r rs ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      cases js with
      | nil => contradiction
      | cons j js =>
        simp only [replay] at ok
        split at ok
        · next valid =>
            obtain ⟨_, hp, hr, hc⟩ := valid
            obtain ⟨hcell, htail⟩ := hs
            have hy : Inside j.post (pick x c) := by
              unfold pick
              split
              · exact enclosed hr hcell
              · exact enclosed hp hx
            obtain ⟨hout, stored⟩ := ih _ _ _ ok _ _ hy htail
            refine ⟨hout, ?_⟩
            simp only [update, AllSmall, List.forall_mem_cons]
            exact ⟨enclosed hc hy, stored⟩
        · contradiction

/-- Interval containment suffices. The checker never calls the producer. -/
def check (g : Goal) (p : Certificate) : Bool :=
  match replay 1 g.initial g.cells p.joins with
  | none => false
  | some final =>
    decide (Encloses small g.initial ∧
      p.guarded.lo ≤ final.lo ∧ g.limit - 1 ≤ p.guarded.hi ∧
      p.shifted.lo ≤ p.guarded.lo + g.increment ∧
      p.guarded.hi + g.increment ≤ p.shifted.hi ∧
      p.endpoints = [.lower, .upper] ∧ 0 ≤ p.shifted.lo ∧ p.shifted.hi ≤ 9)

theorem check_sound (g : Goal) (p : Certificate) (ok : check g p = true)
    (x : Int) (cs : List Int) (hx : Inside g.initial x) (hs : InRanges g.cells cs) :
    AllSmall (update x cs).2 ∧ nested g .lower x cs ∧ nested g .upper x cs ∧
      ((update x cs).1 < g.limit → Inside p.shifted ((update x cs).1 + g.increment)) := by
  unfold check at ok
  cases h : replay 1 g.initial g.cells p.joins with
  | none => simp [h] at ok
  | some final =>
    rw [h] at ok
    have valid := of_decide_eq_true ok
    obtain ⟨_, hlo, hhi, hshiftLo, hshiftHi, _, lower, upper⟩ := valid
    obtain ⟨hx', stored⟩ := replay_sound _ _ _ _ _ h x cs hx hs
    rw [nested_iff, nested_iff]
    refine ⟨stored, ?_, ?_, ?_⟩ <;> intro hg <;>
      simp only [Inside, conclusion] at * <;> omega

def emit : Nat → Nat → List Join
  | 0, _ => []
  | n + 1, i => ⟨i, small⟩ :: emit n (i + 1)

def produce (n : Nat) : Certificate :=
  ⟨emit n 1, ⟨0, 8⟩, ⟨1, 9⟩, [.lower, .upper]⟩

theorem replay_emit (n i : Nat) :
    replay i small (List.replicate n small) (emit n i) = some small := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, emit, replay, ite_eq_left]
    · exact ih _
    · simp [Encloses]

theorem produces_checked (n : Nat) : check (family n) (produce n) = true := by
  simp only [check, family, produce, replay_emit]
  decide

theorem premises (cs : List Int) (hs : AllSmall cs) :
    InRanges (List.replicate cs.length small) cs := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    rw [List.length_cons, List.replicate_succ, InRanges]
    exact ⟨hs c (by simp), ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))⟩

theorem for_all_lengths (n : Nat) (x : Int) (cs : List Int) (len : cs.length = n)
    (hx : Inside small x) (hs : AllSmall cs) :
    AllSmall (update x cs).2 ∧
      nested (family n) .lower x cs ∧ nested (family n) .upper x cs ∧
      ((update x cs).1 < 9 → Inside ⟨1, 9⟩ ((update x cs).1 + 1)) := by
  subst n
  exact check_sound _ _ (produces_checked _) x cs hx (premises cs hs)

theorem replay_count (i : Nat) (prev out : Interval) (rs : List Interval) (js : List Join)
    (ok : replay i prev rs js = some out) : rs.length = js.length := by
  induction rs generalizing i prev js with
  | nil =>
    cases js with
    | nil => rfl
    | cons => contradiction
  | cons r rs ih =>
    cases js with
    | nil => contradiction
    | cons j js =>
      simp only [replay] at ok
      split at ok
      · exact congrArg Nat.succ (ih _ _ _ ok)
      · contradiction

theorem coverage (g : Goal) (p : Certificate) (h : check g p = true) :
    g.cells.length = p.joins.length ∧ p.endpoints = [.lower, .upper] := by
  unfold check at h
  cases eq : replay 1 g.initial g.cells p.joins with
  | none => simp [eq] at h
  | some final =>
    rw [eq] at h
    obtain ⟨_, _, _, _, _, ends, _, _⟩ := of_decide_eq_true h
    exact ⟨replay_count _ _ _ _ _ eq, ends⟩

theorem update_zeros (n : Nat) (x : Int) (hx : 0 ≤ x) :
    (update x (List.replicate n 0)).1 = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, update]
    simpa only [pick, ite_eq_right (Int.not_lt_of_ge hx)] using ih

theorem zeros_small (n : Nat) : AllSmall (List.replicate n 0) := by
  intro c hc
  have eq : c = 0 := (List.mem_replicate.mp hc).2
  rw [eq]
  exact ⟨Int.le_refl _, by decide⟩

/-- Every value of the claimed output interval occurs on some legal
input for each length. This also witnesses a true final branch. -/
theorem exact_image (n : Nat) (z : Int) :
    Inside ⟨1, 9⟩ z ↔
    ∃ x cs, List.length cs = n ∧ Inside small x ∧ AllSmall cs ∧
      (update x cs).1 < 9 ∧ (update x cs).1 + 1 = z := by
  constructor
  · intro hz
    change 1 ≤ z ∧ z ≤ 9 at hz
    refine ⟨z - 1, List.replicate n 0, List.length_replicate, ?_, zeros_small n, ?_⟩
    · change 0 ≤ z - 1 ∧ z - 1 ≤ 9
      omega
    · rw [update_zeros _ _ (by omega)]
      omega
  · rintro ⟨x, cs, hn, hx, hcs, hguard, rfl⟩
    exact (for_all_lengths n x cs hn hx hcs).2.2.2 hguard

/-- A wrong guard or increment can invalidate only the upper leaf here.
The witness uses legal initial values, with every cell zero. -/
theorem upper_counterexample (n : Nat) (x limit increment : Int)
    (hx : Inside small x) (guard : x < limit) (tooBig : 9 < x + increment) :
    let g := { family n with limit := limit, increment := increment }
    let cs := List.replicate n (0 : Int)
    InRanges g.cells cs ∧ nested g .lower x cs ∧ ¬nested g .upper x cs := by
  have hr := premises _ (zeros_small n)
  rw [List.length_replicate] at hr
  refine ⟨hr, ?_⟩
  simp only [nested_iff, update_zeros _ _ hx.1, conclusion]
  omega

/-- A separate identity check for the typed family. Equality here covers
the given parameters. It says nothing about the bytes behind them. -/
def checkExact (n : Nat) (g : Goal) (p : Certificate) : Bool :=
  decide (g = family n) && check g p

theorem checkExact_iff (n : Nat) (g : Goal) (p : Certificate) :
    checkExact n g p = true ↔ g = family n ∧ check g p = true := by
  simp [checkExact]

theorem automatic (n : Nat) : checkExact n (family n) (produce n) = true :=
  (checkExact_iff _ _ _).mpr ⟨rfl, produces_checked n⟩

/-- The 32-cell specialization keeps the two solver leaves distinct. -/
theorem state32 (x : Int) (cs : List Int) (len : cs.length = 32)
    (hx : Inside small x) (hs : AllSmall cs) :
    nested (family 32) .lower x cs ∧ nested (family 32) .upper x cs := by
  have verified := for_all_lengths 32 x cs len hx hs
  exact ⟨verified.2.1, verified.2.2.1⟩

/- Kernel-checked controls on the actual number of joins. The wider
shifted interval remains sufficient, although the producer emits [1,9]. -/
theorem sufficient_wider_bound :
    check (family 32) { produce 32 with shifted := ⟨0, 9⟩ } = true := by decide

theorem wrong_step :
    check (family 32)
      { produce 32 with joins := ⟨1, ⟨0, 8⟩⟩ :: emit 31 2 } = false := by decide

theorem wrong_index :
    check (family 32)
      { produce 32 with joins := ⟨2, small⟩ :: emit 31 2 } = false := by decide

theorem missing_join :
    check (family 32) { produce 32 with joins := emit 31 1 } = false := by decide

theorem changed_premise :
    check { family 32 with cells := ⟨0, 10⟩ :: List.replicate 31 small }
      (produce 32) = false := by decide

theorem narrowed_premise :
    let narrowed := { family 32 with initial := ⟨1, 9⟩ }
    check narrowed (produce 32) = true ∧
      checkExact 32 narrowed (produce 32) = false := by decide

theorem changed_guard :
    check { family 32 with limit := 10 } (produce 32) = false := by decide

theorem changed_increment :
    check { family 32 with increment := 2 } (produce 32) = false := by decide

theorem missing_upper :
    check (family 32) { produce 32 with endpoints := [.lower] } = false := by decide

theorem duplicated_lower :
    check (family 32) { produce 32 with endpoints := [.lower, .lower] } = false := by decide

theorem missing_lower :
    check (family 32) { produce 32 with endpoints := [.upper] } = false := by decide

end Silver.Endpoints
