module

public import Silver.LocalInputExecution

@[expose] public section

namespace Silver.LocalInput

/-- A step or block can only append events, advancing the cursor of the
preceding calls. This invariant composes even across terminal reads. -/
structure Progress (env : Environment) (s out : State) (limit : Nat) : Prop where
  cost : out.steps ≤ s.steps + limit
  extension : ∃ extra, out.events = s.events ++ extra ∧ Trace env s.cursor extra out.cursor ∧
    s.steps + extra.length ≤ out.steps

variable {env : Environment} {s mid out : State} {a b : Nat} {scope : Scope}

theorem Progress.refl (env : Environment) (s : State) : Progress env s s 0 :=
  ⟨Nat.le_refl _, [], (List.append_nil _).symm, .nil _, Nat.le_refl _⟩

theorem Progress.step (env : Environment) (s : State) : Progress env s s.step 1 :=
  ⟨Nat.le_refl _, [], (List.append_nil _).symm, .nil _, Nat.le_succ _⟩

theorem Progress.update (h : Progress env s out a) (id : Nat) (v : Value) :
    Progress env s (out.update id v) a := ⟨h.cost, h.extension⟩

theorem Progress.weaken (h : Progress env s out a) (le : a ≤ b) : Progress env s out b :=
  ⟨Nat.le_trans h.cost (Nat.add_le_add_left le _), h.extension⟩

theorem Progress.trans (first : Progress env s mid a) (last : Progress env mid out b) :
    Progress env s out (a + b) := by
  obtain ⟨front, eq1, initial, n⟩ := first.extension
  obtain ⟨back, eq2, final, m⟩ := last.extension
  refine ⟨?_, front ++ back, ?_, initial.append final, ?_⟩
  · have left := first.cost
    have right := last.cost
    omega
  · rw [eq2, eq1, List.append_assoc]
  · rw [List.length_append]
    omega

structure Returns (env : Environment) (scope : Scope) (s result : State)
    (checked : Option State) (limit : Nat) : Prop where
  agreement : checked = some result
  fits : Fits scope result.store
  progress : Progress env s result limit

theorem read_returns {line count status} (targets : Targets scope line count status)
    (fits : Fits scope s.store) (env : Environment) :
    Returns env scope s (s.read env line count status) (s.checkedRead env line count status) 1 := by
  have site := read_specified env.input s.cursor.reader
  have result := site.valid
  refine ⟨?_, fits.read targets result, Nat.le_refl _, [_], rfl, .read site (.nil _), Nat.le_refl _⟩
  have buffer := fits _ _ targets.lineKind
  have n := (fits _ _ targets.countKind).2
  have statusTyped := (fits _ _ targets.statusKind).2
  have countRange := decimal_range (Nat.le_trans result.count (by decide : width ≤ maxSourceLength))
  have statusRange := decimal_range (Nat.le_trans result.status (by decide : 6 ≤ maxSourceLength))
  obtain ⟨lc, ls, cs⟩ := targets.apart
  cases lineValue : s.store line with
  | buffer bytes =>
    rw [lineValue] at buffer
    have len : bytes.length = width := buffer.1.1
    cases countValue : s.store count <;> try simp [countValue, Value.kind] at n
    cases statusValue : s.store status <;> try simp [statusValue, Value.kind] at statusTyped
    simp [State.checkedRead, lineValue, countValue, statusValue, lc, ls, cs, len,
      result.buffer.1, countRange, statusRange]
  | integer | flag => simp [lineValue, Value.HasKind, Value.kind] at buffer

theorem output_returns {bytes} (valid : (Sequence.Effect.output bytes).Valid) (fits : Fits scope s.store)
    (env : Environment) :
    Returns env scope s (s.putLine env bytes)
      (if bytes.length ≤ maxSourceLength then some (s.putLine env bytes) else none) 1 :=
  ⟨ite_eq_left valid.1, fits, Nat.le_refl _, [_], rfl, .putLine valid (.nil _), Nat.le_refl _⟩

/-- Structural induction over the captured range. Every iteration carries
the previous store, its stream, output ordinal and all prior events. -/
theorem iterations_return {index : Nat} {body : State → State} {checked : State → Option State}
    {bound : Nat} {visits : List Int} (fresh : scope index = none)
    (inside : ∀ start : State, Fits (bind scope index .index) start.store →
      Returns env (bind scope index .index) start (body start) (checked start) bound)
    (values : ∀ v ∈ visits, 0 ≤ v ∧ v ≤ maxSourceLength) (fits : Fits scope s.store) :
    Returns env scope s (iterations index body s visits) (checkedIterations index checked s visits)
      (visits.length * (1 + bound)) := by
  induction visits generalizing s with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul]
    exact ⟨rfl, fits, Progress.refl _ _⟩
  | cons v rest ih =>
    obtain ⟨nonnegative, high⟩ := values v (by simp)
    have size : v.toNat ≤ maxSourceLength := by omega
    have typed : Integer.InRange v := by
      simpa only [Int.toNat_of_nonneg nonnegative] using decimal_range size
    let entered := s.step.update index (.integer v.toNat)
    have binder : Fits (bind scope index .index) entered.store :=
      fits.extend (value := .integer v.toNat) ⟨size, Or.inr ⟨rfl, rfl⟩⟩ _
    have first := inside entered binder
    let next := (body entered).update index (s.store index)
    have restored : Fits scope next.store := Fits.restore fresh first.fits s.store
    have tail := ih (fun v hit => values v (List.mem_cons_of_mem _ hit)) restored
    have progress : Progress env s next (1 + bound) :=
      (((Progress.step env s).update index (.integer v.toNat)).trans first.progress).update _ _
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm (_ * _)]
    refine ⟨?_, tail.fits, progress.trans tail.progress⟩
    simp only [checkedIterations, typed, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      iterations]
    change (checked entered).bind _ = _
    rw [first.agreement]
    exact tail.agreement

theorem Block.sound {code : Block} (valid : code.Valid scope) (fits : Fits scope s.store)
    (env : Environment) : Returns env scope s (code.run env s) (code.checked env s) code.bound := by
  induction code generalizing s scope with
  | done => exact ⟨rfl, fits, Progress.refl _ _⟩
  | skip rest ih =>
    have tail := ih (s := s.step) valid fits
    exact ⟨tail.agreement, tail.fits, (Progress.step _ _).trans tail.progress⟩
  | read line count status rest ih =>
    have first := read_returns valid.1 fits env
    have tail := ih valid.2 first.fits
    refine ⟨?_, tail.fits, first.progress.trans tail.progress⟩
    rw [checked, first.agreement]
    exact tail.agreement
  | putLine bytes rest ih =>
    have first := output_returns valid.1 fits env
    have tail := ih (s := s.putLine env bytes) valid.2 first.fits
    refine ⟨?_, tail.fits, first.progress.trans tail.progress⟩
    rw [checked, ite_eq_left valid.1.1]
    exact tail.agreement
  | assign id val rest ih =>
    have typed := (fits _ _ valid.1).2
    let next := s.step.update id (.flag val)
    have stored : Fits scope next.store := fits.replace (value := .flag val) valid.1 ⟨trivial, Or.inl rfl⟩
    have tail := ih valid.2 stored
    refine ⟨?_, tail.fits, ((Progress.step env s).update id (.flag val)).trans tail.progress⟩
    rw [checked]
    cases value : s.store id with
    | flag => exact tail.agreement
    | integer | buffer => simp [value, Value.kind] at typed
  | choice guard yes no rest ihYes ihNo ihRest =>
    obtain ⟨guardValid, y, n, r⟩ := valid
    have tested := Condition.safe guardValid fits
    cases branch : guard.eval s.store with
    | true =>
      have first := ihYes (s := s.step) y fits
      have tail := ihRest r first.fits
      have moves := first.progress.weaken (Nat.le_max_left yes.bound no.bound)
      simp only [checked, run, bound, tested, branch, Option.bind_eq_bind, Option.bind_some, ↓reduceIte,
        first.agreement]
      exact ⟨tail.agreement, tail.fits, ((Progress.step _ _).trans moves).trans tail.progress⟩
    | false =>
      have first := ihNo (s := s.step) n fits
      have tail := ihRest r first.fits
      have moves := first.progress.weaken (Nat.le_max_right yes.bound no.bound)
      simp only [checked, run, bound, tested, branch, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true,
        ↓reduceIte, first.agreement]
      exact ⟨tail.agreement, tail.fits, ((Progress.step _ _).trans moves).trans tail.progress⟩
  | loop index lower upper body rest ihBody ihRest =>
    obtain ⟨fresh, low, high, inner, after⟩ := valid
    have within : ∀ v ∈ Integer.iterationValues false lower upper, 0 ≤ v ∧ v ≤ maxSourceLength := by
      intro v hit
      have range := Integer.iterationValues_contains hit
      omega
    have first := iterations_return (s := s.step) fresh
      (fun start valid => ihBody (s := start) inner valid) within fits
    have tail := ihRest after first.fits
    have moves := first.progress
    rw [Integer.iterationValues_length, show ((upper : Int) - lower + 1).toNat = upper + 1 - lower by omega] at moves
    refine ⟨?_, tail.fits, ((Progress.step _ _).trans moves).trans tail.progress⟩
    simp only [checked, decimal_range low, decimal_range high, and_self, decide_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, first.agreement, Option.bind_eq_bind, Option.bind_some]
    exact tail.agreement

end Silver.LocalInput
