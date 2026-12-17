module

public import Silver.IntegerIntervals

@[expose] public section

/-! Ada.Real_Time on the selected GNAT target uses distinct signed 64-bit
nanosecond types. Model checked arithmetic on mathematical integers. A failed
range check produces none, including for an intermediate operation. -/
namespace Silver.Packages.ProtectedObjects.StaticTasks.Periodic

abbrev firstTick : Int := -9223372036854775808
abbrev lastTick : Int := 9223372036854775807
abbrev Fits (x : Int) : Prop := firstTick ≤ x ∧ x ≤ lastTick

structure Time where
  ticks : Int
  fits : Fits ticks
  deriving DecidableEq, Repr

structure Span where
  ticks : Int
  fits : Fits ticks
  deriving DecidableEq, Repr

def timeLast : Time := ⟨lastTick, by decide⟩

def Time.checked (x : Int) : Option Time :=
  if h : Fits x then some ⟨x, h⟩ else none

def Span.checked (x : Int) : Option Span :=
  if h : Fits x then some ⟨x, h⟩ else none

theorem Time.exact {x : Int} {t : Time} : checked x = some t ↔ t.ticks = x := by
  cases t with
  | mk y h =>
    dsimp only [checked]
    split
    · simp [eq_comm]
    · exact iff_of_false (by simp) (by intro same; subst x; contradiction)

theorem Span.exact {x : Int} {d : Span} : checked x = some d ↔ d.ticks = x := by
  cases d with
  | mk y h =>
    dsimp only [checked]
    split
    · simp [eq_comm]
    · exact iff_of_false (by simp) (by intro same; subst x; contradiction)

theorem Time.domain (x : Int) : (checked x).isSome = true ↔ Fits x := by
  unfold checked
  split
  · exact iff_of_true rfl ‹_›
  · exact iff_of_false (by simp) ‹_›

theorem Span.domain (x : Int) : (checked x).isSome = true ↔ Fits x := by
  unfold checked
  split
  · exact iff_of_true rfl ‹_›
  · exact iff_of_false (by simp) ‹_›

/-- These are the selected overloads of + and -. The range equations
quantify over every representable Time and Time_Span, including their minima. -/
def Time.plus (t : Time) (d : Span) := checked (t.ticks + d.ticks)
def Time.minus (t : Time) (d : Span) := checked (t.ticks - d.ticks)

theorem arithmetic_domain (t : Time) (d : Span) :
    ((t.plus d).isSome = true ↔ Fits (t.ticks + d.ticks)) ∧
    ((t.minus d).isSome = true ↔ Fits (t.ticks - d.ticks)) :=
  ⟨Time.domain _, Time.domain _⟩

/-- The pinned implementation multiplies Time_Span_Unit by its Integer
argument before scaling that result. Seconds calls Milliseconds first. -/
def milliseconds (x : Int) : Option Span := do
  let unit ← Span.checked (1 * x)
  Span.checked (unit.ticks * 1000000)

def seconds (x : Int) : Option Span := do
  let ms ← milliseconds x
  Span.checked (ms.ticks * 1000)

theorem conversions {x : Int} (valid : Integer.InRange x) :
    ∃ unit ms sec, Span.checked (1 * x) = some unit ∧ unit.ticks = x ∧
      milliseconds x = some ms ∧ ms.ticks = x * 1000000 ∧
      seconds x = some sec ∧ sec.ticks = x * 1000000000 := by
  simp only [Integer.InRange, Integer.minValue, Integer.maxValue] at valid
  let unit : Span := ⟨x, by unfold Fits firstTick lastTick; omega⟩
  let ms : Span := ⟨x * 1000000, by unfold Fits firstTick lastTick; omega⟩
  let sec : Span := ⟨x * 1000000000, by unfold Fits firstTick lastTick; omega⟩
  have first : Span.checked (1 * x) = some unit := Span.exact.mpr (by simp [unit])
  have mid : milliseconds x = some ms := by
    simp only [milliseconds, first, Option.bind_eq_bind, Option.bind_some]
    exact Span.exact.mpr rfl
  refine ⟨unit, ms, sec, first, rfl, mid, rfl, ?_, rfl⟩
  simp only [seconds, mid, Option.bind_eq_bind, Option.bind_some]
  exact Span.exact.mpr (by simp [sec, ms, Int.mul_assoc])

/-- The explicit source expression subtracts 183 days. It reserves room
for the runtime's internal deadline calculation up to this horizon. -/
abbrev margin : Int := 15811200000000000
abbrev horizon : Int := lastTick - margin

def reserve : Span := ⟨margin, by decide⟩
def cutoff : Time := ⟨horizon, by decide⟩

theorem guard_constants :
    seconds 15811200 = some reserve ∧ timeLast.minus reserve = some cutoff := by
  decide

abbrev PositiveMS (ms : Nat) : Prop := 1 ≤ ms ∧ ms ≤ 2147483647

structure Period where
  ms : Nat
  valid : PositiveMS ms
  deriving DecidableEq, Repr

def Period.span (p : Period) : Span :=
  ⟨(p.ms : Int) * 1000000, by
    have bounds := p.valid
    unfold PositiveMS at bounds
    unfold Fits firstTick lastTick
    omega⟩

theorem Period.converted (p : Period) : milliseconds p.ms = some p.span := by
  have bounds := p.valid
  unfold PositiveMS at bounds
  have valid : Integer.InRange p.ms := by
    unfold Integer.InRange Integer.minValue Integer.maxValue
    omega
  obtain ⟨_, ⟨_, _⟩, _, _, _, converted, value, _⟩ := conversions valid
  simp only [Period.span, converted, Option.some.injEq, Span.mk.injEq]
  exact value

theorem Period.bounds (p : Period) :
    0 < p.span.ticks ∧ p.span.ticks ≤ margin := by
  have valid := p.valid
  unfold PositiveMS at valid
  dsimp only [span, margin]
  omega

inductive Update
  | arm (deadline : Time)
  | exhausted
  deriving DecidableEq, Repr

/-- The comparison is on the two Time values, with left-associative
subtractions. A failed guard evaluates neither the addition nor a delay. -/
def advance (next : Time) (period : Span) : Option Update := do
  let guardSpan ← seconds 15811200
  let top ← timeLast.minus guardSpan
  let threshold ← top.minus period
  if next.ticks ≤ threshold.ticks then
    return .arm (← next.plus period)
  else
    return .exhausted

/-- Characterize even hypothetical negative and zero operands. In particular,
a subtraction or addition that overflows cannot take the exhaustion branch. -/
theorem advance_exact (next : Time) (period : Span) (u : Update) :
    advance next period = some u ↔
    Fits (horizon - period.ticks) ∧
    match u with
    | .arm t => t.ticks = next.ticks + period.ticks ∧ t.ticks ≤ horizon
    | .exhausted => horizon < next.ticks + period.ticks := by
  simp only [advance, guard_constants.1, guard_constants.2,
    Option.bind_eq_bind, Option.bind_some]
  simp only [Time.minus, cutoff]
  by_cases bound : Fits (horizon - period.ticks)
  · rw [Time.checked, dite_eq_left bound]
    simp only [Option.bind_some]
    split
    · cases u <;> simp [Option.bind_eq_some_iff, Time.plus, Time.exact] <;> omega
    · cases u <;> simp <;> omega
  · rw [Time.checked, dite_eq_right bound]
    simp [bound]

/-- Every *positive* span, up to Time_Span_Last, is safe at every
loop head. No invariant restricting the incoming Next is needed. -/
theorem positive_span (next : Time) (period : Span) (positive : 0 < period.ticks) :
    Fits (horizon - period.ticks) ∧
    (next.ticks ≤ horizon - period.ticks → Fits (next.ticks + period.ticks)) := by
  have a := next.fits
  have b := period.fits
  unfold Fits horizon firstTick lastTick margin at *
  omega

/-- At the representation limit U, the mathematical guard Next ≤ U − p
is both necessary and sufficient for a positive increment to fit. The
worker uses a lower cutoff to accommodate the runtime's own addition. -/
theorem positive_last (next : Time) (period : Span) (positive : 0 < period.ticks) :
    Fits (lastTick - period.ticks) ∧
    (next.ticks ≤ lastTick - period.ticks ↔ Fits (next.ticks + period.ticks)) := by
  have a := next.fits
  have b := period.fits
  unfold Fits firstTick lastTick at *
  omega

/-- A sum exactly at Time_Last is representable for every positive span.
The selected runtime reserve makes that sum unavailable to the worker.
At the actual cutoff equality arms a final delay. -/
theorem positive_endpoints (period : Span) (positive : 0 < period.ticks) :
    (∃ n, timeLast.minus period = some n ∧ n.plus period = some timeLast ∧
      advance n period = some .exhausted) ∧
    (∃ n, cutoff.minus period = some n ∧ n.plus period = some cutoff ∧
      advance n period = some (.arm cutoff)) := by
  have upper := (positive_last timeLast period positive).1
  have lower := (positive_span cutoff _ positive).1
  let physical : Time := ⟨_, upper⟩
  let guarded : Time := ⟨_, lower⟩
  have high : timeLast.ticks = physical.ticks + period.ticks := by
    dsimp only [timeLast, physical]
    omega
  have safe : cutoff.ticks = guarded.ticks + period.ticks := by
    dsimp only [cutoff, guarded]
    omega
  refine ⟨⟨physical, Time.exact.mpr rfl, Time.exact.mpr high, ?_⟩,
    ⟨guarded, Time.exact.mpr rfl, Time.exact.mpr safe, ?_⟩⟩
  · rw [advance_exact]
    exact ⟨lower, by change horizon < physical.ticks + period.ticks; rw [← high]; decide⟩
  · exact (advance_exact ..).mpr ⟨lower, safe, Int.le_refl _⟩

theorem no_fault (next : Time) (period : Span) (positive : 0 < period.ticks) :
    ∃ u, advance next period = some u := by
  obtain ⟨threshold, sum⟩ := positive_span next period positive
  by_cases fits : next.ticks ≤ horizon - period.ticks
  · exact ⟨.arm ⟨_, sum fits⟩, (advance_exact ..).mpr ⟨threshold, rfl, by dsimp; omega⟩⟩
  · exact ⟨.exhausted, (advance_exact ..).mpr ⟨threshold, by omega⟩⟩

theorem Period.arm_iff (p : Period) (next t : Time) :
    advance next p.span = some (.arm t) ↔
      t.ticks = next.ticks + p.span.ticks ∧ t.ticks ≤ horizon := by
  rw [advance_exact, and_iff_right (positive_span next _ p.bounds.1).1]

theorem Period.exhausted_iff (p : Period) (next : Time) :
    advance next p.span = some .exhausted ↔ horizon < next.ticks + p.span.ticks := by
  rw [advance_exact, and_iff_right (positive_span next _ p.bounds.1).1]

theorem Period.boundary (p : Period) :
    advance ⟨horizon - p.span.ticks, (positive_span cutoff _ p.bounds.1).1⟩ p.span =
      some (.arm cutoff) ∧
    advance cutoff p.span = some .exhausted ∧ advance timeLast p.span = some .exhausted := by
  have := p.bounds
  rw [p.arm_iff, p.exhausted_iff, p.exhausted_iff]
  simp only [cutoff, timeLast, horizon, margin]
  omega

/-- The chosen Linux GNARL computes the signed minimum of the target
and a 64-bit sum. Crossing the signed limit wraps *that internal sum* on
the pinned implementation. Source arithmetic always uses checked operations. -/
def effective (now deadline : Time) : Int :=
  let sum := now.ticks + margin
  min (if sum ≤ lastTick then sum else sum - 18446744073709551616) deadline.ticks

/-- An arbitrarily late preemption may take the runtime past the cutoff.
In that case the requested deadline has passed. When the deadline is still
in the future the internal sum fits and the minimum is the exact deadline. -/
theorem Period.runtime (p : Period) {prior deadline : Time}
    (armed : advance prior p.span = some (.arm deadline))
    (now : Time) (monotone : prior.ticks ≤ now.ticks) :
    (now.ticks < deadline.ticks →
      Fits (now.ticks + margin) ∧ effective now deadline = deadline.ticks) ∧
    (effective now deadline ≤ now.ticks ↔ deadline.ticks ≤ now.ticks) ∧
    ∀ later : Time, now.ticks ≤ later.ticks → effective now deadline ≤ later.ticks →
      deadline.ticks ≤ later.ticks := by
  obtain ⟨value, bounded⟩ := (p.arm_iff ..).mp armed
  have narrow := p.bounds
  have ticks := now.fits
  have future (before : now.ticks < deadline.ticks) :
      Fits (now.ticks + margin) ∧ effective now deadline = deadline.ticks := by
    unfold effective Fits horizon firstTick lastTick margin at *
    dsimp only
    rw [ite_eq_left (by omega), Int.min_eq_right (by omega)]
    omega
  have le : effective now deadline ≤ deadline.ticks := Int.min_le_right _ _
  refine ⟨future, ?_, ?_⟩
  · by_cases before : now.ticks < deadline.ticks
    · rw [(future before).2]
    · omega
  · intro later current returned
    by_cases before : now.ticks < deadline.ticks
    · rwa [(future before).2] at returned
    · omega

end Silver.Packages.ProtectedObjects.StaticTasks.Periodic
