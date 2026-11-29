module

public import Silver.ApplicationPackageRecursiveModelControl
public import Silver.ApplicationPackageRecursiveGuards

@[expose] public section

namespace Silver.ApplicationPackageBodies.RecursiveModel
open ApplicationPackages Compose Predicate Recursive
open Silver.ApplicationPackageBodies.Statement (Input)

set_option backward.dsimp.instances true

inductive Job
  | statement
  | tail (stop : BodyStop) (required : Bool)

structure Request where
  job : Job
  source : Input

def Job.phase : Job → Nat
  | .statement => 0
  | .tail _ _ => 1

/-- A Tail can request a Statement at the current cursor. A Statement can
request a Tail only after consuming source. The additional cursor accounts for
a last-plus-one entry even when an arbitrary imported value lies beyond it. -/
def rank (request : Request) : Nat :=
  2 * (request.source.text.length + 2 - request.source.input.scan.position) + request.job.phase

def statementBase (base : Readers) : Statement.Calls :=
  {base.statement with
    takeToken := tokenAfter
    validBody := ApplicationPackageCalls.bodyValidCheck
    applicationBasic := applicationBasic (nativeBasicReaders base.basic)}

def statementCalls (base : Readers) (read : Request → ApplicationScan) : Statement.Calls :=
  useTail (statementBase base) (fun s stop required => read ⟨.tail stop required, s⟩)

def tailCalls (base : Readers) (read : Request → ApplicationScan) : TailCalls :=
  useStatement base.tail (fun s => read ⟨.statement, s⟩)

/-- Each body uses the local loop bound justified by its original cursor
variant. Recursive calls across bodies use the separate well-founded rank. -/
def observe (base : Readers) (request : Request) (read : Request → ApplicationScan) : Option ApplicationScan :=
  let s := request.source
  match request.job with
  | .statement => Statement.statementFuel (statementCalls base read) (s.text.length + 2) s
  | .tail stop required => tailFuel (Tail.reader (tailCalls base read) (tailContext s stop required))
      (s.text.length + 2) ⟨s.input, false⟩

abbrev Bounds (s : Input) (value : ApplicationScan) : Prop :=
  value.scan.position = 0 ∨ (s.input.scan.position ≤ value.scan.position ∧ value.scan.position ≤ s.text.length + 1)

/-- Keep the entire returned record, including the effects of rejected calls.
The bound extends the functions to arbitrary Lean inputs outside native preconditions. -/
def keep (s : Input) (value : ApplicationScan) : ApplicationScan :=
  if Bounds s value then value else invalidApplication s.input

private theorem keep_bounds (s : Input) (value : ApplicationScan) : Bounds s (keep s value) := by
  unfold keep
  split
  · assumption
  · exact Or.inl rfl

def below (request : Request) (smaller : ∀ next, rank next < rank request → ApplicationScan)
    (next : Request) : ApplicationScan :=
  if h : rank next < rank request then smaller next h else invalidApplication next.source.input

def evaluate (base : Readers) (request : Request) (smaller : ∀ next, rank next < rank request → ApplicationScan) :
    ApplicationScan :=
  keep request.source ((observe base request (below request smaller)).getD (invalidApplication request.source.input))

noncomputable def solve (base : Readers) : Request → ApplicationScan :=
  (measure rank).wf.fix (C := fun _ => ApplicationScan) (evaluate base)

noncomputable def restricted (base : Readers) (request : Request) : Request → ApplicationScan :=
  below request (fun next _ => solve base next)

theorem solve_unfold (base : Readers) (request : Request) :
    solve base request = keep request.source
      ((observe base request (restricted base request)).getD (invalidApplication request.source.input)) :=
  (measure rank).wf.fix_eq (C := fun _ => ApplicationScan) (evaluate base) request

theorem solve_bounds (base : Readers) (request : Request) : Bounds request.source (solve base request) := by
  rw [solve_unfold]
  exact keep_bounds _ _

private theorem restricted_bounds (base : Readers) (request next : Request) :
    Bounds next.source (restricted base request next) := by
  unfold restricted below
  split
  · exact solve_bounds base next
  · exact Or.inl rfl

private theorem restricted_eq (base : Readers) (request next : Request) (smaller : rank next < rank request) :
    restricted base request next = solve base next := by
  simp only [restricted, below, smaller, ↓reduceDIte]

private theorem observe_restricted (base : Readers) (request : Request)
    (bounded : request.source.input.scan.position ≤ request.source.text.length + 1) :
    observe base request (restricted base request) = observe base request (solve base) := by
  rcases request with ⟨job, s⟩
  cases job with
  | statement =>
    refine statement_agrees (s := s)
      (left := fun child stop required => restricted base ⟨.statement, s⟩ ⟨.tail stop required, child⟩)
      (right := fun child stop required => solve base ⟨.tail stop required, child⟩)
      (statementBase base) rfl bounded ?_ ?_ (s.text.length + 2)
    · intro context value advanced stop
      apply restricted_eq
      dsimp only [rank, Job.phase, atContext]
      change s.input.scan.position ≤ s.text.length + 1 at bounded
      omega
    · intro child stop required present
      exact (restricted_bounds base ⟨.statement, s⟩ ⟨.tail stop required, child⟩).resolve_left present
  | tail stop required =>
    refine tail_agrees base.tail s stop required
      (fun child => restricted base ⟨.tail stop required, s⟩ ⟨.statement, child⟩)
      (fun child => solve base ⟨.statement, child⟩) ?_ (s.text.length + 2) ⟨s.input, false⟩ (Nat.le_refl _)
    intro value later
    apply restricted_eq
    dsimp only [rank, Job.phase, atInput]
    omega

private theorem statement_total (base : Readers) (s : Input) (legal : NativeDomain s) :
    ∃ value, observe base ⟨.statement, s⟩ (solve base) = some value ∧ Bounds s value := by
  let calls := statementCalls base (solve base)
  obtain ⟨value, evaluated⟩ :
      ∃ value, Statement.statementFuel calls (s.text.length + 2) s = some value :=
    Statement.statementFuel_total calls s (s.text.length + 2) (Nat.le_refl _)
  refine ⟨value, evaluated, ?_⟩
  by_cases zero : value.scan.position = 0
  · exact Or.inl zero
  let result := calls.applicationBasic s.text s.context s.input s.info s.catalog s.procedures
  have basic : result.scan.position ≠ 0 → Statement.ValidReturn calls s result := by
    intro nonzero
    have contract := native_basic_contract (calls := base.basic) legal legal.typed
    exact ⟨contract.2.2.2.resolve_left nonzero, contract.1.body_checked⟩
  obtain ⟨advance, valid⟩ := Statement.statementFuel_accepted (calls := calls) (s := s) basic evaluated zero
  have bound := (ApplicationPackageCalls.bodyValidCheck_meaning s.text s.context value.scan).mp valid
  exact Or.inr ⟨Nat.le_of_lt advance, bound.1⟩

private theorem next_bound (base : Readers) {s : Input} {stop : BodyStop} {required : Bool}
    {state next : TailState} (continued :
      Tail.reader (tailCalls base (solve base)) (tailContext s stop required) state = .continued next) :
    next.value.scan.position ≤ s.text.length + 1 := by
  obtain ⟨_, _, result⟩ := tailStep_progress (calls := tailCalls base (solve base)) continued
  change next.value = solve base ⟨.statement, atInput s state.value⟩ at result
  have bound := solve_bounds base ⟨.statement, atInput s state.value⟩
  change (solve base ⟨.statement, atInput s state.value⟩).scan.position = 0 ∨
    (state.value.scan.position ≤ (solve base ⟨.statement, atInput s state.value⟩).scan.position ∧
      (solve base ⟨.statement, atInput s state.value⟩).scan.position ≤ s.text.length + 1) at bound
  rw [← result] at bound
  rcases bound with zero | ordered
  · omega
  · exact ordered.2

private theorem tail_result_bound (base : Readers) {s : Input} {stop : BodyStop} {required : Bool}
    {state : TailState} {value : ApplicationScan}
    (execution : TailExecution (Tail.reader (tailCalls base (solve base)) (tailContext s stop required)) state value)
    (initial : state.value.scan.position ≤ s.text.length + 1) : value.scan.position ≤ s.text.length + 1 := by
  revert initial
  induction execution with
  | @returned state value step =>
    intro initial
    by_cases zero : value.scan.position = 0
    · exact Nat.le_trans (Nat.le_of_eq zero) (Nat.zero_le _)
    · have result := (tailStep_accepted (calls := tailCalls base (solve base)) step zero).1
      rw [result]
      exact initial
  | continued step _ ih =>
    intro _
    exact ih (next_bound base step)

private theorem tail_total (base : Readers) (s : Input) (legal : NativeDomain s) (stop : BodyStop) (required : Bool) :
    ∃ value, observe base ⟨.tail stop required, s⟩ (solve base) = some value ∧ Bounds s value := by
  let calls := tailCalls base (solve base)
  let step := Tail.reader calls (tailContext s stop required)
  let valid := fun state : TailState => state.value.scan.position ≤ s.text.length + 1
  have progress (state next : TailState) (_ : valid state) (continued : step state = .continued next) :
      valid next ∧ state.value.scan.position < next.value.scan.position :=
    ⟨next_bound base continued, (tailStep_progress (calls := calls) continued).1⟩
  obtain ⟨value, evaluated⟩ := tailFuel_total (valid := valid) (limit := s.text.length + 1)
    (fun _ bound => bound) progress (state := ⟨s.input, false⟩) legal.scan.position
    (fuel := s.text.length + 2) (by dsimp only; omega)
  refine ⟨value, evaluated, ?_⟩
  by_cases zero : value.scan.position = 0
  · exact Or.inl zero
  have execution := tailFuel_sound evaluated
  exact Or.inr ⟨(tailExecution_accepted (calls := calls) execution zero).1,
    tail_result_bound base execution legal.scan.position⟩

/-- Full recursive equations at every native input, including the original
zero-cursor returns. Both termination devices disappear from the call interface. -/
theorem observe_solve (base : Readers) (request : Request) (legal : NativeDomain request.source) :
    observe base request (solve base) = some (solve base request) := by
  have total : ∃ value, observe base request (solve base) = some value ∧ Bounds request.source value := by
    rcases request with ⟨job, s⟩
    cases job with
    | statement => exact statement_total base s legal
    | tail stop required => exact tail_total base s legal stop required
  obtain ⟨value, evaluated, bounded⟩ := total
  have unfolded := solve_unfold base request
  rw [observe_restricted base request legal.scan.position, evaluated] at unfolded
  have result : solve base request = value := by simpa only [Option.getD_some, keep, bounded, ↓reduceIte] using unfolded
  exact evaluated.trans (congrArg some result.symm)

noncomputable def readers (base : Readers) : Readers :=
  {base with
    basic := nativeBasicReaders base.basic
    statement := statementCalls base (solve base)
    tail := tailCalls base (solve base)}

theorem equations (base : Readers) : Equations (readers base) NativeDomain where
  basic s _ := by rw [Basic.body_meaning] <;> rfl
  statement s legal := by
    refine ⟨s.text.length + 2, ?_⟩
    rw [Statement.Native.body_meaning, inputLocals_source]
    exact observe_solve base ⟨.statement, s⟩ legal
  tail s legal stop required := by
    refine ⟨s.text.length + 2, ?_⟩
    rw [Tail.body_meaning, tailLocals_context]
    exact observe_solve base ⟨.tail stop required, s⟩ legal

end Silver.ApplicationPackageBodies.RecursiveModel
