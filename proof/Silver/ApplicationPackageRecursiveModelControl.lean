module

public import Silver.ApplicationPackageRecursiveSourceImports
public import Silver.ApplicationPackageRecursiveOutcomes
public import Silver.ApplicationPackageBodiesStatementProgress

@[expose] public section

namespace Silver.ApplicationPackageBodies.RecursiveModel
open ApplicationPackages Compose Predicate Recursive
open Silver.ApplicationPackageBodies.Statement (Input Arms ReadArm)

abbrev TailReader := Input → BodyStop → Bool → ApplicationScan
abbrev StatementReader := Input → ApplicationScan

def useTail (base : Statement.Calls) (reader : TailReader) : Statement.Calls :=
  {base with
    applicationTail := fun text context value info stop required catalog procedures =>
      reader ⟨text, context, value, info, catalog, procedures⟩ stop required}

def useStatement (base : TailCalls) (reader : StatementReader) : TailCalls :=
  {base with
    applicationStatement := fun text context value info catalog procedures =>
      reader ⟨text, context, value, info, catalog, procedures⟩}

/-- Only reached child tails at a later position may be consulted by Statement. -/
def LaterAgreement (s : Input) (left right : TailReader) : Prop :=
  ∀ (context : ParseContext) (value : ApplicationScan), s.input.scan.position < value.scan.position → ∀ stop,
    left (atContext s context value) stop true = right (atContext s context value) stop true

def TailBounds (reader : TailReader) : Prop := ∀ s stop required,
  (reader s stop required).scan.position ≠ 0 → s.input.scan.position ≤ (reader s stop required).scan.position ∧
    (reader s stop required).scan.position ≤ s.text.length + 1

private theorem readArm_agrees (base : Statement.Calls) {s : Input} {left right : TailReader}
    (same : LaterAgreement s left right) (prior : Arms)
    (lower : s.input.scan.position ≤ prior.value.scan.position) :
    Statement.readArm (useTail base left) s prior = Statement.readArm (useTail base right) s prior := by
  let condition := Statement.conditionFor base s prior
  let v := Statement.thenInput base s prior condition
  let finish (branch : ApplicationScan) : Option ReadArm :=
    if branch.scan.position = 0 then none
    else some ⟨branch, prior.yes, prior.haveYes, condition.whenFalse, prior.value.scan.position⟩
  change (if condition.after = 0 then none else if v.scan.position ≤ prior.value.scan.position then none
    else finish (left (atContext s s.context v) .arm true)) =
    (if condition.after = 0 then none else if v.scan.position ≤ prior.value.scan.position then none
    else finish (right (atContext s s.context v) .arm true))
  by_cases failed : condition.after = 0
  · simp only [failed, ↓reduceIte]
  by_cases stalled : v.scan.position ≤ prior.value.scan.position
  · simp only [failed, stalled, ↓reduceIte]
  simp only [failed, stalled, ↓reduceIte]
  exact congrArg finish (same s.context v (by omega) .arm)

private theorem armStep_agrees (base : Statement.Calls) {s : Input} {left right : TailReader}
    (same : LaterAgreement s left right) (prior : Arms)
    (lower : s.input.scan.position ≤ prior.value.scan.position) :
    Statement.armStep (useTail base left) s prior = Statement.armStep (useTail base right) s prior := by
  unfold Statement.armStep
  rw [readArm_agrees base same prior lower] <;> rfl

private theorem arm_finish_bounds (base : Statement.Calls) {s : Input} {left : TailReader}
    (bounded : TailBounds left) {prior final : Arms}
    (finish : Statement.armStep (useTail base left) s prior = .finished final) :
    prior.value.scan.position < final.value.scan.position ∧ final.value.scan.position ≤ s.text.length + 1 := by
  unfold Statement.armStep at finish
  cases parsed : Statement.readArm (useTail base left) s prior with
  | none => simp [parsed] at finish
  | some read =>
    simp only [parsed] at finish
    have obs := Statement.readArm_evaluation parsed
    let entry := Statement.thenInput base s prior (Statement.conditionFor base s prior)
    have found : left (atContext s s.context entry) .arm true = read.branch := obs.branchRead
    have present : (left (atContext s s.context entry) .arm true).scan.position ≠ 0 := by
      rw [found]
      exact obs.branchPresent
    have pos : entry.scan.position ≤ read.branch.scan.position ∧ read.branch.scan.position ≤ s.text.length + 1 := by
      have bounds := bounded (atContext s s.context entry) .arm true present
      rw [found] at bounds
      simpa only [atContext] using bounds
    have advance : prior.value.scan.position < entry.scan.position := obs.thenAdvanced
    have branch : prior.value.scan.position < read.branch.scan.position := Nat.lt_of_lt_of_le advance pos.1
    unfold Statement.finishArm at finish
    dsimp only at finish
    split at finish
    · cases finish
      exact ⟨branch, pos.2⟩
    · split at finish <;> contradiction

private theorem arms_agree (base : Statement.Calls) {s : Input} {left right : TailReader}
    (same : LaterAgreement s left right) (bounded : TailBounds left) (fuel : Nat) (prior : Arms)
    (lower : s.input.scan.position ≤ prior.value.scan.position) :
    let l := Statement.armStep (useTail base left) s
    let r := Statement.armStep (useTail base right) s
    Statement.armsFuel l fuel prior = Statement.armsFuel r fuel prior ∧
      ∀ final, Statement.armsFuel l fuel prior = some (some final) →
        s.input.scan.position ≤ final.value.scan.position ∧ final.value.scan.position ≤ s.text.length + 1 := by
  dsimp only
  induction fuel generalizing prior with
  | zero => simp [Statement.armsFuel]
  | succ fuel ih =>
    have agrees := armStep_agrees base same prior lower
    simp only [Statement.armsFuel]
    rw [← agrees]
    cases step : Statement.armStep (useTail base left) s prior with
    | failed => simp
    | finished final =>
      have ready := arm_finish_bounds base bounded step
      exact ⟨rfl, fun other eqn => by cases eqn; exact ⟨by omega, ready.2⟩⟩
    | continued next =>
      have advance := (Statement.armStep_advance _ _ _ _ step).1
      exact ih next (by omega)

private theorem close_agrees (base : Statement.Calls) (tokens : base.takeToken = tokenAfter)
    {s : Input} {left right : TailReader} (same : LaterAgreement s left right) (prior : Arms)
    (lower : s.input.scan.position ≤ prior.value.scan.position)
    (within : prior.value.scan.position ≤ s.text.length + 1) :
    Statement.closeIf (useTail base left) s prior = Statement.closeIf (useTail base right) s prior := by
  let afterElse := base.takeToken s.text prior.value.scan.position (.word "else")
  let finish (branch : ApplicationScan) : ApplicationScan :=
    if branch.scan.position = 0 then invalidApplication s.input
    else Statement.validate base s (Statement.closeTokens base s
      (Statement.withFacts branch (base.joinInto branch.scan.facts prior.yes)) (.word "if"))
  let v := Statement.atPosition prior.value afterElse
  change finish (if afterElse ≠ 0 then left (atContext s s.context v) .endOnly true else prior.value) =
    finish (if afterElse ≠ 0 then right (atContext s s.context v) .endOnly true else prior.value)
  by_cases present : afterElse ≠ 0
  · have advances : prior.value.scan.position < afterElse := by
      dsimp only [afterElse] at present ⊢
      rw [tokens] at present ⊢
      exact Expressions.model_fixed_advances _ _ "else" true within (by decide) present
    simp only [ite_eq_left present]
    exact congrArg finish (same s.context v (show s.input.scan.position < afterElse by omega) .endOnly)
  · simp only [ite_eq_right present]

private theorem for_agrees (base : Statement.Calls) {s : Input} {left right : TailReader}
    (same : LaterAgreement s left right) (start : Nat) :
    Statement.forStatement (useTail base left) s start = Statement.forStatement (useTail base right) s start := by
  let widened (it : Statement.Iteration) := base.widenInto s.context it.value.scan.facts
  let finish (it : Statement.Iteration) (inside : ApplicationScan) :=
    if inside.scan.position = 0 then invalidApplication s.input else Statement.validate base s
      (Statement.closeTokens base s (Statement.afterIteration base s it (widened it) inside) (.word "loop"))
  let parse (reader : TailReader) (it : Statement.Iteration) :=
    if it.value.scan.position ≤ s.input.scan.position then invalidApplication s.input
    else finish it (reader (atContext s (Statement.innerContext s it)
      (Statement.innerInput s it (widened it))) .endOnly true)
  change (match Statement.forHeader base s start with | none => invalidApplication s.input | some it => parse left it) =
    (match Statement.forHeader base s start with | none => invalidApplication s.input | some it => parse right it)
  cases Statement.forHeader base s start with
  | none => rfl
  | some it =>
    by_cases stalled : it.value.scan.position ≤ s.input.scan.position
    · simp only [parse, stalled, ↓reduceIte]
    · simp only [parse, stalled, ↓reduceIte]
      exact congrArg (finish it) (same (Statement.innerContext s it) (Statement.innerInput s it (widened it))
        (Nat.lt_of_not_ge stalled) .endOnly)

/-- Complete local statement evaluation, including failures and exhausted local fuel. -/
theorem statement_agrees (base : Statement.Calls) (tokens : base.takeToken = tokenAfter)
    {s : Input} (within : s.input.scan.position ≤ s.text.length + 1) {left right : TailReader}
    (same : LaterAgreement s left right) (bounded : TailBounds left) (fuel : Nat) :
    Statement.statementFuel (useTail base left) fuel s = Statement.statementFuel (useTail base right) fuel s := by
  let start := base.takeToken s.text s.input.scan.position (.word "if")
  let forStart := base.takeToken s.text s.input.scan.position (.word "for")
  let first : Arms := ⟨Statement.atPosition s.input start, s.input.scan.facts, false⟩
  let finish (reader : TailReader) (out : Option Arms) : ApplicationScan :=
    match out with
    | none => invalidApplication s.input
    | some state => Statement.closeIf (useTail base reader) s state
  let other (reader : TailReader) := if forStart ≠ 0 then some (Statement.forStatement (useTail base reader) s forStart)
    else some (base.applicationBasic s.text s.context s.input s.info s.catalog s.procedures)
  change (if s.input.scan.position = 0 then some (invalidApplication s.input) else if start ≠ 0 then
    (Statement.armsFuel (Statement.armStep (useTail base left) s) fuel first).map (finish left) else other left) =
    (if s.input.scan.position = 0 then some (invalidApplication s.input) else if start ≠ 0 then
    (Statement.armsFuel (Statement.armStep (useTail base right) s) fuel first).map (finish right) else other right)
  by_cases missing : s.input.scan.position = 0
  · simp only [ite_eq_left missing]
  by_cases hasIf : start ≠ 0
  · have advance : s.input.scan.position < start := by
      dsimp only [start] at hasIf ⊢
      rw [tokens] at hasIf ⊢
      exact Expressions.model_fixed_advances _ _ "if" true within (by decide) hasIf
    have arms := arms_agree base same bounded fuel first (Nat.le_of_lt advance)
    simp only [ite_eq_right missing, ite_eq_left hasIf, ← arms.1]
    cases found : Statement.armsFuel (Statement.armStep (useTail base left) s) fuel first with
    | none => rfl
    | some value =>
      cases value with
      | none => rfl
      | some final =>
        obtain ⟨lower, bound⟩ := arms.2 final found
        exact congrArg some (close_agrees base tokens same final lower bound)
  · simp only [ite_eq_right missing, ite_eq_right hasIf, other]
    by_cases hasFor : forStart ≠ 0
    · simp only [ite_eq_left hasFor]
      exact congrArg some (for_agrees base same forStart)
    · simp only [ite_eq_right hasFor]

/-- Tail only asks for statements at the input cursor or beyond it. -/
theorem tail_agrees (base : TailCalls) (s : Input) (stop : BodyStop) (required : Bool)
    (left right : StatementReader)
    (same : ∀ v : ApplicationScan, s.input.scan.position ≤ v.scan.position → left (atInput s v) = right (atInput s v))
    (fuel : Nat) (state : TailState) (lower : s.input.scan.position ≤ state.value.scan.position) :
    tailFuel (Tail.reader (useStatement base left) (tailContext s stop required)) fuel state =
      tailFuel (Tail.reader (useStatement base right) (tailContext s stop required)) fuel state := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
    let l := Tail.reader (useStatement base left) (tailContext s stop required)
    let r := Tail.reader (useStatement base right) (tailContext s stop required)
    have equivalent : l state = r state := by
      simp only [l, r, Tail.reader, tailStep, useStatement, tailContext]
      rw [show left ⟨s.text, s.context, state.value, s.info, s.catalog, s.procedures⟩ =
        right ⟨s.text, s.context, state.value, s.info, s.catalog, s.procedures⟩ from same _ lower]
    change tailFuel l (fuel + 1) state = tailFuel r (fuel + 1) state
    simp only [tailFuel]
    rw [← equivalent]
    cases step : l state with
    | returned => rfl
    | continued next =>
      have advanced := (tailStep_progress (calls := useStatement base left) step).1
      exact ih next (Nat.le_trans lower (Nat.le_of_lt advanced))

end Silver.ApplicationPackageBodies.RecursiveModel
