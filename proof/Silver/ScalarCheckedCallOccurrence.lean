module

public import Silver.ScalarCallOccurrence
public import Silver.ScalarCallExecution

@[expose] public section

/-! Checked evaluation of call occurrences. Each actual receives the same
caller flow and store. Its nested calls must lie within that original actual.
Checking an earlier callable body is a separate induction from this descent. -/
namespace Silver.ScalarFunctions.Occurrence

structure Body where
  firstFormal : Nat
  signature : Signature
  execute : State → List Value → Option Value

abbrev Bodies := Callee → Option Body
abbrev Checker := Predicate.Flow → Key → Option ScalarType
abbrev Evaluator := State → Key → Option Value

structure Operations (α : Type) where
  check : Checker → Predicate.Flow → ScalarType → α → Bool
  evaluate : Evaluator → State → α → Option Value

def resultMatches : FunctionBindings.ScalarKind → ScalarType → Bool
  | .integer, .integer _ | .boolean, .boolean => true
  | _, _ => false

def Callee.identity : Callee → Nat
  | .localFunction id | .packageFunction id => id

def Payload.inside (actual : Payload α) (key : Key) : Bool :=
  decide (key.site.span.first < actual.span.first ∧ actual.span.first < actual.span.after ∧
    actual.span.after ≤ key.site.span.after)

def withinActual (outer : Key) (actual : Payload α) (next : σ → Key → Option β)
    (context : σ) (child : Key) : Option β :=
  if child.site.Nested outer.site ∧ actual.span.first ≤ child.site.span.first ∧
      child.site.span.after ≤ actual.span.after then next context child else none

structure Resolved (α : Type) where
  body : Body
  arguments : List (ScalarAssociations.Entry (Payload α))

def resolve (entries : List (Entry α)) (bodies : Bodies) (key : Key) : Option (Resolved α) :=
  (lookup entries key).bind fun entry =>
    (bodies key.callee).bind fun body =>
      if key.callee.identity = 0 ∨ resultMatches key.kind body.signature.result = false then none else
        (formalOrder body.firstFormal body.signature.formals.length entry.written).bind fun ordered =>
          if ordered.all (fun arg => arg.2.inside key) then some ⟨body, ordered⟩ else none

theorem resolve_source {entries : List (Entry α)} {bodies : Bodies} {key : Key} {resolved : Resolved α}
    (found : resolve entries bodies key = some resolved) :
    ∃ entry, lookup entries key = some entry ∧ bodies key.callee = some resolved.body ∧
      entry.written.Perm resolved.arguments ∧
      resolved.arguments.map Prod.fst = List.range' resolved.body.firstFormal resolved.body.signature.formals.length := by
  simp only [resolve, Option.bind_eq_some_iff] at found
  obtain ⟨entry, original, body, earlier, found⟩ := found
  split at found
  · contradiction
  · simp only [Option.bind_eq_some_iff] at found
    obtain ⟨ordered, order, found⟩ := found
    split at found
    · cases found
      exact ⟨entry, original, earlier, formalOrder_spec order⟩
    · contradiction

def checkInputs (check : ScalarType → α → Bool) : List ScalarType → List α → Bool
  | [], [] => true
  | formal :: formals, actual :: actuals => check formal actual && checkInputs check formals actuals
  | _, _ => false

def evaluateInputs (evaluate : α → Option Value) : List α → Option (List Value)
  | [] => some []
  | actual :: actuals => (evaluate actual).bind fun first =>
      (evaluateInputs evaluate actuals).map (first :: ·)

theorem inputs_sound {check : ScalarType → α → Bool} {evaluate : α → Option Value}
    {formals : List ScalarType} {actuals : List α}
    (sound : ∀ formal actual, actual ∈ actuals → check formal actual = true →
      ∃ value, evaluate actual = some value ∧ formal.Contains value)
    (checked : checkInputs check formals actuals = true) :
    ∃ values, evaluateInputs evaluate actuals = some values ∧ ArgumentsFit formals values := by
  induction formals generalizing actuals with
  | nil =>
    cases actuals with
    | nil => exact ⟨[], rfl, trivial⟩
    | cons => contradiction
  | cons formal rest ih =>
    cases actuals with
    | nil => contradiction
    | cons actual actuals =>
      obtain ⟨first, tail⟩ := Bool.and_eq_true_iff.mp checked
      obtain ⟨value, read, fit⟩ := sound formal actual List.mem_cons_self first
      obtain ⟨values, reads, fits⟩ := ih (fun f a member => sound f a (List.mem_cons_of_mem _ member)) tail
      exact ⟨value :: values, by simp [evaluateInputs, read, reads], fit, fits⟩

def check (ops : Operations α) (entries : List (Entry α)) (bodies : Bodies) : Nat → Checker
  | 0, _, _ => none
  | fuel + 1, flow, key =>
    (resolve entries bodies key).bind fun resolved =>
      if checkInputs (fun formal arg => ops.check (withinActual key arg.2 (check ops entries bodies fuel))
          flow formal arg.2.value) resolved.body.signature.formals resolved.arguments
      then some resolved.body.signature.result else none

def evaluate (ops : Operations α) (entries : List (Entry α)) (bodies : Bodies) : Nat → Evaluator
  | 0, _, _ => none
  | fuel + 1, state, key =>
    (resolve entries bodies key).bind fun resolved =>
      (evaluateInputs (fun arg => ops.evaluate (withinActual key arg.2 (evaluate ops entries bodies fuel))
        state arg.2.value) resolved.arguments).bind fun values =>
        if checkArguments resolved.body.signature.formals values then
          (resolved.body.execute state values).bind fun result =>
            if resolved.body.signature.result.contains result then some result else none
        else none

def Agrees (allowed : Predicate.Flow → State → Prop) (checker : Checker) (evaluator : Evaluator) : Prop :=
  ∀ flow key domain, checker flow key = some domain → ∀ state, allowed flow state →
    ∃ value, evaluator state key = some value ∧ domain.Contains value

theorem Agrees.within {allowed : Predicate.Flow → State → Prop} {checker : Checker} {evaluator : Evaluator}
    (sound : Agrees allowed checker evaluator) (key : Key) (actual : Payload α) :
    Agrees allowed (withinActual key actual checker) (withinActual key actual evaluator) := by
  intro flow child domain checked state fits
  unfold withinActual at checked ⊢
  split at checked
  · rename_i inside
    rw [ite_eq_left inside]
    exact sound flow child domain checked state fits
  · contradiction

/-- For every reached incoming flow, any accepted operand has a value returned
by its checked evaluator. Source legality supplies the payload premise even
where short-circuit evaluation skips an operand. -/
def Operations.Sound (ops : Operations α) (allowed : Predicate.Flow → State → Prop)
    (readable : α → Prop) : Prop :=
  ∀ checker evaluator, Agrees allowed checker evaluator → ∀ flow formal actual,
    readable actual → ops.check checker flow formal actual = true → ∀ state, allowed flow state →
      ∃ value, ops.evaluate evaluator state actual = some value ∧ formal.Contains value

def Body.Sound (body : Body) (entryState : State → Prop) : Prop :=
  ∀ state, entryState state → ∀ values, ArgumentsFit body.signature.formals values →
    ∃ value, body.execute state values = some value ∧ body.signature.result.Contains value

theorem check_sound {ops : Operations α} {entries : List (Entry α)} {bodies : Bodies}
    {allowed : Predicate.Flow → State → Prop} {readable : α → Prop}
    (operands : ops.Sound allowed readable)
    (originals : ∀ e ∈ entries, ∀ a ∈ e.written, readable a.2.value)
    (callees : ∀ id b, bodies id = some b → ∀ flow, b.Sound (allowed flow)) (fuel : Nat) :
    Agrees allowed (check ops entries bodies fuel) (evaluate ops entries bodies fuel) := by
  induction fuel with
  | zero =>
    intro flow key domain checked
    contradiction
  | succ fuel ih =>
    intro flow key domain checked state fits
    simp only [check, Option.bind_eq_some_iff] at checked
    obtain ⟨resolved, found, checked⟩ := checked
    split at checked
    · rename_i accepted
      cases checked
      obtain ⟨entry, original, earlier, ordered, _⟩ := resolve_source found
      have read := originals entry (lookup_mem original)
      obtain ⟨values, actualValues, actualDomains⟩ := inputs_sound (evaluate := fun arg =>
        ops.evaluate (withinActual key arg.2 (evaluate ops entries bodies fuel)) state arg.2.value)
        (fun formal arg member acceptedArg => operands _ _ (ih.within key arg.2) flow formal arg.2.value
          (read arg (ordered.mem_iff.mpr member)) acceptedArg state fits) accepted
      obtain ⟨result, executed, within⟩ :=
        callees key.callee resolved.body earlier flow state fits values actualDomains
      have arguments := (checkArguments_iff _ _).mpr actualDomains
      have returned := (ScalarType.contains_iff _ _).mpr within
      exact ⟨result, by simp only [evaluate, found, Option.bind_some, actualValues, arguments,
        ↓reduceIte, executed, returned], within⟩
    · contradiction

end Silver.ScalarFunctions.Occurrence
