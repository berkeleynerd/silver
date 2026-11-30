module

public import Silver.ScalarCheckedCallOccurrence

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence

private theorem within_congr {σ β : Type} {outer : Key} (actual : Payload α)
    {left right : σ → Key → Option β}
    (agree : ∀ child, child.site.Nested outer.site → ∀ context, left context child = right context child) :
    withinActual outer actual left = withinActual outer actual right := by
  funext context child
  unfold withinActual
  split
  · rename_i inside
    exact agree child inside.1 context
  · rfl

private theorem fuel_ext {σ β : Type} (run : Nat → σ → Key → Option β)
    (step : ∀ before after key,
      (∀ child, child.site.Nested key.site → ∀ ctx, run before ctx child = run after ctx child) →
        ∀ ctx, run (before + 1) ctx key = run (after + 1) ctx key)
    (before after : Nat) (key : Key) (first : key.site.width < before) (second : key.site.width < after) :
    ∀ ctx, run before ctx key = run after ctx key := by
  induction before generalizing after key with
  | zero => omega
  | succ before ih =>
    cases after with
    | zero => omega
    | succ after =>
      apply step
      intro child nested
      have smaller := nested.width_lt
      exact ih after child (by omega) (by omega)

theorem check_fuel {ops : Operations α} {entries : List (Entry α)} {bodies : Bodies}
    (before after : Nat) (key : Key) (first : key.site.width < before) (second : key.site.width < after)
    (flow : Predicate.Flow) : check ops entries bodies before flow key = check ops entries bodies after flow key := by
  apply fuel_ext (check ops entries bodies) _ before after key first second flow
  intro a b outer agree ctx
  have same (actual : Payload α) := within_congr actual agree
  simp only [check, same]

theorem evaluate_fuel {ops : Operations α} {entries : List (Entry α)} {bodies : Bodies}
    (before after : Nat) (key : Key) (first : key.site.width < before) (second : key.site.width < after)
    (state : State) : evaluate ops entries bodies before state key = evaluate ops entries bodies after state key := by
  apply fuel_ext (evaluate ops entries bodies) _ before after key first second state
  intro a b outer agree ctx
  have same (actual : Payload α) := within_congr actual agree
  simp only [evaluate, same]

/-- Strict containment supplies enough fuel from the actual original span. -/
def checkAt (ops : Operations α) (entries : List (Entry α)) (bodies : Bodies) : Checker :=
  fun flow key => check ops entries bodies (key.site.width + 1) flow key

def evaluateAt (ops : Operations α) (entries : List (Entry α)) (bodies : Bodies) : Evaluator :=
  fun state key => evaluate ops entries bodies (key.site.width + 1) state key

theorem checked_execution {ops : Operations α} {entries : List (Entry α)} {bodies : Bodies}
    {allowed : Predicate.Flow → State → Prop} {readable : α → Prop}
    (operands : ops.Sound allowed readable)
    (originals : ∀ e ∈ entries, ∀ a ∈ e.written, readable a.2.value)
    (callees : ∀ id b, bodies id = some b → ∀ flow, b.Sound (allowed flow)) :
    Agrees allowed (checkAt ops entries bodies) (evaluateAt ops entries bodies) := by
  intro flow key
  exact check_sound operands originals callees (key.site.width + 1) flow key

end Silver.ScalarFunctions.Occurrence
