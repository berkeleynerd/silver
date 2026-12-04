module

public import Silver.ScalarInitializerHeaderConditionSites
public import Silver.ScalarInitializerTextSiteBounds
public import Silver.PredicateStringActualExecution

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open Compose Predicate Initializers Mixed

/-- Both eager operands are reached. For a short circuit the second operand's
bounds are required precisely when evaluating the first selects that arm. -/
def BooleanOperand.HeaderBounds (names : Bindings.BindingEnvironment) (store : TextStore) (eval : Evaluator) (state : State) :
    BooleanOperand → Prop
  | .existing c => c.ObjectBoundsSafe names state.values state.input state.inputValid state.integers state.booleans ∧
      c.ActualBoundsSafe (TextStore.bounds store) names state.values state.input state.inputValid state.integers state.booleans
  | .textCompare r => ∃ left right, r.left.SiteBounds names store eval state left ∧ r.right.SiteBounds names store eval state right ∧
      r.evaluate eval state = some (r.op.compare left right)
  | .grouped inner | .negated inner => inner.HeaderBounds names store eval state
  | .eager _ a b => a.HeaderBounds names store eval state ∧ b.HeaderBounds names store eval state
  | .shortCircuit reach a b => a.HeaderBounds names store eval state ∧
      (a.evaluate eval state = some reach → b.HeaderBounds names store eval state)
  | .call _ | .scalarCompare .. | .indexed .. => True

theorem BooleanOperand.headerBounds {text : Source} {ctx : ParseContext} {store state caller checker eval flow branches}
    (frame : HeaderTextFrame ctx.names store state) (nested : Agrees caller.Allows checker eval) (allowed : caller.Allows flow state)
    (printable : Bindings.Printable state.input) (cap : state.input.length ≤ maxSourceLength) (term : BooleanOperand)
    (sites : HeaderConditionSites text ctx term) (readable : term.Readable caller) (checked : term.analyze caller checker flow = some branches) :
    term.HeaderBounds ctx.names store eval state := by
  induction term generalizing flow branches with
  | existing c =>
    cases c <;> first | exact ⟨trivial, trivial⟩ | exact False.elim sites
  | call | scalarCompare | indexed => trivial
  | textCompare rel => exact rel.headerBounds frame nested allowed printable cap sites.1 readable checked
  | grouped inner ih => exact ih allowed sites readable checked
  | negated inner ih =>
    obtain ⟨_, read, _⟩ := Option.map_eq_some_iff.mp checked
    exact ih allowed sites readable read
  | eager op a b ia ib =>
    obtain ⟨_, first, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨_, next, _⟩ := Option.map_eq_some_iff.mp rest
    exact ⟨ia allowed sites.1 readable.1 first, ib allowed sites.2 readable.2 next⟩
  | shortCircuit reaches a b ia ib =>
    obtain ⟨_, first, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨_, next, _⟩ := Option.map_eq_some_iff.mp rest
    refine ⟨ia allowed sites.1 readable.1 first, ?_⟩
    intro ran
    obtain ⟨out, selected, reached⟩ := a.sound nested readable.1 allowed first
    cases Option.some.inj (selected.symm.trans ran)
    exact ib reached sites.2 readable.2 next

end Silver.ScalarFunctions.Occurrence
