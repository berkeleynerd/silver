module

public import Silver.ScalarCallConditionalComposition
public import Silver.ScalarInitializerEntries

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Predicate Packages Statements

def Statements.Statement.Silent : Statements.Statement → Prop
  | .null | .assignment _ _ | .arrayAssignment _ | .textAssignment _ => True
  | .reject | .output _ => False

theorem Statements.Statement.silent_effects {item : Statements.Statement} {ctx env layout state out}
    (silent : item.Silent) (ran : item.run ctx env layout state = some out) : out.effects = state.effects := by
  cases item with
  | null => cases ran; rfl
  | reject | output => contradiction
  | assignment =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, _, done⟩ := Option.bind_eq_some_iff.mp rest
    cases done; rfl
  | textAssignment =>
    obtain ⟨_, _, done⟩ := Option.map_eq_some_iff.mp ran
    cases done
    rfl
  | arrayAssignment =>
    obtain ⟨pair, _, rest⟩ := Option.bind_eq_some_iff.mp ran
    rcases pair with ⟨target, value⟩
    obtain ⟨_, _, done⟩ := Option.bind_eq_some_iff.mp rest
    cases done; rfl

theorem ProcedureCall.Statement.effects {call : ProcedureCall.Statement} {ctx env layout state out}
    (ran : call.run ctx env layout state = some out) : out.effects = state.effects := by
  cases call <;>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ran <;>
    obtain ⟨_, _, done⟩ := Option.bind_eq_some_iff.mp rest <;>
    cases done <;> rfl

theorem Loops.run_effects {step : Runtime → Int → Option Runtime}
    (preserved : ∀ a v b, step a v = some b → b.effects = a.effects)
    {state values out} (ran : Loops.run step state values = some out) : out.effects = state.effects := by
  induction values generalizing state with
  | nil => cases ran; rfl
  | cons value values ih =>
    obtain ⟨next, first, rest⟩ := Option.bind_eq_some_iff.mp ran
    exact (ih rest).trans (preserved state value next first)

theorem Loops.iteration_effects {layout index body state value out}
    (preserved : ∀ a b, body a = some b → b.effects = a.effects)
    (ran : Loops.iteration layout index body state value = some out) : out.effects = state.effects := by
  obtain ⟨next, bodyRun, done⟩ := Option.map_eq_some_iff.mp ran
  cases done
  simpa only [Loops.restore, Loops.enter] using
    preserved (Loops.enter layout index value state) next bodyRun

theorem Loops.Header.effects {header : Loops.Header} {ctx env layout index body state out}
    (preserved : ∀ a b, body a = some b → b.effects = a.effects)
    (ran : header.run ctx env layout index body state = some out) : out.effects = state.effects := by
  cases header with
  | counted reverse lower upper =>
    obtain ⟨a, _, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨b, _, folded⟩ := Option.bind_eq_some_iff.mp rest
    exact Loops.run_effects (fun _ _ _ step => Loops.iteration_effects preserved step) folded
  | range reverse bounds =>
    exact Loops.run_effects (fun _ _ _ step => Loops.iteration_effects preserved step) ran
  | array reverse descriptor =>
    exact Loops.run_effects (fun _ _ _ step => Loops.iteration_effects preserved step) ran

namespace ControlBlocks

/-- A syntactic fact recovered from closed routine parsing. Output and Reject
are absent; local/library procedure calls preserve the caller's effect trace. -/
def Block.Silent : Block → Prop
  | .empty => True
  | .basic head rest => head.Silent ∧ rest.Silent
  | .procedure _ rest => rest.Silent
  | .conditional _ yes no rest => yes.Silent ∧ no.Silent ∧ rest.Silent
  | .iteration _ _ _ body rest => body.Silent ∧ rest.Silent

theorem Block.silent_effects {code : Block} {ctx env layout state out}
    (silent : code.Silent) (ran : code.run ctx env layout state = some out) : out.effects = state.effects := by
  induction code generalizing ctx state out with
  | empty => cases ran; rfl
  | basic head rest ih =>
    obtain ⟨next, first, tail⟩ := Option.bind_eq_some_iff.mp ran
    exact (ih silent.2 tail).trans (head.silent_effects silent.1 first)
  | procedure call rest ih =>
    obtain ⟨next, first, tail⟩ := Option.bind_eq_some_iff.mp ran
    exact (ih silent tail).trans (call.effects first)
  | conditional arm yes no rest ihYes ihNo ihRest =>
    obtain ⟨truth, _, selected⟩ := Option.bind_eq_some_iff.mp ran
    cases truth with
    | true =>
      obtain ⟨next, branch, tail⟩ := Option.bind_eq_some_iff.mp selected
      exact (ihRest silent.2.2 tail).trans (ihYes silent.1 branch)
    | false =>
      obtain ⟨next, branch, tail⟩ := Option.bind_eq_some_iff.mp selected
      exact (ihRest silent.2.2 tail).trans (ihNo silent.2.1 branch)
  | iteration inner index header body rest ihBody ihRest =>
    obtain ⟨next, first, tail⟩ := Option.bind_eq_some_iff.mp ran
    exact (ihRest silent.2 tail).trans
      (header.effects (fun _ _ bodyRun => ihBody silent.1 bodyRun) first)

def Block.NoProcedures : Block → Prop
  | .empty => True
  | .basic _ rest => rest.NoProcedures
  | .procedure _ _ => False
  | .conditional _ yes no rest => yes.NoProcedures ∧ no.NoProcedures ∧ rest.NoProcedures
  | .iteration _ _ _ body rest => body.NoProcedures ∧ rest.NoProcedures

theorem Block.noProcedures_match {code : Block} (none : code.NoProcedures) (env : Statements.Environment) :
    code.CallsMatch env := by
  induction code with
  | empty => trivial
  | basic head rest ih => exact ih none
  | procedure => contradiction
  | conditional arm yes no rest ihYes ihNo ihRest => exact ⟨ihYes none.1, ihNo none.2.1, ihRest none.2.2⟩
  | iteration inner index header body rest ihBody ihRest => exact ⟨ihBody none.1, ihRest none.2⟩

theorem Block.localBinders (code : Block) : code.LocalBinders Initializers.localLayout := by
  induction code with
  | empty => trivial
  | basic head rest ih | procedure head rest ih => exact ih
  | conditional arm yes no rest ihYes ihNo ihRest => exact ⟨ihYes, ihNo, ihRest⟩
  | iteration inner index header body rest ihBody ihRest => exact ⟨⟨index, rfl⟩, ihBody, ihRest⟩

end ControlBlocks
end Silver.ScalarFunctions.Occurrence.Mixed
