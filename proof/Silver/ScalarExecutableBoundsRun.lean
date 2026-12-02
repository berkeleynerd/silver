module

public import Silver.ScalarExecutableStatementBounds

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Executable
open Compose Predicate Initializers Packages Statements ControlBlocks

private theorem foldReplay {one two : Runtime → Int → Option Runtime} {held : Source → Prop}
    (step : ∀ s i t, held s.input → one s i = some t → two s i = some t ∧ held t.input)
    (values : List Int) {s t} (initial : held s.input) (ran : Loops.run one s values = some t) :
    Loops.run two s values = some t ∧ held t.input := by
  induction values generalizing s with
  | nil => cases ran; exact ⟨rfl, initial⟩
  | cons i rest ih =>
    obtain ⟨next, first, tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨atHead, h⟩ := step s i next initial first
    obtain ⟨atTail, done⟩ := ih h tail
    exact ⟨Option.bind_eq_some_iff.mpr ⟨next, atHead, atTail⟩, done⟩

/-- Replay exactly the original counted, Range or array iteration, including
the saved binder. The predicate on input holds at every reached body entry. -/
theorem headerReplay {ctx : ParseContext} {env : Statements.Environment} {layout index} {one two : Runtime → Option Runtime}
    {held : Source → Prop} (header : Loops.Header)
    (body : ∀ s t, held s.input → one s = some t → two s = some t ∧ held t.input)
    {s t} (initial : held s.input) (ran : header.run ctx env layout index one s = some t) :
    header.run ctx env layout index two s = some t ∧ held t.input := by
  have point (current : Runtime) (i : Int) (out : Runtime) (h : held current.input)
      (read : Loops.iteration layout index one current i = some out) :
      Loops.iteration layout index two current i = some out ∧ held out.input := by
    obtain ⟨b, first, rfl⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨second, endAt⟩ := body (Loops.enter layout index i current) b h first
    exact ⟨Option.map_eq_some_iff.mpr ⟨b, second, rfl⟩, endAt⟩
  cases header with
  | counted reverse low high =>
    obtain ⟨a, first, next⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨b, second, loop⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨result, final⟩ := foldReplay point _ initial loop
    exact ⟨Option.bind_eq_some_iff.mpr ⟨_, first, Option.bind_eq_some_iff.mpr ⟨_, second, result⟩⟩, final⟩
  | range => exact foldReplay point _ initial ran
  | array reverse descriptor =>
    exact foldReplay (fun current component out h read => point current
      (descriptor.project (current.shared.view layout).integers component) out h read) _ initial ran

noncomputable def requireBounds {α} (fact : Prop) (result : Option α) : Option α := by
  classical exact if fact then result else none

theorem requireBounds_eq {α} {fact : Prop} (ok : fact) (result : Option α) : requireBounds fact result = result := by
  classical exact ite_eq_left ok

theorem requireBounds_success {α} {fact : Prop} {result : Option α} {v} (ran : requireBounds fact result = some v) :
    fact ∧ result = some v := by
  classical
  unfold requireBounds at ran
  split at ran
  · exact ⟨by assumption, ran⟩
  · contradiction

/-- The existing executable block with one extra mathematical condition at
each reached evaluation site. A successful return retains actual and modeled
String bounds at all those sites, including every entered loop iteration. -/
noncomputable def run (static : Bodies) (allocated : TextStore) (ctx : ParseContext) (env : Statements.Environment)
    (layout : FrameLayout) (state : Runtime) : ControlBlocks.Block → Option Runtime
  | .empty => some state
  | .basic head tail =>
    requireBounds (StatementBounds ctx static (env.functions.bodies state.shared.globals)
      (allocated.withValues state.values) (state.state layout) head) (do
      let next ← head.run ctx env layout state
      run static allocated ctx env layout next tail)
  | .procedure call tail =>
    requireBounds (ProcedureBounds ctx static (env.functions.bodies state.shared.globals)
      (allocated.withValues state.values) (state.state layout) call) (do
      let next ← call.run ctx env layout state
      run static allocated ctx env layout next tail)
  | .conditional arm yes no tail =>
    let bodies := env.functions.bodies state.shared.globals
    requireBounds (ExpressionBounds ctx static bodies (allocated.withValues state.values) (state.state layout)
      (arm.condition.original.input ExpressionActual.boolean).value) (do
      let truth ← arm.choose ctx bodies (state.state layout)
      let next ← if truth then run static allocated ctx env layout state yes else run static allocated ctx env layout state no
      run static allocated ctx env layout next tail)
  | .iteration inner index header body tail =>
    requireBounds (LoopBounds ctx static (env.functions.bodies state.shared.globals)
      (allocated.withValues state.values) (state.state layout) header) (do
      let next ← header.run ctx env layout index (fun current => run static allocated inner env layout current body) state
      run static allocated ctx env layout next tail)

/-- Erasing the per-site bounds evidence yields exactly the original runtime
state, effect sequence, chosen branches and loop stores. -/
theorem run_original {static allocated ctx env layout state code result}
    (checked : run static allocated ctx env layout state code = some result) : ControlBlocks.Block.run ctx env layout state code = some result := by
  induction code generalizing ctx state result with
  | empty => exact checked
  | basic head tail ih =>
    obtain ⟨next, first, rest⟩ := Option.bind_eq_some_iff.mp (requireBounds_success checked).2
    exact Option.bind_eq_some_iff.mpr ⟨next, first, ih rest⟩
  | procedure call tail ih =>
    obtain ⟨next, first, rest⟩ := Option.bind_eq_some_iff.mp (requireBounds_success checked).2
    exact Option.bind_eq_some_iff.mpr ⟨next, first, ih rest⟩
  | conditional arm yes no tail ihYes ihNo ihTail =>
    obtain ⟨truth, guard, next⟩ := Option.bind_eq_some_iff.mp (requireBounds_success checked).2
    refine Option.bind_eq_some_iff.mpr ⟨truth, guard, ?_⟩
    cases truth with
    | false =>
      obtain ⟨middle, armRun, rest⟩ := Option.bind_eq_some_iff.mp next
      exact Option.bind_eq_some_iff.mpr ⟨middle, ihNo armRun, ihTail rest⟩
    | true =>
      obtain ⟨middle, armRun, rest⟩ := Option.bind_eq_some_iff.mp next
      exact Option.bind_eq_some_iff.mpr ⟨middle, ihYes armRun, ihTail rest⟩
  | iteration inner index header body tail ihBody ihTail =>
    obtain ⟨middle, loop, rest⟩ := Option.bind_eq_some_iff.mp (requireBounds_success checked).2
    have erased := headerReplay (held := fun _ => True) header (fun _ _ _ r => ⟨ihBody r, trivial⟩) trivial loop
    exact Option.bind_eq_some_iff.mpr ⟨middle, erased.1, ihTail rest⟩

end Silver.ScalarFunctions.Occurrence.Mixed.Executable
