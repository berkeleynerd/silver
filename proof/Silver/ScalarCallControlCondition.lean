module

public import Silver.ScalarCallAssignmentExecution
public import Silver.ScalarCallExpressionObligations
public import Silver.ScalarCallReadEffects
public import Silver.ApplicationPackageBodiesStatementModel
public import Silver.ApplicationScanReads

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Control
open Predicate PackageBindings ApplicationPackages Compose ScalarReadEffects

/-- The reached conditional read supplies the Boolean expression, its exact
nested call table and the physical alternatives used by the next arm. -/
structure Arm where
  condition : ConditionReading
  thenInput : ApplicationScan

def effects (ctx : ParseContext) (catalog : Visibility.Catalog) (value : ConditionReading) : ReadEffect :=
  ReadEffects.complete ⟨ctx, catalog, none⟩ (.boolean value.original.value.term) value.original.value.entries

def thenInput (text : Source) (ctx : ParseContext) (catalog : Visibility.Catalog) (before : ApplicationScan)
    (condition : ConditionReading) : ApplicationScan :=
  let entered := before.withReadEffect (unionReads before.readEffect (effects ctx catalog condition))
  {entered with scan := {before.scan with position := fixedAfter text condition.original.after "then" true, facts := condition.whenTrue}}

def readArm (text : Source) (ctx : ParseContext) (catalog : Visibility.Catalog) (conditions : ConditionGrammar text)
    (before : ApplicationScan) : Option Arm := do
  let result ← conditions.read before.scan.facts before.scan.position
  if result.original.after = 0 then none else
  let selected := thenInput text ctx catalog before result
  if selected.scan.position ≤ before.scan.position then none else some ⟨result, selected⟩

noncomputable def reached (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (model : ActiveFlow → Flow) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) (before : ApplicationScan) :=
  readArm file.prefixBytes ctx catalog ((reachedSource file ctx catalog ⟨0,0⟩ model bodies lengths).condition .allElements) before

def Arm.checks (arm : Arm) (ctx : ParseContext) (bodies : Bodies) (flow : Flow) : List Obligation :=
  arm.condition.original.value.term.obligations (callerAt ctx)
    (checkAt (expressionActualOps (callerAt ctx)) arm.condition.original.value.entries bodies)
    (expressionCallObligations (callerAt ctx) arm.condition.original.value.entries bodies) flow

def Arm.choose (arm : Arm) (ctx : ParseContext) (bodies : Bodies) (state : State) : Option Bool :=
  arm.condition.original.value.term.evaluate
    (evaluateAt (expressionActualOps (callerAt ctx)) arm.condition.original.value.entries bodies) state

structure Original (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog) (model : ActiveFlow → Flow)
    (bodies : Bodies) (before : ApplicationScan) (arm : Arm) : Prop where
  reading : arm.condition.Valid file ctx model bodies before.scan.position before.scan.facts
  input : arm.thenInput = thenInput file.prefixBytes ctx catalog before arm.condition
  advance : before.scan.position < arm.thenInput.scan.position

theorem read_original {file : OriginalFile} {ctx catalog model bodies} {g : ConditionGrammar file.prefixBytes} {before arm}
    (grammar : g.Valid ctx model bodies) (start : file.first ≤ before.scan.position)
    (bounded : before.scan.position ≤ file.prefixBytes.length + 1)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount before.scan.facts)
    (within : before.scan.facts.path.Bounded)
    (found : readArm file.prefixBytes ctx catalog g before = some arm) : Original file ctx catalog model bodies before arm := by
  obtain ⟨condition, read, selected⟩ := Option.bind_eq_some_iff.mp found
  split at selected
  · contradiction
  dsimp only at selected
  split at selected
  · contradiction
  · rename_i progressed
    cases selected
    exact ⟨grammar start bounded compatible within ((g.recognizes bounded).mp read), rfl, Nat.lt_of_not_ge progressed⟩

attribute [local irreducible] effects

/-- All guard obligations are discharged even when an earlier arm is taken at
runtime. The false path carried to an elsif is the original unselected path. -/
theorem Original.checked {file ctx catalog model bodies before arm} (source : Original file ctx catalog model bodies before arm) :
    discharged (arm.checks ctx bodies (model before.scan.facts)) = true ∧
      arm.thenInput.scan.facts = arm.condition.whenTrue ∧
      arm.thenInput.reads = stateUnion before.reads (effects ctx catalog arm.condition).stateReads := by
  have facts := congrArg (fun s : ApplicationScan => s.scan.facts) source.input
  have reads := congrArg ApplicationScan.reads source.input
  simp only [thenInput, ApplicationScan.withReadEffect, ApplicationScan.readEffect, unionReads] at facts reads
  exact ⟨arm.condition.original.value.term.obligations_discharge
    (expressionCallObligations_complete (callerAt ctx) arm.condition.original.value.entries bodies) source.reading.branches.checked,
    facts, reads⟩

theorem Original.selected {file ctx catalog model static before arm} {bodies : Bodies} {state : State}
    (source : Original file ctx catalog model static before arm) (same : SameDeclarations static bodies)
    (safe : ∀ id body, bodies id = some body → ∀ f, body.Sound ((callerAt ctx).Allows f))
    (allowed : (callerAt ctx).Allows (model before.scan.facts) state) :
    ∃ truth, arm.choose ctx bodies state = some truth ∧
      (callerAt ctx).Allows (model (outcome arm.condition.result truth)) state :=
  ConditionReading.execution source.reading.source source.reading.branches same safe allowed

/-- Executing an original guard preserves the caller's actual rejection flag
on the chosen continuation, including short-circuit paths and joins. -/
theorem Original.selectedFlow {file ctx catalog model static before arm} {bodies : Bodies} {state : State}
    {rejected : Bool} (source : Original file ctx catalog model static before arm)
    (same : SameDeclarations static bodies)
    (safe : ∀ id body, bodies id = some body → ∀ f, body.Sound ((callerAt ctx).Allows f))
    (allowed : (callerAt ctx).Allows (model before.scan.facts) state)
    (incoming : (model before.scan.facts).Allows state.inputValid state.input.length rejected state.integers) :
    ∃ truth, arm.choose ctx bodies state = some truth ∧
      (model (outcome arm.condition.result truth)).Allows state.inputValid state.input.length rejected state.integers := by
  have analyzed := source.reading.branches.checked
  rw [checkAt_declarations _ _ same] at analyzed
  exact arm.condition.original.value.term.sound_flow
    (checked_execution (expressionActualOps_sound _) source.reading.source.readable safe)
    source.reading.source.term allowed.1 allowed.2.1 incoming analyzed

end Silver.ScalarFunctions.Occurrence.Mixed.Control
