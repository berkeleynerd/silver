module

public import Silver.ScalarCallStatementRuntime
public import Silver.ProcedureEffectSummary
public import Silver.ScalarCallRejectReading
public import Silver.ScalarCallArrayWriteReading
public import Silver.ScalarOutputStatementReading
public import Silver.ScalarTextAssignmentReading

public import Silver.ScalarOutputBasicDispatch
public import Silver.ScalarCallAssignmentObligations
public import Silver.ScalarExpressionFunctionBody
public import Silver.PackageSharedCallSafety

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Statements
open Predicate Packages PackageBindings ApplicationPackages ApplicationPackageBodies.Basic

/-- Scalar destinations share one mixed RHS, including a whole function call.
The source relation below chooses the target at the original statement cursor. -/
inductive Statement
  | null
  | reject
  | assignment (target : Target) (value : Assignments.Rhs)
  | arrayAssignment (value : ArrayWrite.Payload)
  | textAssignment (value : TextAssignment.Payload)
  | output (value : OutputStatement.Payload)

abbrev Block := List Statement

structure CheckResult where
  flow : Flow
  obligations : List Predicate.Obligation

def checkedRhs (ctx : ParseContext) (static : Bodies) (flow : Flow) : Assignments.Rhs → Bool
  | .integer v => decide (v.original.value.term.infer
      (checkAt (expressionActualOps (callerAt ctx)) v.original.value.entries static) flow = some v.bounds)
  | .boolean v => (v.original.value.term.analyze (callerAt ctx)
      (checkAt (expressionActualOps (callerAt ctx)) v.original.value.entries static) flow).isSome

def Statement.check (ctx : ParseContext) (static : Bodies) (flow : Flow) : Statement → Option CheckResult
  | .null => some ⟨flow, []⟩
  | .reject => some ⟨{flow with path := flow.path.reject}, []⟩
  | .assignment target rhs =>
    if checkedRhs ctx static flow rhs && target.check ctx.analysis (callerAt ctx).booleans rhs.domain then
      some ⟨target.after rhs.domain flow, rhs.obligations (callerAt ctx) static flow target⟩
    else none
  | .arrayAssignment value => (value.check (callerAt ctx) static flow).map fun checks => ⟨flow, checks⟩
  | .textAssignment value => (value.check ctx static flow).map fun checks => ⟨flow, checks⟩
  | .output value => (value.check ctx static flow).map fun checks => ⟨flow, checks⟩

def Block.check (ctx : ParseContext) (static : Bodies) (flow : Flow) : Block → Option CheckResult
  | [] => some ⟨flow, []⟩
  | head :: tail => do
    let first ← head.check ctx static flow
    let rest ← Block.check ctx static first.flow tail
    return ⟨rest.flow, first.obligations ++ rest.obligations⟩

def Runtime.writeText (s : Runtime) (target : Nat) (bytes : Source) : Runtime :=
  {s with values := Bindings.put s.values target bytes}

def Statement.run (ctx : ParseContext) (env : Environment) (layout : FrameLayout)
    (s : Runtime) : Statement → Option Runtime
  | .null => some s
  | .reject => some (s.emit .reject)
  | .assignment target rhs => do
    let value ← rhs.evaluate ctx (env.functions.bodies s.shared.globals) (s.state layout)
    let _ ← target.checkedWrite value (s.state layout)
    return s.write layout target value
  | .arrayAssignment payload => do
    let (target, value) ← payload.evaluate (callerAt ctx) (env.functions.bodies s.shared.globals) (s.state layout)
    let _ ← target.checkedWrite value (s.state layout)
    return s.write layout target value
  | .textAssignment payload => (payload.evaluate ctx (env.functions.bodies s.shared.globals) (s.state layout)).map (s.writeText payload.target)
  | .output payload => (payload.emit ctx (env.functions.bodies s.shared.globals) (s.state layout)).map s.emit

def Statement.outputAt : Statement → PathFacts.Context → Bool
  | .output _, path => path.invalidReachable
  | _, _ => false

/-- A direct statement appends its own event to the actual incoming trace.
The absence of an invalid path is needed only for the direct output event. -/
theorem Statement.run_extension {ctx env layout item schema flow} {s result : Runtime}
    (fits : s.Fits ctx layout schema flow) (ran : Statement.run ctx env layout s item = some result) :
    ProcedureEffects.Extension s.inputValid (item.outputAt flow.path) s.effects result.effects := by
  cases item with
  | null => cases ran; exact .same _ _
  | reject => cases ran; exact .reject _ _
  | assignment _ _ =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, _, done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    exact .same _ _
  | arrayAssignment _ =>
    obtain ⟨⟨_, _⟩, _, rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, _, done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    exact .same _ _
  | textAssignment _ =>
    obtain ⟨_, _, done⟩ := Option.map_eq_some_iff.mp ran
    cases done
    exact .same _ _
  | output _ =>
    obtain ⟨effect, _, done⟩ := Option.map_eq_some_iff.mp ran
    cases done
    exact ProcedureEffects.Extension.output fits.allowed.1 _ effect

def Block.run (ctx : ParseContext) (env : Environment) (layout : FrameLayout) (s : Runtime) :
    Block → Option Runtime
  | [] => some s
  | head :: tail => do
    let next ← head.run ctx env layout s
    Block.run ctx env layout next tail

/-- Each source step retains the admission cursor, exact mixed RHS and the
scanner transition including the terminating semicolon. -/
inductive StepAt (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (static : Bodies) (lengths : ConditionGrammar file.prefixBytes) :
    ApplicationScan → Statement → ApplicationScan → Prop
  | null {before} (present : before.scan.position ≠ 0)
      (selected : Basic.kind file.prefixBytes ctx before.scan = .null)
      (progress : before.scan.position < (bodyTokens file.prefixBytes before.scan
        [.word "null", .symbol ";"]).position) :
      StepAt file ctx catalog static lengths before .null
        {before with scan := bodyTokens file.prefixBytes before.scan [.word "null", .symbol ";"]}
  | reject {before after} (source : Rejection.At file ctx before after) :
      StepAt file ctx catalog static lengths before .reject after
  | assignment {before rhs} (present : before.scan.position ≠ 0)
      (selected : Basic.kind file.prefixBytes ctx before.scan = Basic.assignmentKind rhs)
      (source : Assignments.At file ctx (reachedSource file ctx catalog ⟨0, 0⟩ (fun f => ctx.flow f) static lengths)
        (fun f => ctx.flow f) static before.scan rhs)
      (start : file.first ≤ scalarAssignmentStart file.prefixBytes before.scan)
      (bounded : scalarAssignmentStart file.prefixBytes before.scan ≤ file.prefixBytes.length + 1)
      (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount before.scan.facts)
      (within : before.scan.facts.path.Bounded)
      (accepted : (rhs.scan file.prefixBytes ctx before.scan).position ≠ 0)
      (progress : before.scan.position < (bodyToken file.prefixBytes
        (rhs.scan file.prefixBytes ctx before.scan) (.symbol ";")).position) :
      StepAt file ctx catalog static lengths before
        (.assignment (functionAssignmentTarget file.prefixBytes ctx before.scan) rhs)
        (Basic.finish file.prefixBytes before (rhs.finish file.prefixBytes ctx catalog before))
  | arrayAssignment {before r} (present : before.scan.position ≠ 0)
      (selected : Basic.kind file.prefixBytes ctx before.scan = r.kind)
      (source : ArrayWrite.At file ctx catalog static lengths before.scan r)
      (arrays : ctx.ArraysReady file.prefixBytes)
      (advanced : before.scan.position < r.value.after)
      (progress : before.scan.position <
        (bodyToken file.prefixBytes (r.finish ctx catalog before).scan (.symbol ";")).position) :
      StepAt file ctx catalog static lengths before (.arrayAssignment r.payload)
        (Basic.finish file.prefixBytes before (r.finish ctx catalog before))
  | textAssignment {before payload after}
      (source : TextAssignment.At (file := file) ⟨ctx, before, catalog, static, lengths⟩ payload after)
      (ready : (TextAssignment.Site.mk ctx before catalog static lengths : TextAssignment.Site file).Ready) :
      StepAt file ctx catalog static lengths before (.textAssignment payload) after
  | output {before payload after}
      (source : OutputStatement.At file ctx catalog static lengths before payload after)
      (names : Compose.NamesBoundsValid ctx.names)
      (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount before.scan.facts)
      (within : before.scan.facts.path.Bounded) :
      StepAt file ctx catalog static lengths before (.output payload) after

inductive SourceAt (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (static : Bodies) (lengths : ConditionGrammar file.prefixBytes) :
    ApplicationScan → Block → ApplicationScan → Prop
  | nil {scan} : SourceAt file ctx catalog static lengths scan [] scan
  | cons {before middle after head tail} : StepAt file ctx catalog static lengths before head middle →
      SourceAt file ctx catalog static lengths middle tail after →
      SourceAt file ctx catalog static lengths before (head :: tail) after

private theorem finish_risk {text} {before raw : ApplicationScan}
    (advance : before.scan.position < (bodyToken text raw.scan (.symbol ";")).position) :
    (Basic.finish text before raw).scan.outputOnInvalid = raw.scan.outputOnInvalid := by
  rw [Basic.finish, ite_eq_right (Nat.not_le.mpr advance)]
  rfl

private theorem assignment_risk {text ctx scan} (rhs : Assignments.Rhs)
    (accepted : (rhs.scan text ctx scan).position ≠ 0) :
    (rhs.scan text ctx scan).outputOnInvalid = scan.outputOnInvalid := by
  cases rhs <;> simp only [Assignments.Rhs.scan, Assignments.integerScan, Assignments.booleanScan] at accepted ⊢
  all_goals split at accepted <;> first
    | exact False.elim (accepted rfl)
    | (rename_i good; rw [ite_eq_right good])

theorem StepAt.outputOnInvalid {file ctx catalog static lengths before item after}
    (source : StepAt file ctx catalog static lengths before item after) :
    after.scan.outputOnInvalid = (before.scan.outputOnInvalid || item.outputAt before.scan.facts.path) := by
  cases source with
  | null => exact (Bool.or_false _).symm
  | reject taken => simpa only [Statement.outputAt, Bool.or_false] using taken.effects.2.2
  | @assignment rhs _ _ _ _ _ _ _ accepted progress =>
    have scan : (rhs.finish file.prefixBytes ctx catalog before).scan = rhs.scan file.prefixBytes ctx before.scan := by
      unfold Assignments.Rhs.finish
      dsimp only
      split <;> rfl
    rw [finish_risk (by rw [scan]; exact progress), scan, assignment_risk rhs accepted]
    simp only [Statement.outputAt, Bool.or_false]
  | arrayAssignment _ _ _ _ _ progress =>
    rw [finish_risk progress]
    exact (Bool.or_false _).symm
  | textAssignment taken _ =>
    rw [taken.fields.1]
    exact (Bool.or_false _).symm
  | output taken _ _ _ => exact taken.effects.2.2.1

theorem StepAt.outputMonotone {file ctx catalog static lengths before item after}
    (source : StepAt file ctx catalog static lengths before item after) (quiet : after.scan.outputOnInvalid = false) :
    before.scan.outputOnInvalid = false := (Bool.or_eq_false_iff.mp (source.outputOnInvalid.symm.trans quiet)).1

theorem StepAt.effectExtension {file ctx catalog static lengths before item after env layout schema}
    (source : StepAt file ctx catalog static lengths before item after) {s result : Runtime}
    (fits : s.Fits ctx layout schema (ctx.flow before.scan.facts)) (ran : item.run ctx env layout s = some result) :
    ProcedureEffects.Extension s.inputValid after.scan.outputOnInvalid s.effects result.effects :=
  (Statement.run_extension fits ran).weaken fun quiet =>
    (Bool.or_eq_false_iff.mp (source.outputOnInvalid.symm.trans quiet)).2

structure ReaderFacts (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (static : Bodies) (lengths : ConditionGrammar file.prefixBytes) : Prop where
  readers : (reachedSource file ctx catalog ⟨0, 0⟩ (fun f => ctx.flow f) static lengths).Valid ctx
    (fun f => ctx.flow f) static
  base : ScalarMetadata.BaseReady ctx.scalarNames ctx.declarationCount
  flags : ctx.booleanNames.length ≤ BooleanBindings.maxBindings
  body : ctx.elaborating = false

/-- The source-selected statement produces its obligations from its incoming
physical flow, including in a routine which is never invoked. -/
theorem StepAt.checked {file ctx catalog static lengths before item after}
    (source : StepAt file ctx catalog static lengths before item after)
    (readers : ReaderFacts file ctx catalog static lengths) :
    ∃ checks, item.check ctx static (ctx.flow before.scan.facts) = some ⟨ctx.flow after.scan.facts, checks⟩ ∧
      Predicate.discharged checks = true := by
  cases source with
  | null => exact ⟨[], rfl, rfl⟩
  | reject original => exact ⟨[], by simp only [Statement.check, original.flow], rfl⟩
  | @assignment rhs present selected original start bounded compatible within accepted progress =>
    let target := functionAssignmentTarget file.prefixBytes ctx before.scan
    let entry := ctx.flow before.scan.facts
    let raw := rhs.scan file.prefixBytes ctx before.scan
    let final := Basic.finish file.prefixBytes before (rhs.finish file.prefixBytes ctx catalog before)
    have finalFacts : final.scan.facts = raw.facts := by
      have originalScan : (rhs.finish file.prefixBytes ctx catalog before).scan = raw := by
        simp [Assignments.Rhs.finish, accepted, raw]
      change (Basic.finish _ _ _).scan.facts = _
      unfold Basic.finish
      dsimp only
      rw [originalScan, ite_eq_right (Nat.not_le.mpr progress)]
      rfl
    have assigned := original.projected_call
    obtain ⟨_, typed, changed⟩ :=
      assignment_result_checks readers.base readers.flags compatible.count readers.body (assigned ▸ accepted)
    rw [Assignments.Rhs.callResult_domain] at typed changed
    rw [← assigned] at changed
    have targetOK : target.check ctx.analysis (callerAt ctx).booleans rhs.domain = true := typed
    have after : target.after rhs.domain entry = ctx.flow final.scan.facts :=
      changed.trans (congrArg (fun facts => ctx.flow facts) finalFacts.symm)
    have rhsOK : checkedRhs ctx static entry rhs = true := by
      have proof := (original.source_and_check readers.readers start bounded compatible within).2
      cases rhs with
      | integer value => exact decide_eq_true proof
      | boolean value => exact Option.isSome_iff_exists.mpr ⟨_, proof⟩
    refine ⟨rhs.obligations (callerAt ctx) static entry target, ?_,
      original.obligations_discharge readers.readers start bounded compatible within readers.base readers.flags
        readers.body accepted⟩
    change (Statement.assignment target rhs).check ctx static entry = some ⟨ctx.flow final.scan.facts, _⟩
    simp only [Statement.check, rhsOK, targetOK, Bool.and_self, ↓reduceIte, after]
  | @arrayAssignment r present selected original arrays advanced progress =>
    obtain ⟨_, _, checks, checked, discharged⟩ := original.checked readers.readers arrays readers.body
    refine ⟨checks, ?_, discharged⟩
    simp only [Statement.check, checked, Option.map_some, r.finishFacts progress]
  | textAssignment original _ =>
    obtain ⟨checks, accepted, discharged⟩ := original.checked
    dsimp only [TextAssignment.Site.flow] at accepted
    refine ⟨checks, ?_, discharged⟩
    simp only [Statement.check, accepted, Option.map_some, original.fields.2.2.2.1]
  | output original _ _ _ =>
    obtain ⟨⟨checks, checked, discharged⟩, same, _⟩ := original.checked
    exact ⟨checks, by simp only [Statement.check, checked, Option.map_some, same], discharged⟩

theorem SourceAt.checked {file ctx catalog static lengths before block after}
    (source : SourceAt file ctx catalog static lengths before block after)
    (readers : ReaderFacts file ctx catalog static lengths) :
    ∃ checks, Block.check ctx static (ctx.flow before.scan.facts) block = some ⟨ctx.flow after.scan.facts, checks⟩ ∧
      Predicate.discharged checks = true := by
  induction source with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons head _ ih =>
    obtain ⟨first, checked, discharged⟩ := head.checked readers
    obtain ⟨rest, checkedRest, dischargedRest⟩ := ih
    refine ⟨first ++ rest, ?_, ?_⟩
    · simp [Block.check, checked, checkedRest]
    · rw [Predicate.discharged_append, discharged, dischargedRest, Bool.and_self]

/-- Each shared write uses the resolved layout and the earlier callables at
the frame reached by that particular statement. -/
theorem StepAt.checked_run {file ctx catalog lengths before item after}
    {env : Environment} {reference : Frame} {layout : FrameLayout} {schema : StateSchema}
    (source : StepAt file ctx catalog (env.functions.bodies reference) lengths before item after)
    (readers : ReaderFacts file ctx catalog (env.functions.bodies reference) lengths)
    (prefixValid : env.functions.Valid schema) (valid : schema.Valid)
    (frame : layout.Context schema ctx.analysis) {s : Runtime}
    (fits : s.Fits ctx layout schema (ctx.flow before.scan.facts)) :
    ∃ checks out,
      item.check ctx (env.functions.bodies reference) (ctx.flow before.scan.facts) =
        some ⟨ctx.flow after.scan.facts, checks⟩ ∧
      Predicate.discharged checks = true ∧ item.run ctx env layout s = some out ∧
      out.Fits ctx layout schema (ctx.flow after.scan.facts) := by
  obtain ⟨checks, checked, discharged⟩ := source.checked readers
  cases source with
  | null => exact ⟨checks, s, checked, discharged, rfl, fits⟩
  | reject original =>
    refine ⟨checks, s.emit .reject, checked, discharged, rfl, ?_⟩
    rw [original.flow]
    refine ⟨fits.globals, fits.declared, fits.strings, ⟨?_, fits.allowed.2⟩, ?_⟩
    · change (ctx.flow before.scan.facts).path.reject.Allows s.inputValid s.input.length
        ((s.effects ++ [Sequence.Effect.reject]).contains Sequence.Effect.reject)
      simpa only [List.contains_append, List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.or_true]
        using PathFacts.Context.reject_sound fits.allowed.1
    · intro effect member
      rcases List.mem_append.mp member with earlier | rejected
      · exact fits.effects effect earlier
      · have equal := List.mem_singleton.mp rejected
        subst effect
        trivial
  | @assignment rhs present selected original start bounded compatible within accepted progress =>
    let target := functionAssignmentTarget file.prefixBytes ctx before.scan
    let static := env.functions.bodies reference
    let entry := ctx.flow before.scan.facts
    let final := Basic.finish file.prefixBytes before (rhs.finish file.prefixBytes ctx catalog before)
    change (if checkedRhs ctx static entry rhs && target.check ctx.analysis (callerAt ctx).booleans rhs.domain then
      some (⟨target.after rhs.domain entry, rhs.obligations (callerAt ctx) static entry target⟩ : CheckResult)
      else none) = some ⟨ctx.flow final.scan.facts, checks⟩ at checked
    have guards : checkedRhs ctx static entry rhs && target.check ctx.analysis (callerAt ctx).booleans rhs.domain := by
      by_cases ok : (checkedRhs ctx static entry rhs && target.check ctx.analysis (callerAt ctx).booleans rhs.domain) = true
      · exact ok
      · simp [ok] at checked
    have targetOK := (Bool.and_eq_true_iff.mp guards).2
    have actual := Option.some.inj ((ite_eq_left guards).symm.trans checked)
    have after : target.after rhs.domain entry = ctx.flow final.scan.facts := congrArg CheckResult.flow actual
    have permission : (callerAt ctx).Allows entry (s.state layout) :=
      ⟨trivial, fits.strings, s.effects.contains .reject, fits.allowed⟩
    obtain ⟨value, evaluated, contained⟩ := original.evaluated readers.readers start bounded compatible within
      (env.functions.bodies_declarations reference s.shared.globals)
      (fun _ _ hit _ => (ExpressionFunctions.Prefix.ready prefixValid).sound fits.globals hit _) permission
    have write := Target.checkedWrite_agrees (state := s.state layout) targetOK contained
    have updated := sharedTarget_fits frame valid fits.globals fits.declared fits.allowed.2 targetOK contained
    have finalFit : (s.write layout target value).Fits ctx layout schema (target.after rhs.domain entry) :=
      ⟨updated.1, updated.2.1, fits.strings,
        ⟨by simpa only [Target.after_path, Runtime.write, entry] using fits.allowed.1, updated.2.2⟩, fits.effects⟩
    refine ⟨checks, s.write layout target value, checked, discharged, ?_, after ▸ finalFit⟩
    change (Statement.assignment target rhs).run ctx env layout s = some _
    simp [Statement.run, evaluated, write]
  | @arrayAssignment r present selected original arrays advanced progress =>
    let entry := ctx.flow before.scan.facts
    obtain ⟨indexSource, valueSource, checks, accepted, safeChecks⟩ :=
      original.checked readers.readers arrays readers.body
    have permission : (callerAt ctx).Allows entry (s.state layout) :=
      ⟨trivial, fits.strings, s.effects.contains .reject, fits.allowed⟩
    obtain ⟨index, value, inside, evaluated, contained⟩ := r.payload.evaluated indexSource valueSource accepted
      (env.functions.bodies_declarations reference s.shared.globals)
      (fun _ _ hit _ => (ExpressionFunctions.Prefix.ready prefixValid).sound fits.globals hit _) permission
    have storage := r.payload.sourceStorage (facts := before.scan.facts) arrays original.member original.mutable readers.body
    obtain ⟨targetOK, unchanged⟩ := r.payload.targetChecked storage.1 inside storage.2
    have write := Target.checkedWrite_agrees (state := s.state layout) targetOK contained
    have updated := sharedTarget_fits frame valid fits.globals fits.declared fits.allowed.2 targetOK contained
    have finalFit : (s.write layout (r.payload.target index) value).Fits ctx layout schema entry := by
      dsimp only [entry]
      rw [← unchanged]
      exact ⟨updated.1, updated.2.1, fits.strings,
        ⟨by simpa only [Target.after_path, Runtime.write, entry] using fits.allowed.1, updated.2.2⟩, fits.effects⟩
    refine ⟨checks, s.write layout (r.payload.target index) value, ?_, safeChecks, ?_, ?_⟩
    · simp only [Statement.check, accepted, Option.map_some, r.finishFacts progress]
    · simp [Statement.run, evaluated, write]
    · simpa only [r.finishFacts progress] using finalFit
  | @textAssignment payload after original ready =>
    have permission : (callerAt ctx).Allows (ctx.flow before.scan.facts) (s.state layout) :=
      ⟨trivial, fits.strings, s.effects.contains .reject, fits.allowed⟩
    obtain ⟨bytes, evaluated, stored⟩ := original.evaluated ready
      (env.functions.bodies_declarations reference s.shared.globals)
      (fun _ _ hit _ => (ExpressionFunctions.Prefix.ready prefixValid).sound fits.globals hit _) permission
    refine ⟨checks, s.writeText payload.target bytes, checked, discharged, ?_, ?_⟩
    · simp only [Statement.run, evaluated, Option.map_some]
    · rw [original.fields.2.2.2.1]
      exact ⟨fits.globals, fits.declared, stored, fits.allowed, fits.effects⟩
  | @output payload after original names compatible within =>
    obtain ⟨⟨checks, accepted, safeChecks⟩, sameFacts, _⟩ := original.checked
    obtain ⟨start, bounded, operand⟩ := original.operand
    have permission : (callerAt ctx).Allows (ctx.flow before.scan.facts) (s.state layout) :=
      ⟨trivial, fits.strings, s.effects.contains .reject, fits.allowed⟩
    have integers :
        ((reachedSource file ctx catalog ⟨0, 0⟩ (fun f => ctx.flow f) (env.functions.bodies reference) lengths).integer
          .allElements before.scan.facts).Original (callerAt ctx) ExpressionActual.integer :=
      readers.readers.integer .allElements before.scan.facts compatible within
    have path : (ctx.flow before.scan.facts).path.Bounded := by
      simpa only [ParseContext.flow_path] using within
    obtain ⟨bytes, emitted, validEffect, _⟩ := payload.emits start bounded operand integers names
      (env.functions.bodies_declarations reference s.shared.globals)
      (fun _ _ hit _ => (ExpressionFunctions.Prefix.ready prefixValid).sound fits.globals hit _) path permission accepted
    have unchangedReject : (s.effects ++ [payload.op.effect bytes]).contains .reject = s.effects.contains .reject := by
      cases payload.op <;> simp [OutputStatement.Op.effect]
    have finalFit : (s.emit (payload.op.effect bytes)).Fits ctx layout schema (ctx.flow before.scan.facts) := by
      refine ⟨fits.globals, fits.declared, fits.strings, ?_, ?_⟩
      · change (ctx.flow before.scan.facts).Allows s.inputValid s.input.length
          ((s.effects ++ [payload.op.effect bytes]).contains .reject) (s.shared.view layout).integers
        rw [unchangedReject]
        exact fits.allowed
      · intro effect member
        rcases List.mem_append.mp member with old | added
        · exact fits.effects effect old
        · exact List.mem_singleton.mp added ▸ validEffect
    refine ⟨checks, s.emit (payload.op.effect bytes), ?_, safeChecks, ?_, ?_⟩
    · simp only [Statement.check, accepted, Option.map_some, sameFacts]
    · simp only [Statement.run, emitted, Option.map_some]
    · simpa only [sameFacts] using finalFit

/-- A source-selected body inside a pure routine cannot emit an observable
operation. Its caller receives the original effect trace on return. -/
theorem StepAt.pure_effects {file ctx catalog static lengths before item after}
    (source : StepAt file ctx catalog static lengths before item after) (pure : ctx.pure = true)
    (closed : ctx.hasArguments = false) (disabled : ctx.procedureEffects = false)
    {env layout state out} (ran : item.run ctx env layout state = some out) : out.effects = state.effects := by
  cases source with
  | null => cases ran; rfl
  | reject original =>
    have enabled := original.argumentEffectsAllowed
    simp [ParseContext.argumentEffectsAllowed, closed, disabled] at enabled
  | assignment =>
    obtain ⟨v, _, tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, _, done⟩ := Option.bind_eq_some_iff.mp tail
    cases done
    rfl
  | arrayAssignment =>
    obtain ⟨pair, _, tail⟩ := Option.bind_eq_some_iff.mp ran
    rcases pair with ⟨target, value⟩
    obtain ⟨_, _, done⟩ := Option.bind_eq_some_iff.mp tail
    cases done
    rfl
  | textAssignment =>
    obtain ⟨_, _, done⟩ := Option.map_eq_some_iff.mp ran
    cases done
    rfl
  | output original _ _ _ =>
    have enabled := original.outputAllowed
    simp [ParseContext.outputAllowed, pure, disabled] at enabled

theorem SourceAt.pure_effects {file ctx catalog static lengths before block after}
    (source : SourceAt file ctx catalog static lengths before block after) (pure : ctx.pure = true)
    (closed : ctx.hasArguments = false) (disabled : ctx.procedureEffects = false)
    {env layout state out} (ran : Block.run ctx env layout state block = some out) : out.effects = state.effects := by
  induction source generalizing state out with
  | nil => cases ran; rfl
  | cons head _ ih =>
    obtain ⟨middle, first, rest⟩ := Option.bind_eq_some_iff.mp ran
    exact (ih rest).trans (head.pure_effects pure closed disabled first)

/-- The final scan is the one reached by the complete source trace. Each
statement checks at its own incoming flow and runs at its reached store. -/
theorem SourceAt.checked_run {file ctx catalog lengths before block after}
    {env : Environment} {reference : Frame} {layout : FrameLayout} {schema : StateSchema}
    (source : SourceAt file ctx catalog (env.functions.bodies reference) lengths before block after)
    (readers : ReaderFacts file ctx catalog (env.functions.bodies reference) lengths)
    (prefixValid : env.functions.Valid schema) (valid : schema.Valid)
    (frame : layout.Context schema ctx.analysis) {s : Runtime}
    (fits : s.Fits ctx layout schema (ctx.flow before.scan.facts)) :
    ∃ checks out,
      Block.check ctx (env.functions.bodies reference) (ctx.flow before.scan.facts) block =
        some ⟨ctx.flow after.scan.facts, checks⟩ ∧
      Predicate.discharged checks = true ∧ Block.run ctx env layout s block = some out ∧
      out.Fits ctx layout schema (ctx.flow after.scan.facts) := by
  induction source generalizing s with
  | nil => exact ⟨[], s, rfl, rfl, rfl, fits⟩
  | cons head _ ih =>
    obtain ⟨first, middle, checked, safe, ran, next⟩ := head.checked_run readers prefixValid valid frame fits
    obtain ⟨rest, out, checkedRest, safeRest, ranRest, final⟩ := ih next
    refine ⟨first ++ rest, out, ?_, ?_, ?_, final⟩
    · simp [Block.check, checked, checkedRest]
    · rw [Predicate.discharged_append, safe, safeRest, Bool.and_self]
    · simp [Block.run, ran, ranRest]

end Silver.ScalarFunctions.Occurrence.Mixed.Statements
