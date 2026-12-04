module

public import Silver.ScalarBasicAssignmentStep
public import Silver.ScalarTextAssignmentOriginal
public import Silver.ScalarArrayAssignmentStep
public import Silver.ScalarProcedureCallNativeOriginal
public import Silver.ScalarOutputNativeStatement

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.BasicStatement
open Compose Predicate ApplicationPackages PackageBindings

structure Site (file : OriginalFile) where
  sources : ArrayWriteNative.Sources file
  ctx : Predicate.Native.Context
  catalog : Visibility.Catalog
  locals : ProcedureBindings.Metadata
  before : ApplicationScan

def Site.text {file} (s : Site file) : TextAssignment.Site file :=
  ⟨s.ctx.model, s.before, s.catalog, s.sources.bodies s.catalog, s.sources.lengths [] s.ctx.model⟩

def Site.procedure {file} (s : Site file) := ProcedureCallNative.siteAt file s.ctx s.catalog s.locals s.before

noncomputable def Site.attempt {file} (s : Site file) :=
  ProcedureCallNative.attempt s.procedure (ProcedureCallNative.originalRead s.sources)

noncomputable def Site.arms {file} (s : Site file) : BasicKind → Basic.Outcome
  | .null => .ordinary {s.before with scan := bodyToken file.prefixBytes s.before.scan (.word "null")}
  | .output => OutputStatement.arm .putLine file.prefixBytes s.ctx s.catalog
      (OutputStatement.ordinaryReader file s.text.static s.text.lengths) s.before
  | .put => OutputStatement.arm .put file.prefixBytes s.ctx s.catalog
      (OutputStatement.ordinaryReader file s.text.static s.text.lengths) s.before
  | .reject => .ordinary (Rejection.raw file.prefixBytes s.ctx.model s.before)
  | .arrayAssignment => .ordinary (ArrayWriteNative.integerRun
      (ArrayWriteNative.inputAt file s.ctx.model s.catalog s.before) s.sources.readers)
  | .booleanArrayAssignment => .ordinary (ArrayWriteNative.booleanRun
      (ArrayWriteNative.inputAt file s.ctx.model s.catalog s.before) s.sources.readers)
  | .assignment =>
    match s.attempt with
    | some early => .returned early
    | none => TextAssignment.Native.arm file.prefixBytes s.ctx s.before s.text.read
  | .scalarAssignment => .ordinary ((Assignments.Native.implementation .integer).execute
      (Assignments.Native.scalarReaders s.sources) s.ctx.model s.catalog s.before)
  | .booleanAssignment => .ordinary ((Assignments.Native.implementation .boolean).execute
      (Assignments.Native.scalarReaders s.sources) s.ctx.model s.catalog s.before)

noncomputable def Site.read {file} (s : Site file) : ApplicationScan :=
  Basic.dispatchBody s.ctx s.catalog (Assignments.Native.scalarReaders s.sources) s.before s.arms

inductive Original {file} (s : Site file) (after : ApplicationScan) : Prop
  | basic {item} : Statements.StepAt file s.ctx.model s.catalog s.text.static s.text.lengths s.before item after → Original s after
  | procedure {id payload} : ProcedureCall.Original s.sources s.procedure id payload after → Original s after

private theorem arms_congr {text : Source} (ctx : Predicate.Native.Context) (catalog : Visibility.Catalog)
    (scalar : Assignments.Native.Readers text) (before : ApplicationScan) (left right : BasicKind → Basic.Outcome)
    (same : left (Basic.kind text ctx.model before.scan) = right (Basic.kind text ctx.model before.scan)) :
    Basic.dispatchBody ctx catalog scalar before left = Basic.dispatchBody ctx catalog scalar before right := by
  unfold Basic.dispatchBody
  split
  · rfl
  simp only [Basic.selected_kind]
  generalize chosen : Basic.kind text ctx.model before.scan = kind at same ⊢
  cases kind <;> simp only [same]

attribute [local irreducible] ProcedureCallNative.attempt Assignments.Native.scalarReaders reachedSource

private theorem output {file} (s : Site file) (ready : s.text.Ready) (op : OutputStatement.Op)
    (present : s.before.scan.position ≠ 0) (chosen : Basic.kind file.prefixBytes s.ctx.model s.before.scan = op.kind)
    (accepted : s.read.scan.position ≠ 0) : Original s s.read := by
  let native := OutputStatement.dispatch file.prefixBytes s.ctx s.catalog (Assignments.Native.scalarReaders s.sources)
    (OutputStatement.ordinaryReader file s.text.static s.text.lengths) s.before s.arms
  have eqn : s.read = native := by
    apply arms_congr
    cases op <;> rw [chosen] <;> rfl
  rw [eqn] at accepted ⊢
  obtain ⟨v, source⟩ := OutputStatement.At.of_native (assignments := Assignments.Native.scalarReaders s.sources) (other := s.arms)
    op ready.context ready.compatible ready.path ready.start ready.bounded present chosen accepted
  exact .basic (.output source ready.context.names ready.compatible ready.path)

private theorem array {file} (s : Site file) (ready : s.text.Ready) (boolean : Bool)
    (flow : s.sources.model [] s.ctx.model = s.ctx.model.flow) (arrays : s.ctx.model.ArraysReady file.prefixBytes)
    (chosen : Basic.kind file.prefixBytes s.ctx.model s.before.scan = if boolean then .booleanArrayAssignment else .arrayAssignment)
    (accepted : s.read.scan.position ≠ 0) : Original s s.read := by
  let native := ArrayWriteNative.dispatch s.sources s.ctx s.catalog s.before (Assignments.Native.scalarReaders s.sources) s.arms
  have eqn : s.read = native := by
    apply arms_congr
    cases boolean <;> rw [chosen] <;> rfl
  rw [eqn] at accepted ⊢
  obtain ⟨_, _, step⟩ := ArrayWriteNative.original_step s.sources s.ctx (scalar := Assignments.Native.scalarReaders s.sources)
    (remaining := s.arms) boolean flow ready.start ready.bounded ready.compatible ready.path arrays chosen accepted
  exact .basic step

private theorem fallback {file} (s : Site file) (ready : s.text.Ready) (present : s.before.scan.position ≠ 0)
    (chosen : Basic.kind file.prefixBytes s.ctx.model s.before.scan = .assignment) (accepted : s.read.scan.position ≠ 0) :
    Original s s.read := by
  cases returned : s.attempt with
  | some out =>
    have eqn : s.read = out := by simp only [Site.read, Basic.dispatchBody, present, ↓reduceIte, Basic.selected_kind, chosen, Site.arms, returned]
    rw [eqn] at accepted ⊢
    obtain ⟨_, _, original⟩ := ProcedureCall.original_of_attempt s.sources (site := s.procedure) rfl chosen
      ready.start ready.bounded returned accepted
    exact .procedure original
  | none =>
    have eqn : s.read = TextAssignment.Native.finish file.prefixBytes s.before
        (TextAssignment.Native.arm file.prefixBytes s.ctx s.before s.text.read) := by
      simp only [Site.read, Basic.dispatchBody, present, ↓reduceIte, Basic.selected_kind, chosen, Site.arms, returned]
      cases TextAssignment.Native.arm file.prefixBytes s.ctx s.before s.text.read <;> rfl
    rw [eqn] at accepted ⊢
    obtain ⟨_, original⟩ := TextAssignment.of_arm s.ctx ready chosen accepted
    exact .basic (.textAssignment original ready)

/-- Every successful Basic_Body source dispatch produces one advancing basic
statement or the procedure call selected by its early return. -/
theorem of_success {file} (s : Site file) (ready : s.text.Ready)
    (flow : s.sources.model [] s.ctx.model = s.ctx.model.flow) (arrays : s.ctx.model.ArraysReady file.prefixBytes)
    (accepted : s.read.scan.position ≠ 0) : Original s s.read := by
  have present : s.before.scan.position ≠ 0 := by
    intro zero
    apply accepted
    simp only [Site.read, Basic.dispatchBody, zero, ↓reduceIte]
    rfl
  cases chosen : Basic.kind file.prefixBytes s.ctx.model s.before.scan with
  | null =>
    let raw := {s.before with scan := bodyToken file.prefixBytes s.before.scan (.word "null")}
    have eqn : s.read = Basic.finish file.prefixBytes s.before raw := by
      simp only [Site.read, Basic.dispatchBody, present, ↓reduceIte, Basic.selected_kind, chosen, Site.arms, raw]
    rw [eqn] at accepted ⊢
    unfold Basic.finish at accepted ⊢
    dsimp only at accepted ⊢
    split at accepted
    · exact False.elim (accepted rfl)
    rename_i advance
    rw [ite_eq_right advance]
    exact .basic (.null present chosen (Nat.lt_of_not_ge advance))
  | output => exact output s ready .putLine present chosen accepted
  | put => exact output s ready .put present chosen accepted
  | reject =>
    let native := Basic.dispatchBody s.ctx s.catalog (Assignments.Native.scalarReaders s.sources) s.before
      (Rejection.arms file.prefixBytes s.ctx.model s.before s.arms)
    have eqn : s.read = native := by apply arms_congr; rw [chosen]; rfl
    rw [eqn] at accepted ⊢
    exact .basic (.reject (Rejection.of_dispatch (other := s.arms) present chosen accepted))
  | scalarAssignment =>
    obtain ⟨_, step⟩ := Assignments.Native.step_of_dispatch s.sources s.ctx s.catalog s.before .integer s.arms
      ready.start ready.bounded ready.compatible ready.path present chosen accepted
    exact .basic step
  | booleanAssignment =>
    obtain ⟨_, step⟩ := Assignments.Native.step_of_dispatch s.sources s.ctx s.catalog s.before .boolean s.arms
      ready.start ready.bounded ready.compatible ready.path present chosen accepted
    exact .basic step
  | arrayAssignment => exact array s ready false flow arrays chosen accepted
  | booleanArrayAssignment => exact array s ready true flow arrays chosen accepted
  | assignment => exact fallback s ready present chosen accepted

end Silver.ScalarFunctions.Occurrence.Mixed.BasicStatement
