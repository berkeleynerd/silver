module

public import Silver.ScalarBasicStatementOriginal

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Predicate ApplicationPackages PackageBindings

namespace ProcedureCallNative

private theorem RowsAt.allowCalls {s read id after first last before order entries parsed}
    (source : RowsAt s read id after first last before order entries parsed) :
    parsed.result.allowProcedureCalls = before.result.allowProcedureCalls := by
  induction source with
  | done => rfl
  | next _ _ ih => simpa only [Frame.install] using ih

private theorem guards_allow {s : Site} {read id after slots rows initial order final}
    (accepted : s.checkRows read id after slots rows initial order = some final) :
    final.allowProcedureCalls = initial.allowProcedureCalls := by
  induction order generalizing initial with
  | nil => cases Option.some.inj accepted; rfl
  | cons i tail ih =>
    obtain ⟨mid, one, later⟩ := Option.bind_eq_some_iff.mp accepted
    rw [ih later]
    unfold Site.checkRow at one
    dsimp only at one
    repeat' (first | contradiction | split at one)
    all_goals cases Option.some.inj one; rfl

private theorem reset_allow (s : Site) (bits : StateSet) (indices : List Nat) (initial : ApplicationScan) :
    (indices.foldl (s.resetState bits) initial).allowProcedureCalls = initial.allowProcedureCalls := by
  induction indices generalizing initial with
  | nil => rfl
  | cons i more ih =>
    rw [List.foldl_cons, ih]
    unfold Site.resetState
    dsimp only
    split
    · split <;> rfl
    · rfl

private theorem Invocation.finish_allow (c : Invocation) (parsed : Frame) (checked : ApplicationScan) :
    (c.finish parsed checked).allowProcedureCalls = checked.allowProcedureCalls := by
  unfold Invocation.finish
  dsimp only
  cases c.id with
  | localProcedure => rfl
  | libraryProcedure i =>
    exact reset_allow c.site parsed.writes (List.range' 1 c.site.catalog.library.states.length) _

theorem CallAt.allowCalls {c read start parsed entries checked result}
    (source : CallAt c read start parsed entries checked result) : result.allowProcedureCalls = c.site.before.allowProcedureCalls := by
  have opening : start.result.allowProcedureCalls = c.site.before.allowProcedureCalls := by cases source.opening <;> rfl
  rw [source.finished]
  exact (c.finish_allow parsed checked).trans ((guards_allow source.guardFold).trans (source.traversal.allowCalls.trans opening))

end ProcedureCallNative

attribute [local irreducible] ProcedureCallNative.run ProcedureCallNative.originalRead

theorem ProcedureCall.Original.successor {file} {sources : ProcedureCallNative.Sources file}
    {site id payload after} (original : ProcedureCall.Original sources site id payload after) :
    after.allowProcedureCalls = site.before.allowProcedureCalls ∧ site.before.scan.position < after.scan.position := by
  cases original with
  | @statement c result trace =>
    refine ⟨?_, trace.advances⟩
    rw [trace.semicolon]
    change (ProcedureCallNative.run c (ProcedureCallNative.originalRead sources)).allowProcedureCalls = _
    exact trace.call.allowCalls

namespace BasicStatement

private theorem finish_allow {text : Source} {before raw : ApplicationScan}
    (same : raw.allowProcedureCalls = before.allowProcedureCalls) :
    (Basic.finish text before raw).allowProcedureCalls = before.allowProcedureCalls := by
  unfold Basic.finish
  dsimp only
  split
  · rfl
  · exact same

private theorem finish_advances {text : Source} {before raw : ApplicationScan}
    (advanced : before.scan.position < (bodyToken text raw.scan (.symbol ";")).position) :
    before.scan.position < (Basic.finish text before raw).scan.position := by
  rw [Basic.finish, ite_eq_right (Nat.not_le.mpr advanced)]
  exact advanced

private theorem basic_fields {file ctx catalog static lengths before item after}
    (step : Statements.StepAt file ctx catalog static lengths before item after) :
    after.allowProcedureCalls = before.allowProcedureCalls ∧ before.scan.position < after.scan.position := by
  cases step with
  | null _ _ advanced => exact ⟨rfl, advanced⟩
  | reject source =>
    rw [source.result]
    exact ⟨finish_allow rfl, finish_advances source.progress⟩
  | @assignment rhs _ _ _ _ _ _ _ _ progress =>
    have scan : (rhs.finish file.prefixBytes ctx catalog before).scan = rhs.scan file.prefixBytes ctx before.scan := by
      unfold Assignments.Rhs.finish
      dsimp only
      split <;> rfl
    have flag : (rhs.finish file.prefixBytes ctx catalog before).allowProcedureCalls = before.allowProcedureCalls := by
      unfold Assignments.Rhs.finish
      dsimp only
      split <;> simp only [invalidApplication, ApplicationScan.withReadEffect]
    exact ⟨finish_allow flag, finish_advances (by rw [scan]; exact progress)⟩
  | arrayAssignment _ _ _ _ _ progress =>
    exact ⟨finish_allow (by simp only [ArrayWrite.Reading.finish, ApplicationScan.withReadEffect]), finish_advances progress⟩
  | textAssignment original _ =>
    refine ⟨?_, original.fields.2.1⟩
    rw [original.fields.1]
    simp only [TextAssignment.Payload.updated, TextAssignment.Native.written, ApplicationScan.withReadEffect]
  | output original _ _ _ =>
    have advanced := original.checked.2.2.2.2.2.1
    refine ⟨?_, advanced⟩
    cases original with
    | step native _ _ _ _ _ _ =>
      unfold OutputStatement.finish
      split
      · rfl
      · exact finish_allow (by simp only [OutputStatement.updated, ApplicationScan.withReadEffect])

theorem Original.fields {file} {s : Site file} {after} (source : Original s after) :
    after.allowProcedureCalls = s.before.allowProcedureCalls ∧ s.before.scan.position < after.scan.position := by
  cases source with
  | basic step => exact basic_fields step
  | procedure call => exact call.successor

/-- Application_Basic keeps the outer call flag. The original Basic_Body
result already has that flag on every selected advancing path. -/
theorem Original.application {file} {s : Site file} {after} (source : Original s after)
    (body : Source → ParseContext → ApplicationScan → Visibility.Catalog → ProcedureBindings.Metadata → Bool → ApplicationScan)
    (selected : body file.prefixBytes s.ctx.model s.before s.catalog s.locals s.before.allowProcedureCalls = after) :
    Basic.ApplicationAction.basic.run body file.prefixBytes s.ctx.model s.before s.catalog s.locals = after := by
  simp only [Basic.ApplicationAction.run, selected]
  rw [← source.fields.1]

end BasicStatement
end Silver.ScalarFunctions.Occurrence.Mixed
