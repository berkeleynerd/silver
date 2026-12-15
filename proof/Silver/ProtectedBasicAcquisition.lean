module

public import Silver.ScalarBasicStatementSuccessor

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Predicate ApplicationPackages PackageBindings

namespace ProcedureCallNative

private theorem RowsAt.acquisition {s read id after first last before order entries parsed}
    (source : RowsAt s read id after first last before order entries parsed) :
    parsed.result.acquiresProtected = before.result.acquiresProtected := by
  induction source with
  | done => rfl
  | next _ _ ih => simpa only [Frame.install] using ih

private theorem guards_acquisition {s : Site} {read id after slots rows initial order final}
    (accepted : s.checkRows read id after slots rows initial order = some final) :
    final.acquiresProtected = initial.acquiresProtected := by
  induction order generalizing initial with
  | nil => cases Option.some.inj accepted; rfl
  | cons i tail ih =>
    obtain ⟨mid, one, later⟩ := Option.bind_eq_some_iff.mp accepted
    rw [ih later]
    unfold Site.checkRow at one
    dsimp only at one
    repeat' (first | contradiction | split at one)
    all_goals cases Option.some.inj one; rfl

private theorem reset_acquisition (s : Site) (bits : StateSet) (indices : List Nat) (initial : ApplicationScan) :
    (indices.foldl (s.resetState bits) initial).acquiresProtected = initial.acquiresProtected := by
  induction indices generalizing initial with
  | nil => rfl
  | cons i more ih =>
    rw [List.foldl_cons, ih]
    unfold Site.resetState
    dsimp only
    split
    · split <;> rfl
    · rfl

private theorem Invocation.finish_acquisition (c : Invocation) (parsed : Frame) (checked : ApplicationScan) :
    (c.finish parsed checked).acquiresProtected = checked.acquiresProtected := by
  unfold Invocation.finish
  dsimp only
  cases c.id with
  | localProcedure => rfl
  | libraryProcedure i =>
    exact reset_acquisition c.site parsed.writes (List.range' 1 c.site.catalog.library.states.length) _

theorem CallAt.acquisition {c read start parsed entries checked result}
    (source : CallAt c read start parsed entries checked result) : result.acquiresProtected = c.site.before.acquiresProtected := by
  have opening : start.result.acquiresProtected = c.site.before.acquiresProtected := by cases source.opening <;> rfl
  rw [source.finished]
  exact (c.finish_acquisition parsed checked).trans ((guards_acquisition source.guardFold).trans (source.traversal.acquisition.trans opening))

end ProcedureCallNative

attribute [local irreducible] ProcedureCallNative.run ProcedureCallNative.originalRead

theorem ProcedureCall.Original.acquisition {file} {sources : ProcedureCallNative.Sources file}
    {site id payload after} (original : ProcedureCall.Original sources site id payload after) :
    after.acquiresProtected = site.before.acquiresProtected := by
  cases original with
  | @statement c result trace =>
    rw [trace.semicolon]
    change (ProcedureCallNative.run c (ProcedureCallNative.originalRead sources)).acquiresProtected = _
    exact trace.call.acquisition

namespace BasicStatement

private theorem finish_acquisition {text : Source} {before raw : ApplicationScan}
    (same : raw.acquiresProtected = before.acquiresProtected) :
    (Basic.finish text before raw).acquiresProtected = before.acquiresProtected := by
  unfold Basic.finish
  dsimp only
  split
  · rfl
  · exact same

private theorem basic_acquisition {file ctx catalog static lengths before item after}
    (step : Statements.StepAt file ctx catalog static lengths before item after) :
    after.acquiresProtected = before.acquiresProtected := by
  cases step with
  | null => rfl
  | reject source => rw [source.result]; exact finish_acquisition rfl
  | @assignment rhs _ _ _ _ _ _ _ _ _ =>
    apply finish_acquisition
    unfold Assignments.Rhs.finish
    dsimp only
    split <;> simp only [invalidApplication, ApplicationScan.withReadEffect]
  | arrayAssignment =>
    exact finish_acquisition (by simp only [ArrayWrite.Reading.finish, ApplicationScan.withReadEffect])
  | textAssignment original _ =>
    rw [original.fields.1]
    simp only [TextAssignment.Payload.updated, TextAssignment.Native.written, ApplicationScan.withReadEffect]
  | output original _ _ _ =>
    cases original with
    | step native _ _ _ _ _ _ =>
      unfold OutputStatement.finish
      split
      · rfl
      · exact finish_acquisition (by simp only [OutputStatement.updated, ApplicationScan.withReadEffect])

/-- Basic_Body never writes the enclosing Application_Scan acquisition field.
The projection is retained through ordinary procedure calls and failures. -/
theorem Original.acquisition {file} {site : Site file} {after} (source : Original site after) :
    after.acquiresProtected = site.before.acquiresProtected := by
  cases source with
  | basic step => exact basic_acquisition step
  | procedure call => exact call.acquisition

end BasicStatement
end Silver.ScalarFunctions.Occurrence.Mixed
