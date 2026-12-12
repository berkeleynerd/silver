module

public import Silver.ProtectedCompletionMetadata
public import Silver.ProtectedApplicationBasicOriginal

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Compose Predicate PackageBindings ApplicationPackages ScalarReadEffects
open Packages.ProtectedObjects.Completion (ScanWidth)

set_option maxRecDepth 4096

theorem invalid_scan_width (before : ApplicationScan) : ScanWidth (invalidApplication before) := by
  simp only [ScanWidth, invalidApplication, emptyStateSet, emptyRoutineSet, List.length_replicate, and_self]

theorem union_scan_width (before : ApplicationScan) (reads : ReadEffect) (width : ScanWidth before) :
    ScanWidth (before.withReadEffect (unionReads before.readEffect reads)) := by
  exact ⟨by simp [ApplicationScan.withReadEffect, unionReads, stateUnion], width.2.1,
    by simp [ApplicationScan.withReadEffect, unionReads, unionCallees]⟩

namespace Basic

theorem finish_width (text : Source) (before raw : ApplicationScan) (width : ScanWidth raw) :
    ScanWidth (finish text before raw) := by
  unfold finish
  dsimp only
  split
  · exact invalid_scan_width _
  · exact width

def Outcome.Width : Outcome → Prop
  | .ordinary result | .returned result => ScanWidth result

def Outcome.finished (text : Source) (before : ApplicationScan) : Outcome → ApplicationScan
  | .ordinary raw => finish text before raw
  | .returned raw => raw

theorem outcome_width (text : Source) (before : ApplicationScan) (result : Outcome) (width : result.Width) :
    ScanWidth (result.finished text before) := by
  cases result with
  | ordinary => exact finish_width _ _ _ width
  | returned => exact width

end Basic

namespace ProcedureCallNative

/-- Every successful call normalizes state masks and preserves the native
callee width; rejected calls clear all three tables. Actual values are arbitrary. -/
theorem run_width (c : Invocation) (read : ReadInput) (width : ScanWidth c.site.before) :
    ScanWidth (run c read) := by
  cases returned : callBody.eval c read with
  | none => rw [run, returned]; exact invalid_scan_width _
  | some result =>
    have positive : result.scan.position ≠ 0 := by
      unfold CallBody.eval at returned
      obtain ⟨start, _, traversed⟩ := Option.bind_eq_some_iff.mp returned
      obtain ⟨parsed, _, guarded⟩ := Option.bind_eq_some_iff.mp traversed
      obtain ⟨checked, _, finished⟩ := Option.bind_eq_some_iff.mp guarded
      dsimp only at finished
      split at finished
      · rename_i accepted
        cases Option.some.inj finished
        exact Nat.ne_of_gt (Nat.zero_lt_of_lt accepted.1)
      · contradiction
    have accepted : (run c read).scan.position ≠ 0 := by
      simpa only [run, returned, Option.getD_some] using positive
    obtain ⟨_, _, _, _, original⟩ := run_original accepted
    exact ⟨by rw [original.mask_equations.1]; simp [stateUnion],
      by rw [original.mask_equations.2]; simp [stateUnion], original.callee_width width.2.2⟩

theorem attempt_width (site : Site) (read : ReadInput) {result : ApplicationScan}
    (width : ScanWidth site.before) (returned : attempt site read = some result) : ScanWidth result := by
  unfold attempt at returned
  split at returned
  · obtain ⟨⟨id, after⟩, _, same⟩ := Option.map_eq_some_iff.mp returned
    cases same
    exact Basic.finish_width _ _ _ (run_width _ _ width)
  · contradiction

end ProcedureCallNative

namespace Assignments.Native

private theorem fields_width (kind : Kind) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (target : Nat) (value : Value) (before : ApplicationScan) (fields : List Field) (current : ApplicationScan)
    (width : ScanWidth current) :
    ScanWidth (fields.foldl (fun result field => field.update kind ctx catalog target value before result) current) := by
  induction fields generalizing current with
  | nil => exact width
  | cons field rest ih =>
    apply ih
    cases field with
    | position | assigned | bounds => exact width
    | reads => exact ⟨by simp [Field.update, ApplicationScan.withReadEffect, unionReads, stateUnion], width.2.1,
        by simp [Field.update, ApplicationScan.withReadEffect, unionReads, unionCallees]⟩
    | writes => exact ⟨width.1, by simp [Field.update, stateUnion], width.2.2⟩

theorem Body.apply_width (body : Body) (text : Source) (ctx : ParseContext)
    (catalog : Visibility.Catalog) (before : ApplicationScan) (value : Value) (width : ScanWidth before) :
    ScanWidth (body.apply text ctx catalog before value) := by
  unfold Body.apply
  dsimp only
  split
  · exact invalid_scan_width _
  · exact fields_width _ _ _ _ _ _ _ _ width

theorem execute_width {text : Source} (kind : Kind) (readers : Readers text)
    (ctx : ParseContext) (catalog : Visibility.Catalog) (before : ApplicationScan) (width : ScanWidth before) :
    ScanWidth ((implementation kind).execute readers ctx catalog before) := Body.apply_width _ _ _ _ _ _ width

end Assignments.Native

namespace ArrayWriteNative

theorem integer_width (input : Input) (readers : Readers input.text) (width : ScanWidth input.scan) :
    ScanWidth (integerRun input readers) := by
  rw [integer_equation]
  split
  · exact invalid_scan_width _
  split
  · exact invalid_scan_width _
  split
  · exact invalid_scan_width _
  · exact union_scan_width _ _ width

theorem boolean_width (input : Input) (readers : Readers input.text) (width : ScanWidth input.scan) :
    ScanWidth (booleanRun input readers) := by
  rw [boolean_equation]
  split
  · exact invalid_scan_width _
  · exact union_scan_width _ _ width

end ArrayWriteNative

namespace TextAssignment.Native

private theorem written_width (before : ApplicationScan) (target after : Nat) (a b : ReadEffect)
    (width : ScanWidth before) : ScanWidth (written before target after (unionReads a b)) := by
  exact ⟨by simp [written, ApplicationScan.withReadEffect, unionReads, stateUnion], width.2.1,
    by simp [written, ApplicationScan.withReadEffect, unionReads, unionCallees]⟩

private theorem branch_width (selected : Branch) (text : Source) (before : ApplicationScan)
    (row : Bindings.BindingInfo) (target : ScalarBodyNative.StringTargetResult) (readers : Readers)
    (width : ScanWidth before) : (selected.run text before row target readers).Width := by
  cases selected with
  | character =>
    simp only [Branch.run, charArm]
    split
    · exact invalid_scan_width _
    · exact written_width _ _ _ _ _ width
  | element =>
    simp only [Branch.run, charArm]
    split
    · exact invalid_scan_width _
    · exact written_width _ _ _ _ _ width
  | whole =>
    simp only [Branch.run]
    split
    · exact invalid_scan_width _
    · exact written_width _ _ _ _ _ width

theorem arm_width (text : Source) (ctx : Predicate.Native.Context) (before : ApplicationScan)
    (readers : Readers) (width : ScanWidth before) : (arm text ctx before readers).Width := by
  unfold arm
  split
  · exact invalid_scan_width _
  dsimp only
  split
  · exact invalid_scan_width _
  exact branch_width _ _ _ _ _ _ width

end TextAssignment.Native

namespace OutputStatement

theorem arm_width (op : Op) (text : Source) (ctx : Predicate.Native.Context) (catalog : Visibility.Catalog)
    (readers : Reader) (before : ApplicationScan) (width : ScanWidth before) :
    (arm op text ctx catalog readers before).Width := by
  rw [arm_eq]
  split
  · exact invalid_scan_width _
  · exact union_scan_width _ _ width

end OutputStatement

namespace Basic

theorem dispatch_width {text : Source} (ctx : Predicate.Native.Context) (catalog : Visibility.Catalog)
    (readers : Assignments.Native.Readers text) (before : ApplicationScan) (other : BasicKind → Outcome)
    (width : ScanWidth before) (arms : ∀ kind, (other kind).Width) :
    ScanWidth (dispatchBody ctx catalog readers before other) := by
  unfold dispatchBody
  split
  · exact invalid_scan_width _
  generalize selected : dispatch.select text ctx.model before.scan = kind
  cases kind <;> dsimp only <;> first
    | exact finish_width _ _ _ (Assignments.Native.execute_width _ _ _ _ _ width)
    | apply outcome_width text before; exact arms _

end Basic

namespace BasicStatement

private theorem arms_width {file} (site : Site file) (kind : BasicKind) (width : ScanWidth site.before) :
    (site.arms kind).Width := by
  cases kind with
  | null => exact width
  | reject => exact width
  | output => exact OutputStatement.arm_width .putLine _ _ _ _ _ width
  | put => exact OutputStatement.arm_width .put _ _ _ _ _ width
  | arrayAssignment => exact ArrayWriteNative.integer_width _ _ width
  | booleanArrayAssignment => exact ArrayWriteNative.boolean_width _ _ width
  | scalarAssignment | booleanAssignment => exact Assignments.Native.execute_width _ _ _ _ _ width
  | assignment =>
    unfold Site.arms
    cases returned : site.attempt with
    | none => exact TextAssignment.Native.arm_width _ _ _ _ width
    | some result => exact ProcedureCallNative.attempt_width site.procedure _ width returned

theorem Site.read_width {file} (site : Site file) (width : ScanWidth site.before) : ScanWidth site.read :=
  Basic.dispatch_width _ _ _ _ _ width (fun kind => arms_width site kind width)

end BasicStatement
end Silver.ScalarFunctions.Occurrence.Mixed

namespace Silver.Packages.ProtectedObjects.ApplicationBasic
open Compose Predicate PackageBindings ApplicationPackages ScalarReadEffects
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open Completion (ScanWidth)

private theorem called_width (calls : Calls) (f : Frame) (id : ProcedureCallNative.Identity) (after : Nat)
    (width : ScanWidth (calls.procedure id after)) : ScanWidth (called calls f id after) := width

/-- Width preservation covers getter, acquiring-procedure and fallback
branches, including every rejected result and either acquisition value. -/
theorem read_width {file : OriginalFile} (site : BasicStatement.Site file) (width : ScanWidth site.before) :
    ScanWidth (read site) := by
  have source := trace (originalCalls site) (frame site)
  change ScanWidth (implementation.eval (originalCalls site) (frame site))
  generalize implementation.eval (originalCalls site) (frame site) = result at source ⊢
  cases source with
  | fallback => exact site.read_width width
  | getter =>
    rw [getter_denotation]
    split
    · exact invalid_scan_width _
    split
    · exact invalid_scan_width _
    · simp [ScanWidth, assigned, unionReads, stateUnion, unionCallees]
  | procedure _ _ _ id after _ _ =>
    rw [procedure_denotation]
    split
    · exact invalid_scan_width _
    · apply called_width
      dsimp only [originalCalls]
      exact ProcedureCallNative.run_width ⟨site.procedure, id, after⟩
        (ProcedureCallNative.originalRead site.sources) width

end Silver.Packages.ProtectedObjects.ApplicationBasic
