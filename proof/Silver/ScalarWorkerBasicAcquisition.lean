module

public import Silver.ScalarWorkerBasicStatements
public import Silver.ProtectedBasicAcquisition

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Compose Predicate ApplicationPackages PackageBindings

set_option maxRecDepth 4096

namespace Basic

theorem finish_acquisition (text : Source) (before raw : ApplicationScan)
    (same : raw.acquiresProtected = before.acquiresProtected) :
    (finish text before raw).acquiresProtected = before.acquiresProtected := by
  unfold finish
  dsimp only
  split
  · rfl
  · exact same

def Outcome.PreservesAcquisition (before : ApplicationScan) : Outcome → Prop
  | .ordinary result | .returned result => result.acquiresProtected = before.acquiresProtected

theorem outcome_acquisition (text : Source) (before : ApplicationScan) (result : Outcome)
    (same : result.PreservesAcquisition before) :
    (match result with
      | .ordinary raw => finish text before raw
      | .returned raw => raw).acquiresProtected = before.acquiresProtected := by
  cases result with
  | ordinary => exact finish_acquisition _ _ _ same
  | returned => exact same

end Basic

namespace ProcedureCallNative

/-- Procedure_Call updates only its Body_Scan. Both a completed call and
every rejected argument, guard or return retain the enclosing acquisition. -/
theorem run_acquisition (c : Invocation) (read : ReadInput) :
    (run c read).acquiresProtected = c.site.before.acquiresProtected := by
  cases returned : callBody.eval c read with
  | none => rw [run, returned]; rfl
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
    exact original.acquisition

theorem attempt_acquisition (site : Site) (read : ReadInput) {result : ApplicationScan}
    (returned : attempt site read = some result) :
    result.acquiresProtected = site.before.acquiresProtected := by
  unfold attempt at returned
  split at returned
  · obtain ⟨⟨id, after⟩, _, same⟩ := Option.map_eq_some_iff.mp returned
    cases same
    exact Basic.finish_acquisition _ _ _ (run_acquisition _ _)
  · contradiction

end ProcedureCallNative

namespace Assignments.Native

private theorem fields_acquisition (kind : Kind) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (target : Nat) (value : Value) (before : ApplicationScan) (fields : List Field) (current : ApplicationScan) :
    (fields.foldl (fun result field => field.update kind ctx catalog target value before result) current).acquiresProtected =
      current.acquiresProtected := by
  induction fields generalizing current with
  | nil => rfl
  | cons field rest ih =>
    rw [List.foldl_cons, ih]
    cases field <;> rfl

theorem Body.apply_acquisition (body : Body) (text : Source) (ctx : ParseContext)
    (catalog : Visibility.Catalog) (before : ApplicationScan) (value : Value) :
    (body.apply text ctx catalog before value).acquiresProtected = before.acquiresProtected := by
  unfold Body.apply
  dsimp only
  split
  · rfl
  · exact fields_acquisition ..

theorem execute_acquisition {text : Source} (kind : Kind) (readers : Readers text)
    (ctx : ParseContext) (catalog : Visibility.Catalog) (before : ApplicationScan) :
    ((implementation kind).execute readers ctx catalog before).acquiresProtected = before.acquiresProtected :=
  Body.apply_acquisition ..

end Assignments.Native

namespace ArrayWriteNative

theorem integer_acquisition (input : Input) (readers : Readers input.text) :
    (integerRun input readers).acquiresProtected = input.scan.acquiresProtected := by
  rw [integer_equation]
  split
  · rfl
  split
  · rfl
  split <;> rfl

theorem boolean_acquisition (input : Input) (readers : Readers input.text) :
    (booleanRun input readers).acquiresProtected = input.scan.acquiresProtected := by
  rw [boolean_equation]
  split <;> rfl

end ArrayWriteNative

namespace TextAssignment.Native

private theorem branch_acquisition (selected : Branch) (text : Source) (before : ApplicationScan)
    (row : Bindings.BindingInfo) (target : ScalarBodyNative.StringTargetResult) (readers : Readers) :
    (selected.run text before row target readers).PreservesAcquisition before := by
  cases selected <;> simp only [Branch.run, charArm] <;> split <;> rfl

theorem arm_acquisition (text : Source) (ctx : Predicate.Native.Context) (before : ApplicationScan)
    (readers : Readers) : (arm text ctx before readers).PreservesAcquisition before := by
  unfold arm
  split
  · rfl
  dsimp only
  split
  · rfl
  exact branch_acquisition ..

end TextAssignment.Native

namespace OutputStatement

theorem arm_acquisition (op : Op) (text : Source) (ctx : Predicate.Native.Context) (catalog : Visibility.Catalog)
    (readers : Reader) (before : ApplicationScan) :
    (arm op text ctx catalog readers before).PreservesAcquisition before := by
  rw [arm_eq]
  split <;> rfl

end OutputStatement

namespace Basic

theorem dispatch_acquisition {text : Source} (ctx : Predicate.Native.Context) (catalog : Visibility.Catalog)
    (readers : Assignments.Native.Readers text) (before : ApplicationScan) (other : BasicKind → Outcome)
    (same : ∀ kind, (other kind).PreservesAcquisition before) :
    (dispatchBody ctx catalog readers before other).acquiresProtected = before.acquiresProtected := by
  unfold dispatchBody
  split
  · rfl
  generalize selected : dispatch.select text ctx.model before.scan = kind
  cases kind <;> first
    | exact finish_acquisition _ _ _ (Assignments.Native.execute_acquisition _ _ _ _ _)
    | exact outcome_acquisition _ _ _ (same _)

end Basic

namespace BasicStatement

private theorem arms_acquisition {file} (site : Site file) (kind : BasicKind) :
    (site.arms kind).PreservesAcquisition site.before := by
  cases kind with
  | null | reject => rfl
  | output => exact OutputStatement.arm_acquisition .putLine ..
  | put => exact OutputStatement.arm_acquisition .put ..
  | arrayAssignment => exact ArrayWriteNative.integer_acquisition ..
  | booleanArrayAssignment => exact ArrayWriteNative.boolean_acquisition ..
  | scalarAssignment | booleanAssignment => exact Assignments.Native.execute_acquisition ..
  | assignment =>
    unfold Site.arms
    cases returned : site.attempt with
    | none => exact TextAssignment.Native.arm_acquisition ..
    | some result => exact ProcedureCallNative.attempt_acquisition site.procedure _ returned

/-- The complete fallback preserves acquisition even when a primitive,
procedure, punctuation or progress check rejects. No success premise is used. -/
theorem Site.read_acquisition {file} (site : Site file) :
    site.read.acquiresProtected = site.before.acquiresProtected :=
  Basic.dispatch_acquisition _ _ _ _ _ (arms_acquisition site)

end BasicStatement
end Silver.ScalarFunctions.Occurrence.Mixed

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative.Reached

private theorem basicArms_acquisition {file} (workers : PhysicalWorkers) (site : BasicStatement.Site file) (kind : BasicKind) :
    (basicArms workers site kind).PreservesAcquisition site.before := by
  cases kind with
  | null | reject => rfl
  | output => exact OutputStatement.arm_acquisition .putLine ..
  | put => exact OutputStatement.arm_acquisition .put ..
  | arrayAssignment => exact ArrayWriteNative.integer_acquisition ..
  | booleanArrayAssignment => exact ArrayWriteNative.boolean_acquisition ..
  | scalarAssignment | booleanAssignment => exact Assignments.Native.execute_acquisition ..
  | assignment =>
    unfold basicArms
    cases returned : ProcedureCallNative.attempt site.procedure (procedure workers file site.ctx) with
    | none => exact TextAssignment.Native.arm_acquisition ..
    | some result => exact ProcedureCallNative.attempt_acquisition site.procedure _ returned

/-- Physical expression callbacks may return arbitrary values and effects;
none can write the enclosing Application_Scan acquisition field. -/
theorem basicRead_acquisition {file} (workers : PhysicalWorkers) (site : BasicStatement.Site file) :
    (basicRead workers site).acquiresProtected = site.before.acquiresProtected :=
  Basic.dispatch_acquisition _ _ _ _ _ (basicArms_acquisition workers site)

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
