module

public import Silver.ProtectedApplicationBasicMeaning
public import Silver.ProtectedGetterReading
public import Silver.ScalarBasicStatementOriginal
public import Silver.ScalarExpressionFunctionPackage
public import Silver.ProtectedBasicAcquisition

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ApplicationBasic
open Compose Predicate PackageBindings ApplicationPackages ScalarReadEffects ScalarAssociations
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarExpression.Native

def frame {file : OriginalFile} (site : BasicStatement.Site file) : Frame :=
  ⟨file.text, site.ctx.model, site.before, site.catalog, site.locals⟩

/-- The protected flag is selected only for the outer getter head. Every
actual uses the same ordinary policy, facts, empty array values and original
input reader as Procedure_Call. The fallback is the original Basic_Body. -/
noncomputable def originalCalls {file : OriginalFile} (site : BasicStatement.Site file) : Calls where
  getter := fun position kind =>
    UserCall.implementation.eval file site.ctx.model site.catalog NativeInput.ordinary.mask
      NativeInput.ordinary.watch position kind
      (fun formal p => ProcedureCallNative.originalRead site.sources site.ctx.model p site.before.scan.facts
        site.catalog formal NativeInput.ordinary []) true
  procedure := fun id after =>
    ProcedureCallNative.run ⟨site.procedure, id, after⟩ (ProcedureCallNative.originalRead site.sources)
  basic := site.read
  validBody := ApplicationPackageCalls.bodyValidCheck file.prefixBytes site.ctx.model

noncomputable def read {file : OriginalFile} (site : BasicStatement.Site file) : ApplicationScan :=
  implementation.eval (originalCalls site) (frame site)

noncomputable def inputs {file : OriginalFile} (site : BasicStatement.Site file) :
    InputGrammar file.prefixBytes ReadExpression :=
  let ctx := site.ctx.model
  let readers := reachedSource file ctx site.catalog NativeInput.ordinary.mask
    (site.sources.model [] ctx) (site.sources.bodies site.catalog) (site.sources.lengths [] ctx)
  reachedInputs file ctx NativeInput.ordinary.mask site.before.scan.facts
    (site.sources.model [] ctx) (site.sources.bodies site.catalog)
    (readers.integer .allElements site.before.scan.facts) (readers.condition .allElements)

theorem rhs_bounded {file : OriginalFile} (site : BasicStatement.Site file) :
    (frame site).rhs ≤ file.prefixBytes.length + 1 :=
  fixedAfter_result_bound file.prefixBytes _ ":=" false (by decide)

theorem original_getter_projection {file : OriginalFile} (site : BasicStatement.Site file) (position kind)
    (bounded : position ≤ file.prefixBytes.length + 1) :
    (originalCalls site).getter position kind =
      ((Getter.read file site.ctx.model site.catalog NativeInput.ordinary.mask (inputs site) position kind).map
        (UserCall.parsedCall file site.ctx.model site.catalog NativeInput.ordinary.watch position kind)).getD fullInvalid := by
  apply Getter.full_projection
  · intro formal p bound
    exact NativeInput.reached_projection bound
  · exact bounded

theorem original_getter {file : OriginalFile} (site : BasicStatement.Site file)
    (present : ((originalCalls site).getter (frame site).rhs (frame site).kind).after ≠ 0) :
    ∃ call,
      Getter.At file site.ctx.model site.catalog (inputs site) (frame site).rhs (frame site).kind call ∧
      (originalCalls site).getter (frame site).rhs (frame site).kind =
        UserCall.parsedCall file site.ctx.model site.catalog NativeInput.ordinary.watch
          (frame site).rhs (frame site).kind call := by
  have projection := original_getter_projection site (frame site).rhs (frame site).kind (rhs_bounded site)
  cases parsed : Getter.read file site.ctx.model site.catalog NativeInput.ordinary.mask (inputs site)
      (frame site).rhs (frame site).kind with
  | none =>
    rw [parsed] at projection
    exact False.elim (present (congrArg (fun value : FullResult => value.after) projection))
  | some call =>
    rw [parsed] at projection
    exact ⟨call, (Getter.read_iff (rhs_bounded site)).mp parsed, projection⟩

attribute [local irreducible] ProcedureCallNative.run ProcedureCallNative.originalRead

/-- Success of the acquiring procedure branch supplies its original resolved
head and complete formal traversal, not just a selected routine identifier. -/
theorem original_procedure {file : OriginalFile} (site : BasicStatement.Site file) (id after)
    (bound : site.before.scan.position ≤ file.prefixBytes.length + 1)
    (resolved : ProcedureCallNative.resolver.eval (frame site).text (frame site).ctx (frame site).catalog
      (frame site).procedures (frame site).input.scan.position = some (id, after))
    (accepted : (procedure.eval (originalCalls site) (frame site) id after).scan.position ≠ 0) :
    ProcedureCallNative.HeadAt file.text site.ctx.model site.catalog site.locals site.before.scan.position id after ∧
    ∃ start parsed entries checked,
      ProcedureCallNative.CallAt ⟨site.procedure, id, after⟩ (ProcedureCallNative.originalRead site.sources)
        start parsed entries checked ((originalCalls site).procedure id after) := by
  have result := procedure_success accepted
  have positive : ((originalCalls site).procedure id after).scan.position ≠ 0 := by
    have moved : (called (originalCalls site) (frame site) id after).scan.position ≠ 0 :=
      Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) result.1)
    exact fixedAfter_nonzero (text := file.prefixBytes)
      (position := ((originalCalls site).procedure id after).scan.position)
      (spelling := ";") (word := false) moved
  exact ⟨(ProcedureCallNative.resolve_iff bound).mp resolved, ProcedureCallNative.run_original positive⟩

/-- This is the complete original wrapper reading. Accepted getter branches
carry the original associations, acquiring procedures carry their native call
trace, and fallback paths retain their exact reason and Basic_Body result. -/
inductive Original {file : OriginalFile} (site : BasicStatement.Site file) : ApplicationScan → Prop
  | fallback (source : Fallthrough (originalCalls site) (frame site)) :
      Original site (copyBody site.before site.read)
  | getter (guard : (frame site).enabled = true) (assignment : (frame site).rhs ≠ 0)
      (target : (frame site).scalar ≠ 0 ∨ (frame site).flag ≠ 0)
      (call : WrittenCall ReadExpression)
      (source : Getter.At file site.ctx.model site.catalog (inputs site) (frame site).rhs (frame site).kind call)
      (value : (originalCalls site).getter (frame site).rhs (frame site).kind =
        UserCall.parsedCall file site.ctx.model site.catalog NativeInput.ordinary.watch
          (frame site).rhs (frame site).kind call)
      (targetValid : getter.rejected (frame site) ((originalCalls site).getter (frame site).rhs (frame site).kind) = false)
      (progress : site.before.scan.position <
        (assigned (frame site) ((originalCalls site).getter (frame site).rhs (frame site).kind)).scan.position)
      (valid : (originalCalls site).validBody
        (assigned (frame site) ((originalCalls site).getter (frame site).rhs (frame site).kind)).scan = true) :
      Original site (assigned (frame site) ((originalCalls site).getter (frame site).rhs (frame site).kind))
  | procedure (guard : (frame site).enabled = true) (assignment : (frame site).rhs = 0)
      (permission : site.before.allowProcedureCalls = true) (id : ProcedureCallNative.Identity) (after : Nat)
      (head : ProcedureCallNative.HeadAt file.text site.ctx.model site.catalog site.locals site.before.scan.position id after)
      (acquired : acquiring site.catalog id = true)
      (start parsed : ProcedureCallNative.Frame) (entries : List ProcedureCallNative.Written) (checked : ApplicationScan)
      (source : ProcedureCallNative.CallAt ⟨site.procedure, id, after⟩ (ProcedureCallNative.originalRead site.sources)
        start parsed entries checked ((originalCalls site).procedure id after))
      (progress : site.before.scan.position < (called (originalCalls site) (frame site) id after).scan.position) :
      Original site (called (originalCalls site) (frame site) id after)

attribute [local irreducible] Getter.eval Procedure.eval

theorem original {file : OriginalFile} (site : BasicStatement.Site file)
    (bound : site.before.scan.position ≤ file.prefixBytes.length + 1)
    (accepted : (read site).scan.position ≠ 0) : Original site (read site) := by
  have traced := trace (originalCalls site) (frame site)
  change (implementation.eval (originalCalls site) (frame site)).scan.position ≠ 0 at accepted
  change Original site (implementation.eval (originalCalls site) (frame site))
  generalize implementation.eval (originalCalls site) (frame site) = result at traced accepted ⊢
  cases traced with
  | fallback source => exact .fallback source
  | getter guard assignment target present =>
    obtain ⟨call, source, value⟩ := original_getter site present
    obtain ⟨targetValid, progress, valid, result⟩ := getter_success accepted
    rw [result]
    exact .getter guard assignment target call source value targetValid progress valid
  | procedure guard assignment permission id after resolved acquired =>
    obtain ⟨head, start, parsed, entries, checked, source⟩ := original_procedure site id after bound resolved accepted
    obtain ⟨progress, result⟩ := procedure_success accepted
    rw [result]
    exact .procedure guard assignment permission id after head acquired start parsed entries checked source progress

/-- Existing ordinary leaf semantics are used only after the wrapper has
actually reached Basic_Body. The full wrapper theorem above has no disabled-
branch premise. -/
theorem fallback_original {file : OriginalFile} (site : BasicStatement.Site file) (ready : site.text.Ready)
    (flow : site.sources.model [] site.ctx.model = site.ctx.model.flow)
    (arrays : site.ctx.model.ArraysReady file.prefixBytes)
    (source : Fallthrough (originalCalls site) (frame site)) (accepted : (read site).scan.position ≠ 0) :
    read site = copyBody site.before site.read ∧ BasicStatement.Original site site.read := by
  have same : read site = copyBody site.before site.read := (Trace.fallback source).evaluation
  refine ⟨same, BasicStatement.of_success site ready flow arrays ?_⟩
  simpa only [same, copyBody] using accepted

/-- A completed action's source-constructed catalogue disables the outer
branch. This specialization is derived from the header; callers do not supply
an arbitrary assertion that protected branches are absent. -/
theorem action_catalog (h : ExpressionFunctions.PackageHeader) (locked : h.inAction = true)
    (calls : Calls) (f : Frame) :
    implementation.eval calls {f with catalog := h.catalog} = copyBody f.input calls.basic := by
  have disabledGuard : ({f with catalog := h.catalog} : Frame).enabled = false := by
    simp only [Frame.enabled, ExpressionFunctions.PackageHeader.catalog, locked,
      Bool.not_true, Bool.false_and]
  exact disabled implementation calls {f with catalog := h.catalog} disabledGuard

/-- On an accepted ordinary leaf, assignment to Result.Scan agrees with its
existing representation for both outer fields. -/
theorem original_body_copy {file : OriginalFile} {site : BasicStatement.Site file} {result}
    (source : BasicStatement.Original site result) : copyBody site.before result = result := by
  simp only [copyBody]
  rw [← source.fields.1, ← source.acquisition]

/-- The current action catalogue and the existing original leaf supply the
specialization used by action-body composition. Acquisition preservation is
proved from the leaf, not assumed of an arbitrary fallback callback. -/
theorem action_original {file : OriginalFile} (site : BasicStatement.Site file)
    (h : ExpressionFunctions.PackageHeader) (locked : h.inAction = true)
    (catalog : site.catalog = h.catalog) (source : BasicStatement.Original site site.read) :
    read site = site.read := by
  have same : frame site = {frame site with catalog := h.catalog} := by
    rw [← catalog]
    rfl
  unfold read
  rw [same, action_catalog h locked]
  exact original_body_copy source

end Silver.Packages.ProtectedObjects.ApplicationBasic
