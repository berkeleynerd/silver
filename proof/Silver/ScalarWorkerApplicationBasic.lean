module

public import Silver.ProtectedApplicationBasicOriginal
public import Silver.ProtectedGetterPhysical
public import Silver.ScalarWorkerBodyFrame

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ApplicationBasic
open Compose Predicate PackageBindings ApplicationPackages
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed

/-- Only the actual getter and resolved procedure operands matter. This
congruence covers all wrapper guards, rejecting branches and fallback results. -/
theorem evaluation_congr (left right : Calls) (f : Frame)
    (getterEq : f.rhs ≠ 0 → left.getter f.rhs f.kind = right.getter f.rhs f.kind)
    (procedureEq : ∀ id after,
      ProcedureCallNative.resolver.eval f.text f.ctx f.catalog f.procedures f.input.scan.position = some (id, after) →
      left.procedure id after = right.procedure id after)
    (basicEq : left.basic = right.basic) (validEq : left.validBody = right.validBody) :
    implementation.eval left f = implementation.eval right f := by
  unfold Body.eval Body.attempt
  by_cases enabled : f.enabled = true
  · rw [ite_eq_left enabled, ite_eq_left enabled]
    by_cases assignment : f.rhs ≠ 0
    · rw [ite_eq_left assignment, ite_eq_left assignment, getterEq assignment]
      simp only [Getter.eval, validEq, Fallback.eval, basicEq, implementation]
      rfl
    · rw [ite_eq_right assignment, ite_eq_right assignment]
      cases found : ProcedureCallNative.resolver.eval f.text f.ctx f.catalog f.procedures f.input.scan.position with
      | none => simp only [Option.bind_none, Fallback.eval, basicEq, implementation]
      | some head =>
        obtain ⟨id, after⟩ := head
        simp only [Option.bind_some, Procedure.eval, Procedure.updated, procedure, List.foldl_cons,
          List.foldl_nil, ProcedureField.update, procedureEq id after found, Fallback.eval, basicEq, implementation]
        rfl
  · rw [ite_eq_right enabled, ite_eq_right enabled]
    simp only [Fallback.eval, basicEq]

end Silver.Packages.ProtectedObjects.ApplicationBasic

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached
open ApplicationPackages

/-- Bind every Application_Basic call to the native worker operands. The
getter selects the protected outer head and reads its actuals with the ordinary
policy and empty array values. Procedure traversal and fallback use the same
physical callbacks as Basic_Body. No semantic reader enters this value. -/
def applicationBasicCalls {file} (w : PhysicalWorkers) (site : BasicStatement.Site file) :
    Packages.ProtectedObjects.ApplicationBasic.Calls where
  getter := fun position kind =>
    UserCall.implementation.eval file site.ctx.model site.catalog NativeInput.ordinary.mask
      NativeInput.ordinary.watch position kind
      (fun formal p => procedure w file site.ctx site.ctx.model p site.before.scan.facts
        site.catalog formal NativeInput.ordinary []) true
  procedure := fun id after =>
    ProcedureCallNative.run ⟨site.procedure, id, after⟩ (procedure w file site.ctx)
  basic := basicRead w site
  validBody := ApplicationPackageCalls.bodyValidCheck file.prefixBytes site.ctx.model

def applicationBasicRead {file} (w : PhysicalWorkers) (site : BasicStatement.Site file) : ApplicationScan :=
  Packages.ProtectedObjects.ApplicationBasic.implementation.eval (applicationBasicCalls w site)
    (Packages.ProtectedObjects.ApplicationBasic.frame site)

attribute [local irreducible] NativeInput.callsAt reachedSource ProcedureCallNative.run

theorem application_getter {file} (site : BasicStatement.Site file) (lib : PhysicalLibrary)
    (model : site.sources.model [] site.ctx.model = site.ctx.model.flow)
    (calls : (statementFrame site NativeInput.ordinary).Agreement lib)
    (position kind) (first : file.first ≤ position) (bounded : position ≤ file.prefixBytes.length + 1) :
    (applicationBasicCalls lib.toPhysicalWorkers site).getter position kind =
      (Packages.ProtectedObjects.ApplicationBasic.originalCalls site).getter position kind := by
  apply Packages.ProtectedObjects.Getter.input_suffix site.ctx.model site.catalog NativeInput.ordinary.mask
    NativeInput.ordinary.watch (Packages.ProtectedObjects.ApplicationBasic.inputs site) kind
  · intro formal q bound
    exact NativeInput.reached_projection bound
  · intro formal q later bound
    change _ = NativeInput.implementation.eval
      (NativeInput.callsAt file site.ctx.model site.catalog NativeInput.ordinary site.before.scan.facts
        (site.sources.model [] site.ctx.model) (site.sources.bodies site.catalog) (site.sources.lengths [] site.ctx.model)) formal q
    rw [model]
    exact (calls.atPosition (Or.inr ⟨Nat.le_trans first (Nat.le_of_lt later), bound⟩)).2.2 formal
  · exact bounded

/-- Full physical/original agreement at a legal native invocation, including
the getter and acquisition branches. This has no disabled-branch premise. -/
theorem application_basic {file} (site : BasicStatement.Site file) (lib : PhysicalLibrary)
    (model : site.sources.model [] site.ctx.model = site.ctx.model.flow)
    (first : file.first ≤ site.before.scan.position) (bounded : site.before.scan.position ≤ file.prefixBytes.length + 1)
    (calls : Procedure.Calls lib site) (subscript : (statementFrame site indexPolicy).Agreement lib) :
    applicationBasicRead lib.toPhysicalWorkers site = Packages.ProtectedObjects.ApplicationBasic.read site := by
  apply Packages.ProtectedObjects.ApplicationBasic.evaluation_congr
  · intro present
    have reached : Position file (Packages.ProtectedObjects.ApplicationBasic.frame site).rhs :=
      (Position.afterName (Or.inr ⟨first, bounded⟩)).token ":=" false (by decide)
    obtain absent | ⟨started, limit⟩ := reached
    · exact False.elim (present absent)
    · exact application_getter site lib model calls.ordinary _ _ started limit
  · intro id after resolved
    have extent := ProcedureCallNative.resolve_post bounded resolved
    exact Procedure.run_equal lib site model calls id after
      (Nat.le_trans first (Nat.le_of_lt extent.1)) extent.2.1
  · exact basic_statement site lib model first bounded calls subscript
  · rfl

theorem application_basic_from_frame {file} (site : BasicStatement.Site file) {lib : PhysicalLibrary}
    (frame : BodyWorkerFrame lib.toPhysicalWorkers file site.ctx site.catalog (site.sources.bodies site.catalog) site.before.scan.facts)
    (model : site.sources.model [] site.ctx.model = site.ctx.model.flow)
    (grammar : site.sources.lengths [] site.ctx.model = initializerLengths file.prefixBytes site.ctx.model)
    (first : file.first ≤ site.before.scan.position) (bounded : site.before.scan.position ≤ file.prefixBytes.length + 1) :
    applicationBasicRead lib.toPhysicalWorkers site = Packages.ProtectedObjects.ApplicationBasic.read site := by
  have original := statement_frame site frame grammar first bounded NativeInput.ordinary (Or.inl ⟨rfl, rfl⟩) trivial
  have calls : Procedure.Calls lib site := by
    refine ⟨original, fun p f => ?_⟩
    exact statement_frame site frame grammar first bounded _ (Or.inl ⟨rfl, rfl⟩)
      (ProcedureCallNative.payload_watch_typed (c := site.ctx) rfl original.valid.1 original.valid.2.1
        (ProcedureCallNative.originalRead site.sources) p f)
  exact application_basic site lib model first bounded calls (statement_frame site frame grammar first bounded
    indexPolicy (Or.inl ⟨rfl, rfl⟩) trivial)

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
