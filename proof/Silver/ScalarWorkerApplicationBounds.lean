module

public import Silver.ScalarWorkerApplicationScanner
public import Silver.ProtectedApplicationBasicBounds

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative.Reached ControlNative
open ApplicationPackages ApplicationPackageBodies

attribute [local irreducible] ProcedureCallNative.run

private theorem finish_bound (text : Source) (input raw : ApplicationScan) :
    (Basic.finish text input raw).scan.position ≤ text.length + 1 := by
  unfold Basic.finish
  dsimp only
  split
  · exact Nat.zero_le _
  · exact fixedAfter_result_bound _ _ ";" false (by decide)

private def ReturnsBounded (text : Source) : Basic.Outcome → Prop
  | .ordinary _ => True
  | .returned result => result.scan.position ≤ text.length + 1

private theorem outcome_bound (text : Source) (input : ApplicationScan) (outcome : Basic.Outcome)
    (bounded : ReturnsBounded text outcome) :
    (match outcome with
      | .ordinary raw => Basic.finish text input raw
      | .returned raw => raw).scan.position ≤ text.length + 1 := by
  cases outcome with
  | ordinary => exact finish_bound _ _ _
  | returned => exact bounded

private theorem text_returns (text : Source) (ctx : Predicate.Native.Context) (before : ApplicationScan)
    (read : TextAssignment.Native.Readers) : ReturnsBounded text (TextAssignment.Native.arm text ctx before read) := by
  unfold TextAssignment.Native.arm
  split
  · exact Nat.zero_le _
  dsimp only
  split
  · exact Nat.zero_le _
  cases TextAssignment.Native.branch text _ _ <;>
    simp only [TextAssignment.Native.Branch.run, TextAssignment.Native.charArm] <;>
    split <;> first | exact Nat.zero_le _ | trivial

private theorem procedure_returns (site : ProcedureCallNative.Site) (read : ProcedureCallNative.ReadInput)
    {result : ApplicationScan} (found : ProcedureCallNative.attempt site read = some result) :
    result.scan.position ≤ site.text.bytes.length + 1 := by
  unfold ProcedureCallNative.attempt at found
  split at found
  · obtain ⟨⟨id, after⟩, _, same⟩ := Option.map_eq_some_iff.mp found
    cases same
    exact finish_bound _ _ _
  · contradiction

private theorem arms_bound {file} (w : PhysicalWorkers) (site : BasicStatement.Site file) (kind : BasicKind) :
    ReturnsBounded file.prefixBytes (basicArms w site kind) := by
  cases kind with
  | null | reject | arrayAssignment | booleanArrayAssignment | scalarAssignment | booleanAssignment => trivial
  | output | put =>
    simp only [basicArms, OutputStatement.arm_eq]
    split
    · exact Nat.zero_le _
    · trivial
  | assignment =>
    unfold basicArms
    cases found : ProcedureCallNative.attempt site.procedure (procedure w file site.ctx) with
    | none => exact text_returns _ _ _ _
    | some result => exact procedure_returns site.procedure _ found

/-- Basic_Body returns through its terminating token or a rejecting branch.
The bound holds even for arbitrary physical callback results. -/
theorem basicRead_bound {file} (w : PhysicalWorkers) (site : BasicStatement.Site file) :
    (basicRead w site).scan.position ≤ file.prefixBytes.length + 1 := by
  unfold basicRead Basic.dispatchBody
  split
  · exact Nat.zero_le _
  · generalize selected : Basic.dispatch.select file.prefixBytes site.ctx.model site.before.scan = kind
    cases kind <;> first
      | exact finish_bound _ _ _
      | exact outcome_bound _ _ _ (arms_bound w site _)

theorem applicationBasicRead_bound {file} (w : PhysicalWorkers) (site : BasicStatement.Site file) :
    (applicationBasicRead w site).scan.position ≤ file.prefixBytes.length + 1 :=
  Packages.ProtectedObjects.ApplicationBasic.cursor_bound _ _ (basicRead_bound w site)

namespace ApplicationScanReader

private theorem close_bound (text : Source) (input : ApplicationScan) (word : String) :
    (Ordinary.close text input word).scan.position ≤ text.length + 1 :=
  fixedAfter_result_bound _ _ ";" false (by decide)

private theorem validate_bound (scope : Ordinary.Scope) (input result : ApplicationScan)
    (bounded : result.scan.position ≤ scope.text.length + 1) :
    (Application.validate scope input result).scan.position ≤ scope.text.length + 1 := by
  unfold Application.validate
  split
  · exact Nat.zero_le _
  · exact bounded

private theorem conditional_bound {file} (w : PhysicalWorkers) (p : Ordinary.OriginalBody file) (child scope before) :
    (conditional w p child scope before).scan.position ≤ scope.text.length + 1 := by
  unfold conditional
  dsimp only
  split
  · unfold Application.closeIf
    dsimp only
    split
    · exact Nat.zero_le _
    · exact validate_bound _ _ _ (close_bound _ _ _)
  · exact Nat.zero_le _

private theorem loop_bound {file} (w : PhysicalWorkers) (p : Ordinary.OriginalBody file) (child scope before) :
    (loopStatement w (p.native scope) .application (p.loopSite scope before)
      (Application.loopCalls child scope)).scan.position ≤ file.prefixBytes.length + 1 := by
  unfold loopStatement
  split
  · exact Nat.zero_le _
  dsimp only
  split
  · exact Nat.zero_le _
  split
  · exact Nat.zero_le _
  · exact close_bound _ _ _

/-- This is the complete physical statement domain: native callbacks can be
arbitrary. Source delimiters and rejecting branches bound every result. -/
theorem statement_bound {file} (w : PhysicalWorkers) (p : Ordinary.OriginalBody file) (child scope before)
    (text : scope.text = file.prefixBytes) :
    (statement w p child scope before).scan.position ≤ file.prefixBytes.length + 1 := by
  unfold statement
  cases Application.select scope before with
  | invalid => exact Nat.zero_le _
  | conditional => exact text ▸ conditional_bound w p child scope before
  | loop => exact loop_bound w p child scope before
  | basic => exact applicationBasicRead_bound w _

theorem read_statement_bound {file} (w : PhysicalWorkers) (p : Ordinary.OriginalBody file) (scope before)
    (text : scope.text = file.prefixBytes) :
    (read w p ⟨.statement, scope, before⟩).scan.position ≤ file.prefixBytes.length + 1 := by
  rw [read_eq]
  exact statement_bound w p _ scope before text

end ApplicationScanReader
end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
