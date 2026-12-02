module

public import Silver.ScalarWorkerArrayStatements
public import Silver.ScalarWorkerProcedureRows
public import Silver.ScalarWorkerTextStatements

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached
open ApplicationPackages

/-- Basic_Body installs the actual scanner callbacks at the native context of
this invocation. Neither semantic body tables nor the parsed source reading
enter the value returned by any worker-backed arm. -/
def basicArms {file} (w : PhysicalWorkers) (s : BasicStatement.Site file) : BasicKind → Basic.Outcome
  | .null => .ordinary {s.before with scan := bodyToken file.prefixBytes s.before.scan (.word "null")}
  | .output => OutputStatement.arm .putLine file.prefixBytes s.ctx s.catalog (output w file.prefixBytes s.ctx) s.before
  | .put => OutputStatement.arm .put file.prefixBytes s.ctx s.catalog (output w file.prefixBytes s.ctx) s.before
  | .reject => .ordinary (Rejection.raw file.prefixBytes s.ctx.model s.before)
  | .arrayAssignment => .ordinary (ArrayWriteNative.integerRun (ArrayWriteNative.inputAt file s.ctx.model s.catalog s.before)
      (array w file.prefixBytes s.ctx))
  | .booleanArrayAssignment => .ordinary (ArrayWriteNative.booleanRun (ArrayWriteNative.inputAt file s.ctx.model s.catalog s.before)
      (array w file.prefixBytes s.ctx))
  | .assignment =>
    match ProcedureCallNative.attempt s.procedure (procedure w file s.ctx) with
    | some early => .returned early
    | none => TextAssignment.Native.arm file.prefixBytes s.ctx s.before
        (textReaders w file.prefixBytes s.ctx s.catalog s.before.scan.facts)
  | .scalarAssignment => .ordinary ((Assignments.Native.implementation .integer).execute
      (scalar w file.prefixBytes s.ctx) s.ctx.model s.catalog s.before)
  | .booleanAssignment => .ordinary ((Assignments.Native.implementation .boolean).execute
      (scalar w file.prefixBytes s.ctx) s.ctx.model s.catalog s.before)

def basicRead {file} (w : PhysicalWorkers) (s : BasicStatement.Site file) : ApplicationScan :=
  Basic.dispatchBody s.ctx s.catalog (scalar w file.prefixBytes s.ctx) s.before (basicArms w s)

attribute [local irreducible] Rejection.raw OutputStatement.arm TextAssignment.Native.arm ProcedureCallNative.attempt
  ArrayWriteNative.integerRun ArrayWriteNative.booleanRun Assignments.Native.Body.execute

theorem basic_statement {file} (s : BasicStatement.Site file) (lib : PhysicalLibrary)
    (model : s.sources.model [] s.ctx.model = s.ctx.model.flow) (first : file.first ≤ s.before.scan.position)
    (bounded : s.before.scan.position ≤ file.prefixBytes.length + 1)
    (calls : Procedure.Calls lib s) (subscript : (statementFrame s indexPolicy).Agreement lib) :
    basicRead lib.toPhysicalWorkers s = s.read := by
  have outputEq := output_statement s lib
  have scalarEq (k : Assignments.Native.Kind) := scalar_statement s lib k (Or.inr ⟨first, bounded⟩) calls.ordinary
  have arms : ∀ k, basicArms lib.toPhysicalWorkers s k = s.arms k := by
    intro k
    cases k with
    | null | reject => rfl
    | output => exact outputEq .putLine first bounded calls.ordinary
    | put => exact outputEq .put first bounded calls.ordinary
    | arrayAssignment => exact congrArg Basic.Outcome.ordinary (integer_array_statement s lib model (Or.inr ⟨first, bounded⟩)
        subscript calls.ordinary)
    | booleanArrayAssignment => exact congrArg Basic.Outcome.ordinary (boolean_array_statement s lib model first bounded
        subscript calls.ordinary)
    | scalarAssignment => exact congrArg Basic.Outcome.ordinary (scalarEq .integer)
    | booleanAssignment => exact congrArg Basic.Outcome.ordinary (scalarEq .boolean)
    | assignment =>
      simp only [basicArms, BasicStatement.Site.arms, Procedure.attempt_equal lib s model calls first bounded]
      cases s.attempt with
      | none => exact text_statement s lib first bounded calls.ordinary
      | some => rfl
  unfold basicRead BasicStatement.Site.read Basic.dispatchBody
  split
  · rfl
  · rw [Basic.selected_kind]
    generalize selected : basicKind file.prefixBytes s.ctx.model s.before.scan = k
    cases k <;> simp only [arms, scalarEq]

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
