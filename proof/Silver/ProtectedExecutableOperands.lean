module

public import Silver.ProtectedApplicationBasicSource
public import Silver.ProtectedProcedureCallFacts
public import Silver.ScalarExecutableControlSites

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Getter
open Compose Predicate ScalarFunctions ScalarFunctions.Occurrence
open ScalarFunctions.Occurrence.Mixed

/-- The protected head owns the root occurrence and all flattened nested
occurrences. Each actual retains its original Boolean/text source sites. -/
theorem At.expressionSites {file ctx catalog g position kind call}
    (source : At file ctx catalog g position kind call)
    (bound : position ≤ file.prefixBytes.length + 1)
    (inputs : InputArguments (Executable.SourceArgument file.prefixBytes ctx) g) :
    Executable.ExpressionSites file ctx (call.materialize file position kind) := by
  have arguments (arg) (listed : arg ∈ call.args.written) := inputs
    (by have h := (source.associations bound).2.2; have item := h.2 arg listed; omega)
    (source.payloads arg listed)
  refine ⟨?_, ?_⟩
  · cases kind <;> trivial
  · intro e member
    rcases List.mem_cons.mp member with rfl | nested
    · intro arg included
      obtain ⟨written, found, rfl⟩ := List.mem_map.mp included
      exact (arguments written found).1
    · obtain ⟨written, listed, found⟩ := List.mem_flatMap.mp nested
      exact (arguments written listed).2 e found

end Silver.Packages.ProtectedObjects.Getter

namespace Silver.Packages.ProtectedObjects.ApplicationBasic
open Compose Predicate PackageBindings ApplicationPackages ScalarFunctions
open ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ProcedureCallNative Executable Initializers

/-- This syntax-only bridge uses the actual getter reader and physical
lengths; semantic acceptance is not a premise of decoding executable sites. -/
theorem getterExpressionSites {file : OriginalFile} {site : BasicStatement.Site file} {call}
    (source : Getter.At file site.ctx.model site.catalog (inputs site) (frame site).rhs (frame site).kind call)
    (lengths : site.sources.lengths [] site.ctx.model = initializerLengths file.prefixBytes site.ctx.model) :
    ExpressionSites file site.ctx.model (getterRhs site call).expression := by
  rw [getterRhs, Getter.assignmentRhs_expression]
  apply source.expressionSites (rhs_bounded site)
  intro formal position value bound original
  have read := ((inputs site).recognizes formal position value bound).mpr original
  change NativeInput.readAt file site.ctx.model site.catalog NativeInput.ordinary site.before.scan.facts
    (site.sources.model [] site.ctx.model) (site.sources.bodies site.catalog) (site.sources.lengths [] site.ctx.model)
    formal position = some value at read
  rw [lengths] at read
  exact nativeInputSites bound read

/-- The complete materialized getter table is readable in the current
runtime. The outer scalar call has no independent text operand. -/
theorem GetterReading.executableBounds {file site call}
    (read : GetterReading (file := file) site call) {reached store state}
    (sites : ExpressionSites file site.ctx.model (getterRhs site call).expression)
    (runtime : TextRuntime site.ctx.model (site.sources.bodies site.catalog) reached store state) :
    ExpressionBounds site.ctx.model (site.sources.bodies site.catalog) reached store state (getterRhs site call).expression := by
  rw [getterRhs, Getter.assignmentRhs_expression] at sites ⊢
  have range := rhs_range site read.start read.bound read.assignment
  have original := read.source.materialize_in_unit range.1 range.2 read.valid
    (fun _ _ _ later bound source =>
      (input_checked site read.context (Nat.le_trans range.1 (Nat.le_of_lt later)) bound source).1)
  refine ⟨?_, runtime.table (file := file) original.readable sites.headers⟩
  cases (frame site).kind <;> trivial

/-- Acquiring calls use the common payload decoder, preserving every
original argument site without an ordinary-statement selector. -/
theorem ProcedureReading.executableSites {file site layout id after trace}
    (_read : ProcedureReading (file := file) site layout id after trace)
    (lengths : site.sources.lengths [] site.ctx.model = initializerLengths file.prefixBytes site.ctx.model) :
    ProcedureSites file site.ctx.model (procedureStatement site id after trace) :=
  procedureSites lengths trace.payload_read

theorem ProcedureReading.executableBounds {file site layout id after trace}
    (read : ProcedureReading (file := file) site layout id after trace) {reached store state}
    (sites : ProcedureSites file site.ctx.model (procedureStatement site id after trace))
    (runtime : TextRuntime site.ctx.model (site.sources.bodies site.catalog) reached store state)
    (allowed : (callerAt site.ctx.model).Allows (site.ctx.model.flow site.before.scan.facts) state) :
    ProcedureBounds site.ctx.model (site.sources.bodies site.catalog) reached store state
      (procedureStatement site id after trace) := by
  obtain ⟨original, checked, _, _⟩ := read.facts
  refine ⟨?_, (procedureStatement site id after trace).payload.inputs_evaluated
    original checked runtime.declarations runtime.callees allowed⟩
  intro a member
  cases a with
  | inputOutput => trivial
  | expression start value =>
    obtain ⟨formal, accept⟩ := checkedInputMember (ProcedureCall.Payload.checked checked).1 _ member
    have bounded : start ≤ file.prefixBytes.length + 1 := by
      unfold procedureStatement at member
      rw [ProcedureCall.originalStatement_payload] at member
      exact trace.argumentBounded read.context member
    exact runtime.input (sites _ member bounded) (original _ member) accept allowed

end Silver.Packages.ProtectedObjects.ApplicationBasic
