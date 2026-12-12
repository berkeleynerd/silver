module

public import Silver.ScalarControlPackageEnding
public import Silver.ScalarControlPackageOutputFrame
public import Silver.ScalarInitializerPackageLocalExecution
public import Silver.ScalarCallOutputPrefixExecution

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Predicate Compose Packages PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageFrameLayout ApplicationPackageSourceEffects ApplicationPackageFormalStorage
open ExpressionFunctions ExpressionFunctions.PackageNative Initializers

/-- The same original Read_Function_Input implementation used for procedure
actuals. The catalogue at the call determines the declaration table. -/
noncomputable def outputInput (invocation : OriginalFile) (text : Source) (ctx : ParseContext)
    (p : Nat) (facts : ActiveFlow) (catalog : Visibility.Catalog) (formal : FunctionBindings.Formal)
    (policy : NativeInput.Policy) (initials : ArrayBindings.Initials) : NativeInput.Result :=
  let file := CatalogOperands.fileAt invocation text
  let sources := (ClosedPhysical.machine file ctx (fun cat => CatalogDeclarations.lookup cat ctx.arrayTypes)).sources
  ProcedureCallNative.originalRead sources ctx p facts catalog formal policy initials

/-- Physical callbacks for an ordinary completion. The growing semantic
prefix enters the correspondence proof at the reached call site. -/
noncomputable def ordinaryCalls (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage) (base : OrdinaryCalls) : OrdinaryCalls :=
  let primitives := {base.primitives with initialFlow := fun ctx => ActiveFlow.initial ctx.scalarNames (initialFacts ctx.hasArguments)}
  let c := {base with primitives, input := outputInput file}
  PackagePhysical.withObjects file length reader cells (withControl file (sourceCalls reader c))

def outputFormal (f : Formal) : ProcedureBindings.Formal :=
  ⟨f.bodyName.first, f.bodyName.after, f.kind, f.bounds, f.mode, 0⟩

def outputStart (text : Source) (s : InitializationFrame) : Nat := OutputPrefix.inputStart text s.frame

private theorem outputInput_projection {file : OriginalFile} {ctx catalog static}
    (same : SameDeclarations (CatalogDeclarations.lookup catalog ctx.arrayTypes) static)
    (facts : ActiveFlow) (formal : FunctionBindings.Formal) {p : Nat} (bounded : p ≤ file.prefixBytes.length + 1) :
    outputInput file file.prefixBytes ctx p facts catalog formal NativeInput.ordinary [] =
      NativeInput.projected ⟨ctx, catalog, none⟩ (NativeInput.readAt file ctx catalog NativeInput.ordinary facts
        ctx.flow static (initializerLengths file.prefixBytes ctx) formal p) := by
  unfold outputInput
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
  change NativeInput.implementation.eval (NativeInput.callsAt file ctx catalog NativeInput.ordinary facts ctx.flow
    (CatalogDeclarations.lookup catalog ctx.arrayTypes) (initializerLengths file.prefixBytes ctx)) formal p = _
  rw [NativeInput.callsAt_declarations file ctx catalog NativeInput.ordinary facts ctx.flow (initializerLengths file.prefixBytes ctx) same]
  exact NativeInput.reached_projection bounded

/-- One output initializer leaves every parser field other than the cursor
in place, and unions precisely the physical operand's read set. -/
structure OutputAt (file : OriginalFile) (catalog : Visibility.Catalog) (static : Bodies)
    (formal : Formal) (before after : InitializationFrame) (value : ParsedInput ReadExpression) : Prop where
  mode : formal.mode = .output
  validName : PackageBindings.validName (ApplicationPackageNames.metadataText file.prefixBytes) formal.bodyName = true
  named : PackageBindings.sameName (ApplicationPackageNames.metadataText file.prefixBytes)
    ⟨skipAt file.prefixBytes before.frame.position, nameAfter file.prefixBytes (skipAt file.prefixBytes before.frame.position)⟩ formal.bodyName = true
  read : OutputPrefix.readInput file before.frame before.frame (outputFormal formal) 0 catalog static
    (initializerLengths file.prefixBytes (context before)) = some value
  following : after.frame.position = fixedAfter file.prefixBytes value.after ";" false
  progress : before.frame.position < after.frame.position
  fields : after.frame = {before.frame with position := after.frame.position}
  reads : after.reads = stateUnion before.reads (ReadEffects.complete ⟨context before, catalog, none⟩ value.value.term value.value.nested).stateReads
  initialized : after.initialized = true
  callees : after.prefixCallees = unionCallees before.prefixCallees
    (ReadEffects.complete ⟨context before, catalog, none⟩ value.value.term value.value.nested).directCallees
  acquires : after.prefixAcquires = before.prefixAcquires

attribute [local irreducible] stateUnion NativeInput.callsAt NativeInput.readAt

theorem output_at {file : OriginalFile} {length reader cells base catalog static formal before after}
    (same : SameDeclarations (CatalogDeclarations.lookup catalog (context before).arrayTypes) static)
    (output : formal.mode = .output)
    (accepted : outputState (ordinaryCalls file length reader cells base) file.prefixBytes catalog formal before = some after) :
    ∃ value, OutputAt file catalog static formal before after value := by
  let text := file.prefixBytes
  let ctx := context before
  let facts := procedurePrefixFacts before.frame 0
  let first := skipAt text before.frame.position
  let last := nameAfter text first
  let p := outputStart text before
  let raw := outputInput file text ctx p facts catalog (procedurePrefixFormal (outputFormal formal)) NativeInput.ordinary []
  let following := fixedAfter text raw.after ";" false
  let outcome : InitializationFrame :=
    {before with
      frame := {before.frame with position := following}
      reads := stateUnion before.reads raw.reads.stateReads, initialized := true
      prefixCallees := unionCallees before.prefixCallees raw.reads.directCallees}
  change (if formal.mode ≠ .output then some before else
    if !PackageBindings.validName (ApplicationPackageNames.metadataText text) formal.bodyName then none else
    if !PackageBindings.sameName (ApplicationPackageNames.metadataText text) ⟨first, last⟩ formal.bodyName then none else
    if following ≤ before.frame.position then none else some outcome) = some after at accepted
  rw [ite_eq_right (not_not_intro output)] at accepted
  split at accepted
  · contradiction
  · rename_i valid
    split at accepted
    · contradiction
    · rename_i names
      split at accepted
      · contradiction
      · rename_i advances
        have equal : after = outcome := (Option.some.inj accepted).symm
        have move : before.frame.position < following := Nat.lt_of_not_ge advances
        have positive := Expressions.model_fixed_input_nonzero text raw.after ";" false (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) move))
        have bounded : p ≤ text.length + 1 := fixedAfter_result_bound text last ":=" false (by decide)
        have projected := outputInput_projection (file := file) same facts (procedurePrefixFormal (outputFormal formal)) bounded
        let read := OutputPrefix.readInput file before.frame before.frame (outputFormal formal) 0 catalog static
          (initializerLengths text ctx)
        change raw = NativeInput.projected ⟨ctx, catalog, none⟩ read at projected
        cases parsed : read with
        | none =>
          rw [parsed] at projected
          exact False.elim (positive (congrArg NativeInput.Result.after projected))
        | some value =>
          rw [parsed] at projected
          change raw = NativeInput.parsedResult ⟨ctx, catalog, none⟩ value at projected
          have cursor := congrArg NativeInput.Result.after projected
          have bits := congrArg (fun v : NativeInput.Result => v.reads.stateReads) projected
          have callees := congrArg (fun v : NativeInput.Result => v.reads.directCallees) projected
          change raw.after = value.after at cursor
          change raw.reads.stateReads = (ReadEffects.complete ⟨ctx, catalog, none⟩ value.value.term value.value.nested).stateReads at bits
          subst after
          refine ⟨value, output, ?_, ?_, parsed, congrArg (fun pos => fixedAfter text pos ";" false) cursor, move, rfl,
            congrArg (stateUnion before.reads) bits, rfl, congrArg (unionCallees before.prefixCallees) callees, rfl⟩
          · simpa using valid
          · simpa using names

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
