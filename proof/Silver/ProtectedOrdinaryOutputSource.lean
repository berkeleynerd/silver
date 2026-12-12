module

public import Silver.ProtectedActionPreludeCalls
public import Silver.ScalarControlPackageOutputExecution
public import Silver.ProtectedGetterGeometry

@[expose] public section

namespace Silver.Packages.ProtectedObjects.OrdinaryOutputs
open Compose Predicate PackageBindings ApplicationPackageBodies ApplicationPackageFormalStorage
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative Initializers
open ScalarFunctions.Occurrence.Mixed.ControlNative

def initial (ctx : ParseContext) : ActiveFlow :=
  ActiveFlow.initial ctx.scalarNames (initialFacts ctx.hasArguments)

noncomputable def inputs (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (static : Bodies) (facts : ActiveFlow) : InputGrammar file.prefixBytes ReadExpression :=
  let readers := reachedSource file ctx catalog NativeInput.ordinary.mask ctx.flow static
    (initializerLengths file.prefixBytes ctx)
  reachedInputs file ctx NativeInput.ordinary.mask facts ctx.flow static
    (readers.integer .allElements facts) (readers.condition .allElements)

theorem input_projection {file : OriginalFile} {ctx catalog static}
    (same : SameDeclarations (CatalogDeclarations.lookup catalog ctx.arrayTypes) static)
    (facts : ActiveFlow) (formal : FunctionBindings.Formal) {p : Nat}
    (bounded : p ≤ file.prefixBytes.length + 1) :
    PackageBody.outputInput file file.prefixBytes ctx p facts catalog formal NativeInput.ordinary [] =
      NativeInput.projected ⟨ctx, catalog, none⟩ ((inputs file ctx catalog static facts).read formal p) := by
  unfold PackageBody.outputInput
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
  change NativeInput.implementation.eval (NativeInput.callsAt file ctx catalog NativeInput.ordinary facts ctx.flow
    (CatalogDeclarations.lookup catalog ctx.arrayTypes) (initializerLengths file.prefixBytes ctx)) formal p = _
  rw [NativeInput.callsAt_declarations file ctx catalog NativeInput.ordinary facts ctx.flow
    (initializerLengths file.prefixBytes ctx) same]
  exact NativeInput.reached_projection bounded

/-- The actual current getter callback retains the output context, its initial
facts, the ordinary actual policy, and the protected outer-head selector. -/
theorem getter_projection {file : OriginalFile} {length reader cells base ctx catalog static}
    (same : SameDeclarations (CatalogDeclarations.lookup catalog ctx.arrayTypes) static)
    (facts : ActiveFlow) (p : Nat) (kind : FunctionBindings.ScalarKind)
    (bounded : p ≤ file.prefixBytes.length + 1) :
    (PackageReaders.completionCalls file length reader cells base).getter
      file.prefixBytes ctx p facts catalog kind =
      ((Getter.read file ctx catalog NativeInput.ordinary.mask (inputs file ctx catalog static facts) p kind).map
        (UserCall.parsedCall file ctx catalog NativeInput.ordinary.watch p kind)).getD ScalarExpression.Native.fullInvalid := by
  change UserCall.implementation.eval (CatalogOperands.fileAt file file.prefixBytes) ctx catalog
    NativeInput.ordinary.mask NativeInput.ordinary.watch p kind
    (fun formal q => PackageBody.outputInput file file.prefixBytes ctx q facts catalog formal NativeInput.ordinary []) true = _
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
  apply Getter.full_projection
  · intro formal q bound
    exact input_projection same facts formal bound
  · exact bounded

/-- The scalar fallback records rejection of the getter head. A selected
getter keeps its own source table and the native destination-range guard. -/
inductive ValueAt (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (static : Bodies) (facts : ActiveFlow) (p : Nat) (formal : Formal) :
    ParsedInput ReadExpression → Bool → Prop
  | scalar {value}
      (missing : Getter.read file ctx catalog NativeInput.ordinary.mask (inputs file ctx catalog static facts)
        p formal.kind = none)
      (read : (inputs file ctx catalog static facts).read
        (procedurePrefixFormal (PackageBody.outputFormal formal)) p = some value) :
      ValueAt file ctx catalog static facts p formal value false
  | getter {call}
      (read : Getter.read file ctx catalog NativeInput.ordinary.mask (inputs file ctx catalog static facts)
        p formal.kind = some call)
      (allowed : ¬(formal.kind = .integer ∧
        ((sourceSignature catalog call.header.callee).resultBounds.isEmpty = true ∨
          (sourceSignature catalog call.header.callee).resultBounds.included formal.bounds ≠ true))) :
      ValueAt file ctx catalog static facts p formal
        ⟨call.args.after, call.materialize file p formal.kind⟩ true

theorem ValueAt.unique {file ctx catalog static facts p formal value acquired other otherAcquired}
    (one : ValueAt file ctx catalog static facts p formal value acquired)
    (two : ValueAt file ctx catalog static facts p formal other otherAcquired) :
    value = other ∧ acquired = otherAcquired := by
  cases one with
  | scalar missing read =>
    cases two with
    | scalar _ other => exact ⟨Option.some.inj (read.symm.trans other), rfl⟩
    | getter other _ => rw [missing] at other; contradiction
  | getter read _ =>
    cases two with
    | scalar missing _ => rw [missing] at read; contradiction
    | getter other _ =>
      cases Option.some.inj (read.symm.trans other)
      exact ⟨rfl, rfl⟩

theorem ValueAt.position {file ctx catalog static facts p formal value acquired}
    (source : ValueAt file ctx catalog static facts p formal value acquired)
    (bounded : p ≤ file.prefixBytes.length + 1) : p ≠ 0 := by
  intro zero
  cases source with
  | scalar _ read =>
    change NativeInput.readAt file ctx catalog NativeInput.ordinary facts ctx.flow static
      (initializerLengths file.prefixBytes ctx) _ p = some value at read
    simp only [NativeInput.readAt, readReachedInput, zero, ↓reduceIte, reduceCtorEq] at read
  | getter read _ =>
    obtain ⟨_, _, selected⟩ := ((Getter.read_iff bounded).mp read).header.selected
    have present := selected.head.1
    simp [zero, QualifiedNames.read, QualifiedNames.skip, QualifiedNames.nameAfter] at present

/-- A positive actual Output_Value supplies its exact operand, read bits and
acquisition flag. Failure of a selected getter's interval never becomes a
scalar fallback. -/
theorem output_value {file : OriginalFile} {length reader cells base ctx catalog static p formal result}
    (same : SameDeclarations (CatalogDeclarations.lookup catalog ctx.arrayTypes) static)
    (bounded : p ≤ file.prefixBytes.length + 1)
    (read : Completion.outputValue (PackageReaders.completionCalls file length reader cells base)
      file.prefixBytes ctx catalog p formal = some result)
    (positive : result.after ≠ 0) :
    ∃ value acquired, ValueAt file ctx catalog static (initial ctx) p formal value acquired ∧
      result = ⟨value.after, ReadEffects.complete ⟨ctx, catalog, none⟩ value.value.term value.value.nested, acquired⟩ := by
  let c := PackageReaders.completionCalls file length reader cells base
  let raw := c.getter file.prefixBytes ctx p (initial ctx) catalog formal.kind
  let scalar := PackageBody.outputInput file file.prefixBytes ctx p (initial ctx) catalog
    (procedurePrefixFormal (PackageBody.outputFormal formal)) NativeInput.ordinary []
  change (if raw.after ≠ 0 then
    if formal.kind = .integer ∧ (raw.bounds.isEmpty = true ∨ raw.bounds.included formal.bounds ≠ true) then none
    else some ⟨raw.after, raw.reads, true⟩
    else some ⟨scalar.after, scalar.reads, false⟩) = some result at read
  have projected := getter_projection (length := length) (reader := reader) (cells := cells) (base := base)
    same (initial ctx) p formal.kind bounded
  change raw = _ at projected
  cases getterRead : Getter.read file ctx catalog NativeInput.ordinary.mask (inputs file ctx catalog static (initial ctx))
      p formal.kind with
  | none =>
    rw [getterRead] at projected
    have missing : raw.after = 0 := congrArg (fun value : ScalarExpression.Native.FullResult => value.after) projected
    rw [ite_eq_right (not_not_intro missing)] at read
    have resultEq := (Option.some.inj read).symm
    have scalarProjection := input_projection same (initial ctx)
      (procedurePrefixFormal (PackageBody.outputFormal formal)) bounded
    change scalar = _ at scalarProjection
    cases scalarRead : (inputs file ctx catalog static (initial ctx)).read
        (procedurePrefixFormal (PackageBody.outputFormal formal)) p with
    | none =>
      rw [scalarRead] at scalarProjection
      have zero : scalar.after = 0 := congrArg NativeInput.Result.after scalarProjection
      exact False.elim (positive (by simpa only [resultEq] using zero))
    | some value =>
      rw [scalarRead] at scalarProjection
      change scalar = NativeInput.parsedResult ⟨ctx, catalog, none⟩ value at scalarProjection
      refine ⟨value, false, .scalar getterRead scalarRead, ?_⟩
      exact resultEq.trans (congrArg (fun v : NativeInput.Result =>
        (⟨v.after, v.reads, false⟩ : Completion.OutputValue)) scalarProjection)
  | some call =>
    rw [getterRead] at projected
    change raw = UserCall.parsedCall file ctx catalog NativeInput.ordinary.watch p formal.kind call at projected
    have present : call.args.after ≠ 0 := Nat.ne_of_gt
      (Nat.zero_lt_of_lt (((Getter.read_iff bounded).mp getterRead).associations bounded).2.1)
    rw [projected] at read
    change (if call.args.after ≠ 0 then
      if formal.kind = .integer ∧ ((sourceSignature catalog call.header.callee).resultBounds.isEmpty = true ∨
        (sourceSignature catalog call.header.callee).resultBounds.included formal.bounds ≠ true) then none
      else some ⟨call.args.after,
        ReadEffects.complete ⟨ctx, catalog, none⟩ (call.materialize file p formal.kind).term
          (call.materialize file p formal.kind).nested, true⟩
      else _) = some result at read
    rw [ite_eq_left present] at read
    split at read
    · contradiction
    · rename_i allowed
      exact ⟨_, true, .getter getterRead allowed, (Option.some.inj read).symm⟩

structure Row where
  original : OutputPrefix.Row
  acquired : Bool

structure OutputAt (file : OriginalFile) (catalog : Visibility.Catalog) (static : Bodies)
    (formal : Formal) (before after : InitializationFrame) (value : ParsedInput ReadExpression) (acquired : Bool) : Prop where
  mode : formal.mode = .output
  validName : PackageBindings.validName (ApplicationPackageNames.metadataText file.prefixBytes) formal.bodyName = true
  named : PackageBindings.sameName (ApplicationPackageNames.metadataText file.prefixBytes)
    ⟨skipAt file.prefixBytes before.frame.position, nameAfter file.prefixBytes (skipAt file.prefixBytes before.frame.position)⟩ formal.bodyName = true
  valueSource : ValueAt file (PackageBody.context before) catalog static (initial (PackageBody.context before))
    (PackageBody.outputStart file.prefixBytes before) formal value acquired
  following : after.frame.position = fixedAfter file.prefixBytes value.after ";" false
  progress : before.frame.position < after.frame.position
  fields : after.frame = {before.frame with position := after.frame.position}
  reads : after.reads = stateUnion before.reads
    (ReadEffects.complete ⟨PackageBody.context before, catalog, none⟩ value.value.term value.value.nested).stateReads
  initialized : after.initialized = true
  callees : after.prefixCallees = unionCallees before.prefixCallees
    (ReadEffects.complete ⟨PackageBody.context before, catalog, none⟩ value.value.term value.value.nested).directCallees
  acquires : after.prefixAcquires = (before.prefixAcquires || acquired)

attribute [local irreducible] stateUnion

theorem output_at {file : OriginalFile} {length reader cells base catalog static formal before after}
    (same : SameDeclarations (CatalogDeclarations.lookup catalog (PackageBody.context before).arrayTypes) static)
    (output : formal.mode = .output)
    (accepted : Completion.outputState (PackageReaders.completionCalls file length reader cells base)
      file.prefixBytes catalog formal before = some after) :
    ∃ value acquired, OutputAt file catalog static formal before after value acquired := by
  let c := PackageReaders.completionCalls file length reader cells base
  let text := file.prefixBytes
  let ctx := PackageBody.context before
  let first := skipAt text before.frame.position
  let last := nameAfter text first
  let p := PackageBody.outputStart text before
  change (if formal.mode ≠ .output then some before else
    if !PackageBindings.validName (ApplicationPackageNames.metadataText text) formal.bodyName then none else
    if !PackageBindings.sameName (ApplicationPackageNames.metadataText text) ⟨first, last⟩ formal.bodyName then none else
    (Completion.outputValue c text ctx catalog p formal).bind fun value =>
      if fixedAfter text value.after ";" false ≤ before.frame.position then none else
      some {before with
        frame := {before.frame with position := fixedAfter text value.after ";" false}
        reads := stateUnion before.reads value.reads.stateReads
        initialized := true
        prefixCallees := unionCallees before.prefixCallees value.reads.directCallees
        prefixAcquires := before.prefixAcquires || value.acquired}) = some after at accepted
  rw [ite_eq_right (not_not_intro output)] at accepted
  split at accepted
  · contradiction
  · rename_i valid
    split at accepted
    · contradiction
    · rename_i names
      obtain ⟨result, parsed, finished⟩ := Option.bind_eq_some_iff.mp accepted
      split at finished
      · contradiction
      · rename_i advanced
        have progress := Nat.lt_of_not_ge advanced
        have positive := Expressions.model_fixed_input_nonzero text result.after ";" false
          (Nat.ne_of_gt (Nat.zero_lt_of_lt progress))
        obtain ⟨value, acquired, source, fields⟩ := output_value same
          (fixedAfter_result_bound text last ":=" false (by decide)) parsed positive
        rw [fields] at finished progress
        cases Option.some.inj finished
        exact ⟨value, acquired, output, by simpa using valid, by simpa using names,
          source, rfl, progress, rfl, rfl, rfl, rfl, rfl⟩

end Silver.Packages.ProtectedObjects.OrdinaryOutputs
