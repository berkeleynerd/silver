module

public import Silver.ScalarInitializerPackedOperands
public import Silver.ScalarInitializerPackedReaderDeclarations
public import Silver.ScalarInitializerPhysicalBodySite
public import Silver.ScalarCallRoutineCatalogRepresentation

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Compose.Expressions Predicate Packages Occurrence Occurrence.Mixed
open ConditionNative ConditionNative.Reached Initializers MainPhysical.Application
open ApplicationPackageBodies ApplicationPackageDeclarations ApplicationPackageRoutineSources

/-- Package_Completion_At resets Declaration_Count in the context returned by
Context_Of. Function_Result_At supplies Ordinary_Input and Empty_Values. -/
def expressionInputs (file : OriginalFile) (h : PackageHeader) : Workers.Inputs :=
  ⟨file.prefixBytes, {Adapter.contextOf ⟨h.frame, false, false⟩ with declarationCount := 0},
    ArrayBindings.InitializerCells.ofList [], h.catalog, NativeInput.ordinary⟩

private def expressionSite (file : OriginalFile) (h : PackageHeader) : ConditionNative.Reached.Site file :=
  let a := expressionInputs file h
  MainPhysical.bodySite file a.context a.catalog a.policy []
    (CatalogDeclarations.packageRows (ApplicationPackageCalls.completedEnvironment h.catalog.library)) emptyFrame

private theorem nativeContext {file : OriginalFile} {h : PackageHeader}
    (framed : ReaderFrame file.prefixBytes h.frame) :
    Predicate.Native.ValidContext file.prefixBytes (expressionInputs file h).context := by
  have original := framed.native
  have valid := Adapter.context_valid file.prefixBytes ⟨h.frame, false, false⟩ ⟨original.base, original.ready, original.bounds⟩
  have full := original.ready.baseReady framed.typed.scalarCount
  refine ⟨valid.1, valid.2.1, valid.2.2.1, ?_, valid.arrays, valid.booleans, valid.mask, original.bounds, original.base.unit⟩
  refine ⟨fun _ => full.body, Nat.zero_le _, ?_, full.mutable_bounds, full.size⟩
  intro i positive within
  change i ≤ 0 at within
  omega

private theorem initial {file : OriginalFile} {h : PackageHeader}
    (framed : ReaderFrame file.prefixBytes h.frame) :
    Predicate.Native.ValidFlow (expressionInputs file h).context
      (ActiveFlow.initial h.context.scalarNames (Predicate.initialFacts h.context.hasArguments)) := by
  have full := framed.native.ready.bodyEnvironment.initial
    (ScalarExpression.bodyEnvironment_valid framed.native.base.2.2.2.2.2.1) (Predicate.initialFacts h.context.hasArguments)
  refine ⟨initial_path_bounded _, ScalarMetadata.initial_compatible .., full.bounded, full.contained, ?_⟩
  intro i b slot get
  apply full.nonempty i b _ get
  rcases slot with mutable | ⟨before, width⟩
  · exact .inl mutable
  · exact .inr ⟨Nat.le_trans before (Nat.zero_le _), width⟩

private theorem expressionFacts {file : OriginalFile} {h : PackageHeader} (original : file.Valid)
    (framed : ReaderFrame file.prefixBytes h.frame) : InvocationFacts (expressionSite file h) := by
  exact MainPhysical.bodyInvocationFacts (expressionInputs file h).context h.catalog NativeInput.ordinary [] _ emptyFrame
    original (nativeContext framed) rfl (fun name member => (framed.typed.names name member).1)
    rfl (CatalogDeclarations.packageRows_summaries _)

private theorem expressionDeclarations {file : OriginalFile} {h : PackageHeader}
    (within : h.catalog.library.completed ≤ h.catalog.library.routines.length)
    (writes : CompletedFunctionWrites h.catalog.library) :
    SameDeclarations (CatalogDeclarations.lookup h.catalog h.context.arrayTypes) (expressionSite file h).bodies := by
  intro id
  cases id with
  | localFunction i => cases i <;> rfl
  | packageFunction i =>
    exact CatalogDeclarations.package_lookup_selected h.catalog h.context.arrayTypes [] _ emptyFrame
      (CatalogDeclarations.packageRows_summaries _) within writes i

/-- The accepted package header and completed metadata establish the native
precondition at the actual operand cursor, including the flow and the entire
callee catalogue. A missing opening parenthesis still returns Invalid_Input. -/
theorem physicalExpression {file : OriginalFile} (r : PackedReaders) (h : PackageHeader)
    (original : file.Valid) (size : ValidText file.prefixBytes) (framed : ReaderFrame file.prefixBytes h.frame)
    (start : file.first ≤ h.frame.position) (within : h.catalog.library.completed ≤ h.catalog.library.routines.length)
    (typed : h.catalog.library.Typed) (writes : CompletedFunctionWrites h.catalog.library) :
    let a := expressionInputs file h
    let f := ActiveFlow.initial h.context.scalarNames (Predicate.initialFacts h.context.hasArguments)
    NativeBody.implementation.eval file.prefixBytes (r.physical.inputCalls file a f) (mark h)
      (fixedAfter file.prefixBytes h.frame.position "(" false) =
      MainPhysical.expression file file.prefixBytes h.context h.frame.position (mark h) h.catalog := by
  apply packed_expression_body r (expressionSite file h) (expressionFacts original framed)
    (expressionDeclarations within writes) _ _ rfl rfl
  intro p f opened
  have step := model_fixed_advances file.prefixBytes h.frame.position "(" false framed.cursor (by decide) opened
  refine ⟨Nat.le_trans start (Nat.le_of_lt step), ⟨size, nativeContext framed, FunctionBindings.valid_empty _,
    framed.native.base.2.2.2.2.2.2.2.1, within, Or.inl ⟨rfl, rfl⟩, ?_, typed,
    RoutineCatalogNative.header_formals_typed h typed, True.intro⟩,
    fixedAfter_result_bound _ _ _ _ (by decide), initial framed, rfl⟩
  intro _ _ _
  change (Integer.Interval.singleton 0).Bounded
  exact ⟨by decide, by decide⟩

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
