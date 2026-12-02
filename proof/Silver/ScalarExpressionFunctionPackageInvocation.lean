module

public import Silver.ScalarExpressionFunctionPackageNativeTables
public import Silver.ScalarInitializerMainExpression

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Compose.Expressions Predicate Packages Occurrence Occurrence.Mixed
open ApplicationPackageBodies ApplicationPackageDeclarations Initializers

/-- The physical expression callback inspects catalogue signatures, not the
meaning of previous routine bodies. The completed source prefix supplies those
same signatures at the current header, including a zero-formal declaration. -/
theorem expression_invocation {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    {p : Prefix} {library : RoutineLibrary} (before : PrefixFacts info p library)
    (locals : p.locals = []) (valid : ValidText file.prefixBytes)
    (framed : ReaderFrame file.prefixBytes globals) (typed : info.Typed)
    (room : info.completed < info.routines.length) :
    let h := packageHeader file.prefixBytes globals info
    MainPhysical.expression file file.prefixBytes h.context h.frame.position (mark h) h.catalog =
      reachedExpression file h p valid (packageHeader_frame valid framed typed)
        file.prefixBytes h.context h.frame.position (mark h) h.catalog := by
  let h := packageHeader file.prefixBytes globals info
  have tables : CompletedTables info h.signature.info := readSignature_tables file.prefixBytes globals info
  have count := congrArg PackageBindings.Metadata.completed (readSignature_exec file.prefixBytes globals info true).retains_fields
  change h.signature.info.completed = info.completed at count
  have available : h.signature.info.completed ≤ h.signature.info.routines.length := by
    rw [count, tables.lengths.2]
    exact Nat.le_of_lt room
  have same : SameDeclarations (CatalogDeclarations.lookup h.catalog h.context.arrayTypes)
      (p.bodies (initialState h.signature.info.stateSchema)) := by
    apply CatalogDeclarations.sameDeclarations h.catalog h.context.arrayTypes p
    · rw [locals]; rfl
    · rw [locals]; rfl
    · exact before.slots.transfer before.length tables
    · exact before.length.trans count.symm
    · exact available
  unfold MainPhysical.expression reachedExpression
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
  exact congrArg (fun calls => NativeBody.implementation.eval file.prefixBytes calls (mark h)
    (fixedAfter file.prefixBytes h.frame.position "(" false))
    (NativeInput.callsAt_declarations file h.context h.catalog NativeInput.ordinary
      (ActiveFlow.initial h.context.scalarNames (initialFacts h.context.hasArguments)) h.context.flow
      (initializerLengths file.prefixBytes h.context) same)

/-- On the source-selected expression arm, the fixed physical callback is
identical to the semantic-prefix invocation for all results. This equality is
what lets one native unit history carry a growing semantic callable prefix. -/
theorem expression_run {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    {p : Prefix} {library : RoutineLibrary} (before : PrefixFacts info p library)
    (locals : p.locals = []) (valid : ValidText file.prefixBytes)
    (framed : ReaderFrame file.prefixBytes globals) (typed : info.Typed) (calls : OrdinaryCalls)
    (eligible : (packageHeader file.prefixBytes globals info).Eligible file.prefixBytes info) :
    run (MainPhysical.expression file) calls file.prefixBytes globals info =
      readAt file globals info p calls valid framed typed := by
  let h := packageHeader file.prefixBytes globals info
  have physical := run_dispatch (MainPhysical.expression file) calls file.prefixBytes globals info
  have semantic := run_dispatch (reachedExpression file h p valid (packageHeader_frame valid framed typed))
    calls file.prefixBytes globals info
  apply physical.trans
  apply (eligible_dispatch (expression := MainPhysical.expression file) (ordinary := ordinaryBody calls) eligible).trans
  apply Eq.trans ?_ ((eligible_dispatch
    (expression := reachedExpression file h p valid (packageHeader_frame valid framed typed))
    (ordinary := ordinaryBody calls) eligible).symm.trans semantic.symm)
  exact congrArg (fun result => complete h globals (expressionResult globals result))
    (expression_invocation before locals valid framed typed eligible.1)

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
