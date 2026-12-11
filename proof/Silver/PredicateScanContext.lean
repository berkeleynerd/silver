module

public import Silver.PredicateNativeState

@[expose] public section

namespace Silver.Predicate.Native

/-- Context_Of preserves both source name anchors, includes the enclosing
runtime-name hiding and records the caller's procedure-effect mode. -/
def Context.ofScan (scan : ScanResult) (procedureEffects : Bool) : Context :=
  { names := scan.state.names
    contextFirst := scan.state.contextFirst
    packageFirst := scan.state.packageFirst
    packageAfter := scan.state.packageAfter
    dynamicFirst := scan.state.dynamicFirst
    dynamicAfter := scan.state.dynamicAfter
    scalarNames := ScalarExpression.bodyEnvironment scan.state.scalarNames
    declarationCount := scan.state.scalarNames.length
    arrayNames := scan.state.arrayNames.names
    arrayTypes := scan.state.arrayNames.types
    subtypeHiding := scan.state.subtypeNames.hiddenCalls.withOuter scan.state.hiding.hiddenCalls
    booleanNames := scan.state.booleanNames
    trueHidden := scan.state.subtypeNames.trueHidden || scan.state.hiding.trueHidden
    falseHidden := scan.state.subtypeNames.falseHidden || scan.state.hiding.falseHidden
    pure := scan.state.pure
    integerHidden := scan.state.hiding.integerHidden
    ioHidden := scan.state.hiding.ioHidden
    argumentsHidden := scan.state.hiding.argumentsHidden
    procedureEffects }

theorem Context.model_ofScan (scan : ScanResult) (procedureEffects : Bool) :
    (Context.ofScan scan procedureEffects).model = Predicate.contextFor scan procedureEffects := rfl

end Silver.Predicate.Native
