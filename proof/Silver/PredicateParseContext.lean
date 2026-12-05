module

public import Silver.ComposeAtomAdmission

@[expose] public section

namespace Silver.Predicate

structure ParseContext where
  names : Compose.BindingEnvironment
  hasArguments : Bool
  scalarNames : ScalarExpression.Environment := []
  declarationCount : Nat := 0
  arrayNames : ArrayBindings.Metadata := []
  subtypeHiding : IntegerSubtypes.CallHiding := {}
  booleanNames : BooleanBindings.Environment := []
  trueHidden : Bool := false
  falseHidden : Bool := false
  elaborating : Bool := false
  maskFirst : Nat := 0
  maskAfter : Nat := 0
  pure : Bool := false
  outerIntegerHidden : Bool := false
  arrayTypes : ArrayBindings.TypeEnvironment := []
  contextFirst : Nat := 1
  packageFirst : Nat := 0
  packageAfter : Nat := 0
  ioHidden : Bool := false
  argumentsHidden : Bool := false
  procedureEffects : Bool := false
  deriving Repr

def ParseContext.outputAllowed (context : ParseContext) : Bool :=
  !context.pure || context.procedureEffects

def ParseContext.argumentEffectsAllowed (context : ParseContext) : Bool :=
  context.hasArguments || context.procedureEffects

def ParseContext.arrayTable (context : ParseContext) : ArrayBindings.Table :=
  ⟨context.arrayNames, context.arrayTypes⟩

end Silver.Predicate
