module

public import Silver.ComposeContracts
public import Silver.ComposeArrayExpressions

@[expose] public section

/-! Concrete callees for the composed recognizer's interpretation. Keeping the
witness downstream of the existing model preserves the source-check cache. -/

namespace Silver.Compose.Expressions

def modelCalls : Calls where
  names := Names.modelCalls
  primitive := modelPrimitives
  function
    | .fixedBoundsValid => fixedBoundsValid
    | .characterLiteral => characterLiteralAfter
    | .guardedAt => guardedAt
    | .indexed => fun text position names scalarNames arrays initials elaborating element contextFirst =>
        indexedAt text position names scalarNames arrays initials elaborating element contextFirst
    | .characterValue => fun text position names scalarNames arrays initials elaborating =>
        characterAt text position names scalarNames arrays initials elaborating
    | .characterOperand => fun text position names scalarNames arrays initials elaborating =>
        (characterAt text position names scalarNames arrays initials elaborating).withNoReads
    | .concatenatedFirst => concatenatedFirst
    | .concatenatedLast => concatenatedLast
    | .characterDeclaration => characterDeclarationAt
    | .addBindingWithCharacter => fun state first after value mutable following characterObject =>
        addBinding state first after value mutable following characterObject
    | .trivia => Cursor.triviaPosition
    | .literalEnd => Output.literalEnd
    | .literalLength => Guarded.literalLength
    | .identifier => Named.identifierEnd
    | .forbidden => Named.forbiddenName
    | .forbiddenArgument => Arguments.forbiddenName
    | .equal => Named.equalName
    | .decimal => Guarded.decimalAt
    | .tokenAt => fixedAt
    | .normalize => id
    | .allowed => fun text => text.all allowedCharacter
    | .contextAfter => Names.contextAfter
    | .operationAfter => fun text position operation hidden contextFirst packageFirst packageAfter =>
        Names.operationAfter text position operation hidden contextFirst packageFirst packageAfter
    | .associationAfter => Names.associationAfter
    | .callAfter => fun text names position operation scalarNames arrays subtypeHidden booleans contextFirst packageFirst packageAfter =>
      callAfter text names position operation scalarNames arrays subtypeHidden booleans contextFirst packageFirst packageAfter
    | .skip => skipAt
    | .nameAfter => nameAfter
    | .fixedAfter => fun text position token => fixedAfter text position (spelling token) (isWord token)
    | .takeToken => fun text position token => fixedAfter text position (spelling token) (isWord token)
    | .lookupFrom => lookupFrom
    | .lookupName => lookupName
    | .literal => literalAt
    | .workTail => workTail
    | .workBudget => withinWorkBudget
    | .image => fun text position names scalarNames integerHidden arrays initials elaborating =>
      imageAt text position names scalarNames integerHidden arrays initials elaborating
    | .imageMinimum => fun bounds => (LengthSummary.ofImage bounds).minimumLength
    | .imageMaximum => fun bounds => (LengthSummary.ofImage bounds).staticLength
    | .value => fun text position names scalarNames integerHidden arrays initials elaborating contextFirst => valueAt text position names scalarNames integerHidden arrays initials elaborating contextFirst
    | .newName => newNameAllowed
    | .functionLookup => FunctionBindings.lookup
    | .procedureLookup => ProcedureBindings.lookup
    | .formalHides => formalHides
    | .functionDeclaration => functionDeclarationAt
    | .procedureDeclaration => procedureDeclarationAt
    | .addBinding => addBinding
    | .stringDeclaration => stringDeclarationAt
    | .scalarConstraint => fun text position names bounds arrays => scalarConstraintAt text position names bounds arrays
    | .readReference => QualifiedNames.read
    | .subtypeLookup => fun text names first after qualifierFirst qualifierAfter =>
        IntegerSubtypes.lookup text names first after qualifierFirst qualifierAfter
    | .subtypeLookupModel => fun text names first after index qualifierFirst qualifierAfter =>
        IntegerSubtypes.lookupFrom text names first after index qualifierFirst qualifierAfter
    | .scalarType => scalarTypeAt | .subtypeDeclaration => subtypeDeclarationAt
    | .scalarDeclaration => scalarDeclarationAt
    | .scalarLookup => ScalarExpression.lookup
    | .scalarRead => fun text position names arrays initials elaborating =>
        ScalarExpression.ArrayGrammar.read text position names arrays 0 0 true initials elaborating
    | .booleanHidesInteger => BooleanBindings.hidesInteger
    | .booleanDeclaration => booleanDeclarationAt
    | .booleanLookup => BooleanBindings.lookup
    | .arrayLookup => fun text table first after => ArrayBindings.lookup text table.items first after
    | .arrayTypeLookup => ArrayBindings.lookupType
    | .arrayTypeAt => arrayTypeAt
    | .arrayTypeDeclaration => arrayTypeDeclarationAt
    | .arrayDeclaration => arrayDeclarationAt
    | .arrayValuesModel | .arrayValues => fun text source result position length parsed bounds =>
        arrayValuesModel text source result position length parsed bounds
    | .booleanInitializer => booleanInitializerAfter
    | .booleanArrayValuesModel | .booleanArrayValues => booleanArrayValuesModel
    | .arrayPut => putArrayValue
    | .arrayAdd => fun _text state first after bounds offset length mutable following components isBoolean typeId =>
        addArrayBinding state first after bounds offset length mutable following components isBoolean typeId
    | .scalarAppend => fun names item => names ++ [item]
    | .scalarEmpty => Integer.Interval.isEmpty
    | .scalarLiteral => ScalarLiteral.read
    | .nameIs => fun text first after word => Named.nameIs text first after (word.toList.map Char.toNat)
    | .declaration => declarationAt
    | .argument => argumentAt
    | .declarations => declarationsAt
    | .readDeclarations => declarationsAt
    | .expressionStep => fun text names scan scalarNames integerHidden arrays initials elaborating contextFirst => expressionStep text names scan scalarNames integerHidden arrays initials elaborating contextFirst
    | .fits => fits
    | .comparison => comparisonAt
    | .tail => fun text names scan scalarNames integerHidden arrays initials elaborating contextFirst => expressionTail text names scan scalarNames integerHidden arrays initials elaborating contextFirst
    | .expression => fun text position names scalarNames integerHidden arrays initials elaborating contextFirst => expressionAt text position names scalarNames integerHidden arrays initials elaborating contextFirst
    | .stringOperand => fun text position names scalarNames integerHidden arrays initials elaborating contextFirst =>
        (expressionAt text position names scalarNames integerHidden arrays initials elaborating contextFirst).withNoReads
    | .target => targetAt
    | .dynamic => dynamicAt
    | .assignmentValue => assignmentAt
    | .output => outputAt
    | .capacity => capacityAt
    | .step => step
    | .suffix => suffixAtIndex
    | .formMember => formAccepts
    | .member => accepts
    | .arguments => hasArguments
    | .assignment => hasAssignment

@[simp] theorem lexical_modelCalls : lexical modelCalls = modelCalls := rfl

end Silver.Compose.Expressions
