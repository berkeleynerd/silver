module

public import Silver.ScalarCallPhysicalLibrary
public import Silver.ComposeScalarDenotations
public import Silver.ComposeArrayTypeDenotations
public import Silver.ScalarInitializerNativeInteger

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.StaticHeaders
open Compose Compose.Expressions ScalarExpression ScalarExpression.Native
open Occurrence.Mixed.ConditionNative.Reached

attribute [local irreducible] ArrayGrammar.read scalarTypeAt

/-- The default call uses the selected physical Integer worker. The bounds
helpers omit both name masks and the execution catalogue, and pass their
original array metadata and value table. -/
def scalarRead (w : PhysicalWorkers) (text : Source) (p : Nat)
    (names : ScalarExpression.Environment) (arrays : ArrayBindings.Table)
    (values : ArrayBindings.Initials) (elaborating : Bool) : ScalarExpression.Result :=
  (w.integer.expressionAt (OutputReader.FlatReader.defaultFrame names 0 0 arrays
    (ArrayBindings.InitializerCells.ofList (values.map Integer.Interval.singleton)) elaborating)
    text p true .allElements).toResult

def calls (w : PhysicalWorkers) : Compose.Expressions.Calls :=
  {Compose.Expressions.modelCalls with function := fun f => match f with
    | .scalarRead => scalarRead w
    | other => Compose.Expressions.modelCalls.function other}

/-- This is the same worker used in executable expressions, specialized to
the actual default arguments. The equality includes unsuccessful reads. -/
theorem scalarRead_eq (lib : PhysicalLibrary) {text p names arrays values elaborating}
    (valid : ScalarExpression.Native.ValidText text) (named : ScalarExpression.ValidEnvironment text names)
    (metadata : ArrayBindings.ValidTable text arrays)
    (initials : ArrayBindings.ValidInitials values) (within : p ≤ text.length + 1) :
    scalarRead lib.toPhysicalWorkers text p names arrays values elaborating =
      ArrayGrammar.read text p names arrays 0 0 true values elaborating .allElements := by
  exact congrArg FullResult.toResult
    (lib.default_table valid named (Or.inl ⟨rfl, rfl⟩) metadata initials
      elaborating true .allElements within)

attribute [local irreducible] scalarRead

/-- The checked tree evaluates both reads before its final guard, including
the zero-cursor path. Its complete result retains the original base bounds. -/
def constraint (w : PhysicalWorkers) (text : Source) (p : Nat)
    (names : ScalarExpression.Environment) (base : Integer.Interval) (arrays : ArrayBindings.Table) : ScalarConstraintResult :=
  scalarConstraintEquation (calls w) text p names base arrays

theorem constraint_eq (lib : PhysicalLibrary) {text p names base arrays}
    (valid : ScalarExpression.Native.ValidText text)
    (named : ScalarExpression.ValidEnvironment text names)
    (metadata : ArrayBindings.ValidTable text arrays) :
    constraint lib.toPhysicalWorkers text p names base arrays = scalarConstraintAt text p names base arrays := by
  let start := fixedAfter text p "range" true
  let low := ArrayGrammar.read text start names arrays
  let next := fixedAfter text low.after ".." false
  have first := scalarRead_eq lib valid named metadata (by simp [ArrayBindings.ValidInitials])
    (values := []) (elaborating := false)
    (fixedAfter_result_bound text p "range" true (by decide))
  have second := scalarRead_eq lib valid named metadata (by simp [ArrayBindings.ValidInitials])
    (values := []) (elaborating := false)
    (fixedAfter_result_bound text low.after ".." false (by decide))
  change scalarRead lib.toPhysicalWorkers text start names arrays [] false = low at first
  change scalarRead lib.toPhysicalWorkers text next names arrays [] false = _ at second
  dsimp +instances only [constraint, scalarConstraintEquation, calls, Compose.Expressions.modelCalls,
    spelling, isWord, ShellToken.word, ShellToken.symbol]
  rw [first, second]
  simp only [scalarConstraintAt, start, low, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, or_assoc]

attribute [local irreducible] constraint scalarConstraintAt

/-- The type declaration retains its eager lower and upper reads and all
rejection branches, using the fixed physical worker at both cursors. -/
def arrayType (w : PhysicalWorkers) (text : Source) (state : ParserState)
    (arguments : Bool) : ParserState :=
  arrayTypeDeclarationEquation (calls w) text state arguments

theorem arrayType_eq (lib : PhysicalLibrary) {text state arguments}
    (valid : ScalarExpression.Native.ValidText text)
    (named : ScalarExpression.ValidEnvironment text state.scalarNames)
    (metadata : ArrayBindings.ValidTable text state.arrayNames.table) :
    arrayType lib.toPhysicalWorkers text state arguments = arrayTypeDeclarationAt text state arguments := by
  rw [← model_arrayTypeDeclaration_equation]
  let take := fun p token => fixedAfter text p (spelling token) (isWord token)
  let first := skipAt text (take state.position (.word "type"))
  let after := Compose.nameAfter text first
  let start := take (take (take after (.word "is")) (.word "array")) (.symbol "(")
  let low := ArrayGrammar.read text start state.scalarNames state.arrayNames.table
  have lower := scalarRead_eq lib valid named metadata (by simp [ArrayBindings.ValidInitials])
    (values := []) (elaborating := false)
    (fixedAfter_result_bound text (take (take after (.word "is")) (.word "array")) "(" false (by decide))
  have upper := scalarRead_eq lib valid named metadata (by simp [ArrayBindings.ValidInitials])
    (values := []) (elaborating := false)
    (fixedAfter_result_bound text low.after ".." false (by decide))
  change scalarRead lib.toPhysicalWorkers text start state.scalarNames state.arrayNames.table [] false = low at lower
  dsimp +instances only [start, take, first, after, low, spelling, isWord, ShellToken.word, ShellToken.symbol] at lower upper
  dsimp +instances only [arrayType, arrayTypeDeclarationEquation, calls, Compose.Expressions.modelCalls,
    spelling, isWord, ShellToken.word, ShellToken.symbol]
  rw [lower, upper]

def subtypeCalls (w : PhysicalWorkers) : Compose.Expressions.Calls :=
  {Compose.Expressions.modelCalls with function := fun f => match f with
    | .scalarConstraint => constraint w
    | other => Compose.Expressions.modelCalls.function other}

def subtype (w : PhysicalWorkers) (text : Source) (state : ParserState)
    (arguments : Bool) : ParserState :=
  subtypeDeclarationEquation (subtypeCalls w) text state arguments

theorem subtype_eq (lib : PhysicalLibrary) {text state arguments}
    (valid : ScalarExpression.Native.ValidText text)
    (named : ScalarExpression.ValidEnvironment text state.scalarNames)
    (metadata : ArrayBindings.ValidTable text state.arrayNames.table) :
    subtype lib.toPhysicalWorkers text state arguments = subtypeDeclarationAt text state arguments := by
  dsimp +instances only [subtype, subtypeDeclarationEquation, subtypeCalls, Compose.Expressions.modelCalls,
    spelling, isWord, ShellToken.word, ShellToken.symbol]
  rw [constraint_eq lib valid named metadata]
  dsimp +instances only [subtypeDeclarationAt, subtypeDeclarationParts, addSubtypeBinding,
    IntegerSubtypes.append, IntegerSubtypes.CallHiding.add, IntegerSubtypes.CallHiding.get,
    spelling, isWord, ShellToken.word, ShellToken.symbol]
  simp only [Bool.decide_coe, Bool.decide_or, Bool.or_assoc]
  all_goals rfl

/-- The same source constraint supplies the complete Integer declaration
header; the initializer cursor is computed from its actual returned cursor. -/
def integerHeader (w : PhysicalWorkers) (text : Source) (state : ParserState) : IntegerHeader :=
  let first := declarationFirst text state
  let after := declarationAfter text state
  let constant := declarationConstantAfter text state
  let typeFirst := scalarDeclarationTypeFirst text state
  let mark := scalarTypeAt text state typeFirst
  let bounds := constraint w text mark.after state.scalarNames mark.bounds state.arrayNames.table
  ⟨⟨first, after⟩, constant, typeFirst, mark, bounds, fixedAfter text bounds.after ":=" false⟩

theorem integerHeader_eq (lib : PhysicalLibrary) {text state}
    (valid : ScalarExpression.Native.ValidText text)
    (named : ScalarExpression.ValidEnvironment text state.scalarNames)
    (metadata : ArrayBindings.ValidTable text state.arrayNames.table) :
    integerHeader lib.toPhysicalWorkers text state = Initializers.integerHeader text state := by
  dsimp only [integerHeader, Initializers.integerHeader]
  rw [constraint_eq lib valid named metadata]

def integerDeclaration (w : PhysicalWorkers) (read : NativeInteger.Reader) (text : Source)
    (state : ParserState) (cells : ArrayBindings.InitializerCells.Storage)
    (arguments : Bool) (catalog : Visibility.Catalog) : ParserState :=
  let h := integerHeader w text state
  let v := NativeInteger.initializer read text state cells h.valueFirst h.name.first h.name.after catalog
  (NativeInteger.Frame.mk text state arguments h (NativeInteger.Operand.ofResult v)).run

theorem integerDeclaration_eq (lib : PhysicalLibrary) (read : NativeInteger.Reader)
    {text state cells arguments catalog}
    (valid : ScalarExpression.Native.ValidText text)
    (named : ScalarExpression.ValidEnvironment text state.scalarNames)
    (metadata : ArrayBindings.ValidTable text state.arrayNames.table) :
    integerDeclaration lib.toPhysicalWorkers read text state cells arguments catalog =
      NativeInteger.declaration read text state cells arguments catalog := by
  unfold integerDeclaration NativeInteger.declaration
  rw [integerHeader_eq lib valid named metadata]

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.StaticHeaders
