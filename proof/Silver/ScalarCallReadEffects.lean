module

public import Silver.ScalarCallSourceTable
public import Silver.ScalarReadEffectsFrames
public import Silver.ScalarReadEffectAlgebra

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.ReadEffects
open ScalarReadEffects PackageBindings Initializers

/-- Original declaration rows determine scalar identities. Runtime values and
refined intervals do not change this context or its effect calculation. -/
structure Context where
  names : Predicate.ParseContext
  catalog : Visibility.Catalog
  watch : WatchedObject

def bindingRead (ctx : Context) (definition : NameSpan) (kind : ScalarKind)
    (qualified : Bool) : ReadEffect :=
  match ctx.catalog.role with
  | .noUserCalls | .closedLocal =>
      {noReads with watchedObject := !qualified && decide (ctx.watch = some (definition, kind))}
  | .main | .packageRoutine | .protectedAction => objectRead ctx.catalog.library ctx.watch definition kind qualified

theorem bindingRead_canonical (ctx : Context) (name : NameSpan) (kind : ScalarKind) (qualified : Bool) :
    (bindingRead ctx name kind qualified).Canonical := by
  have object : (objectRead ctx.catalog.library ctx.watch name kind qualified).Canonical := by
    cases qualified with
    | true => exact noReads_canonical
    | false =>
      by_cases absent : privateStateOf ctx.catalog.library (some (name, kind)) = 0 <;>
        simp [objectRead, ReadEffect.Canonical, absent, emptyStateSet]
  cases role : ctx.catalog.role <;> simp only [bindingRead, role]
  all_goals first | exact object | exact noReads_canonical

def scalarRead (ctx : Context) (slot : Nat) : ReadEffect :=
  if 0 < slot ∧ slot ≤ ctx.names.scalarNames.length then
    let row := ScalarExpression.binding ctx.names.scalarNames slot
    bindingRead ctx ⟨row.first, row.after⟩ .integer (decide (row.qualifierFirst ≠ 0))
  else noReads

def booleanRead (ctx : Context) (slot : Nat) : ReadEffect :=
  if 0 < slot ∧ slot ≤ ctx.names.booleanNames.length then
    let row := BooleanBindings.binding ctx.names.booleanNames slot
    bindingRead ctx ⟨row.first, row.after⟩ .boolean (decide (row.qualifierFirst ≠ 0))
  else noReads

def calleeRead (ctx : Context) (key : Key) : ReadEffect :=
  match key.callee with
  | .localFunction _ => noReads
  | .packageFunction identity =>
      calleeReads ctx.catalog.library ctx.watch identity

/-- Arrays and text objects cannot be private scalar state or a writable scalar
actual. Their computed subscripts, slice bounds and Image operands still read
scalars and calls. These clauses mirror the existing native reader boundaries. -/
def integerExisting (ctx : Context) : Integer.Expr → ReadEffect
  | .literal _ | .snapshot _ => noReads
  | .name slot => scalarRead ctx slot
  | .indexed _ index => integerExisting ctx index
  | .positive term | .negative term | .absolute term | .parenthesized term => integerExisting ctx term
  | .add a b | .subtract a b | .multiply a b | .divide a b | .modulo a b | .remainder a b =>
      unionReads (integerExisting ctx a) (integerExisting ctx b)

def characterExisting (ctx : Context) : Character.Expr → ReadEffect
  | .literal _ | .reference _ => noReads
  | .indexed _ _ index => integerExisting ctx index
  | .parenthesized term => characterExisting ctx term

def stringExisting (ctx : Context) : Bindings.Value → ReadEffect
  | .literal _ | .reference _ | .argument => noReads
  | .image term => integerExisting ctx term
  | .slice _ _ lower upper => unionReads (integerExisting ctx lower) (integerExisting ctx upper)
  | .character term => characterExisting ctx term
  | .replace _ _ index replacement => unionReads (integerExisting ctx index) (characterExisting ctx replacement)

abbrev collect := collectReads

def conditionExisting (ctx : Context) : Predicate.Condition → ReadEffect
  | .inputValid => validityRead
  | .booleanLiteral _ | .lengthCompare _ _ _ => noReads
  | .booleanName slot => booleanRead ctx slot
  | .booleanArrayRead _ index => integerExisting ctx index
  | .stringCompare _ a b => unionReads (collect (a.map (stringExisting ctx))) (collect (b.map (stringExisting ctx)))
  | .scalarCompare _ a b => unionReads (integerExisting ctx a) (integerExisting ctx b)
  | .characterCompare _ a b => unionReads (characterExisting ctx a) (characterExisting ctx b)
  | .parenthesized term | .negated term => conditionExisting ctx term
  | .andThen a b | .orElse a b | .eager _ a b | .booleanCompare _ a b =>
      unionReads (conditionExisting ctx a) (conditionExisting ctx b)

def integer (ctx : Context) : IntegerOperand → ReadEffect
  | .existing term => integerExisting ctx term
  | .call key => calleeRead ctx key
  | .indexed _ index | .unary _ index => integer ctx index
  | .binary _ a b => unionReads (integer ctx a) (integer ctx b)

def text (ctx : Context) : TextTerm → ReadEffect
  | .literal _ | .reference _ | .argument => noReads
  | .image value | .characterAt _ value => integer ctx value
  | .slice _ lower upper => unionReads (integer ctx lower) (integer ctx upper)
  | .concatenate a b => unionReads (text ctx a) (text ctx b)

def boolean (ctx : Context) : BooleanOperand → ReadEffect
  | .existing term => conditionExisting ctx term
  | .call key => calleeRead ctx key
  | .scalarCompare _ a b => unionReads (integer ctx a) (integer ctx b)
  | .textCompare relation => unionReads (text ctx relation.left) (text ctx relation.right)
  | .indexed _ index => integer ctx index
  | .grouped term | .negated term => boolean ctx term
  | .shortCircuit _ a b | .eager _ a b => unionReads (boolean ctx a) (boolean ctx b)

def actual (ctx : Context) : ExpressionActual → ReadEffect
  | .integer term => integer ctx term
  | .boolean term => boolean ctx term
  | .array _ _ => noReads

/-- Entries already contain all nested sites. Reading their written actuals
once avoids introducing a second recursive call interpreter. Selector labels
never enter the operand tree. The source correspondence proves table coverage. -/
def arguments (ctx : Context) (entry : Entry ExpressionActual) : ReadEffect :=
  collect (entry.written.map fun arg => actual ctx arg.2.value)

def complete (ctx : Context) (term : ExpressionActual) (entries : List (Entry ExpressionActual)) : ReadEffect :=
  unionReads (actual ctx term) (collect (entries.map (arguments ctx)))

end Silver.ScalarFunctions.Occurrence.ReadEffects
