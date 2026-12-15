module

public import Silver.ScalarCallReadEffects

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.ReadEffects
open ScalarReadEffects Initializers

/-- A validity observation is fixed by the written operand and nested actuals.
Object identities, watched targets and pure function footprints affect the
other read fields, but cannot introduce an Input_Is_Valid query. -/
def conditionQueries : Predicate.Condition → Bool
  | .inputValid => true
  | .booleanLiteral _ | .lengthCompare _ _ _ | .booleanName _ | .booleanArrayRead _ _ => false
  | .stringCompare _ _ _ | .scalarCompare _ _ _ | .characterCompare _ _ _ => false
  | .parenthesized term | .negated term => conditionQueries term
  | .andThen a b | .orElse a b | .eager _ a b | .booleanCompare _ a b =>
      conditionQueries a || conditionQueries b

def booleanQueries : BooleanOperand → Bool
  | .existing term => conditionQueries term
  | .call _ | .scalarCompare _ _ _ | .textCompare _ | .indexed _ _ => false
  | .grouped term | .negated term => booleanQueries term
  | .shortCircuit _ a b | .eager _ a b => booleanQueries a || booleanQueries b

def actualQueries : ExpressionActual → Bool
  | .integer _ | .array _ _ => false
  | .boolean term => booleanQueries term

def argumentQueries (entry : Entry ExpressionActual) : Bool :=
  entry.written.any (fun arg => actualQueries arg.2.value)

def queries (term : ExpressionActual) (entries : List (Entry ExpressionActual)) : Bool :=
  actualQueries term || entries.any argumentQueries

@[simp] theorem collect_queries (effects : List ReadEffect) :
    (collect effects).queriesValidity = effects.any ReadEffect.queriesValidity := by
  induction effects with
  | nil => rfl
  | cons head tail ih =>
      simp only [collect, collectReads, List.foldr_cons, unionReads, List.any_cons] at ih ⊢
      rw [ih]

@[simp] theorem binding_queries (ctx : Context) (name : PackageBindings.NameSpan)
    (kind : PackageBindings.ScalarKind) (qualified : Bool) :
    (bindingRead ctx name kind qualified).queriesValidity = false := by
  cases h : ctx.catalog.role <;> simp [bindingRead, h, noReads]

@[simp] theorem scalar_queries (ctx : Context) (slot : Nat) :
    (scalarRead ctx slot).queriesValidity = false := by
  unfold scalarRead
  split <;> simp [noReads]

@[simp] theorem named_boolean_queries (ctx : Context) (slot : Nat) :
    (booleanRead ctx slot).queriesValidity = false := by
  unfold booleanRead
  split <;> simp [noReads]

@[simp] theorem callee_queries (ctx : Context) (key : Key) :
    (calleeRead ctx key).queriesValidity = false := by
  cases kind : key.callee <;> simp [calleeRead, kind, calleeReads, noReads]

@[simp] theorem integerExisting_queries (ctx : Context) (term : Integer.Expr) :
    (integerExisting ctx term).queriesValidity = false := by
  induction term <;> simp_all [integerExisting, unionReads, noReads]

@[simp] theorem characterExisting_queries (ctx : Context) (term : Character.Expr) :
    (characterExisting ctx term).queriesValidity = false := by
  induction term <;> simp_all [characterExisting, noReads]

@[simp] theorem stringExisting_queries (ctx : Context) (term : Bindings.Value) :
    (stringExisting ctx term).queriesValidity = false := by
  cases term <;> simp [stringExisting, unionReads, noReads]

@[simp] theorem condition_queries (ctx : Context) (term : Predicate.Condition) :
    (conditionExisting ctx term).queriesValidity = conditionQueries term := by
  induction term <;>
    simp_all [conditionExisting, conditionQueries, unionReads, noReads, validityRead, List.any_map]

@[simp] theorem integer_queries (ctx : Context) (term : IntegerOperand) :
    (integer ctx term).queriesValidity = false := by
  induction term <;> simp_all [integer, unionReads]

@[simp] theorem text_queries (ctx : Context) (term : TextTerm) :
    (text ctx term).queriesValidity = false := by
  induction term <;> simp_all [text, unionReads, noReads]

@[simp] theorem boolean_queries (ctx : Context) (term : BooleanOperand) :
    (boolean ctx term).queriesValidity = booleanQueries term := by
  induction term <;> simp_all [boolean, booleanQueries, unionReads]

@[simp] theorem actual_queries (ctx : Context) (term : ExpressionActual) :
    (actual ctx term).queriesValidity = actualQueries term := by
  cases term <;> simp [actual, actualQueries, noReads]

@[simp] theorem arguments_queries (ctx : Context) (entry : Entry ExpressionActual) :
    (arguments ctx entry).queriesValidity = argumentQueries entry := by
  simp [arguments, argumentQueries, List.any_map, Function.comp_def]

theorem complete_queries (ctx : Context) (term : ExpressionActual) (entries : List (Entry ExpressionActual)) :
    (complete ctx term entries).queriesValidity = queries term entries := by
  simp [complete, queries, unionReads, List.any_map, Function.comp_def]

/-- This comparison includes query-true operands and makes no hypothesis
about either native context, catalogue or incoming watched target. -/
theorem complete_queries_independent (one two : Context) (term : ExpressionActual)
    (entries : List (Entry ExpressionActual)) :
    (complete one term entries).queriesValidity = (complete two term entries).queriesValidity := by
  rw [complete_queries, complete_queries]

end Silver.ScalarFunctions.Occurrence.ReadEffects
