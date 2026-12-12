module

public import Silver.ScalarInitializerEntries
public import Silver.ScalarCallReadEffectCalls
public import Silver.ScalarCallDirectCallees

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages ExpressionFunctions

def Target.packageShape : (target : Target) → target.Operand → Prop
  | .integer .., term => ReadEffects.Locality.integerScalar term
  | .boolean .., term => ReadEffects.Locality.booleanScalar term
  | .metadata, _ => True
  | _, _ => False

def Target.packageReads (layout : FrameLayout) (prior : Prefix) :
    (target : Target) → target.Operand → List (Occurrence.Entry ExpressionActual) → List Cell
  | .integer .., term, entries => ReadEffects.Footprint.complete layout prior.reads (.integer term) entries
  | .boolean .., term, entries => ReadEffects.Footprint.complete layout prior.reads (.boolean term) entries
  | _, _, _ => []

/-- Package local declarations admit scalar values. The earlier bodies are
the completed prefix, and every nested actual retains its original footprint. -/
structure Declaration.PackageShape (d : Declaration) (prior : Prefix) : Prop where
  bodies : d.scope.earlier = prior.bodies
  scalar : d.target.packageShape d.rhs
  actuals : ∀ entry ∈ d.scope.entries, ∀ arg ∈ entry.written,
    ReadEffects.Locality.actualScalar arg.2.value

def Declaration.packageReads (d : Declaration) (prior : Prefix) : List Cell :=
  d.target.packageReads d.scope.layout prior d.rhs d.scope.entries

/-- Package object declarations admit scalar initializers. Each call in an
initializer or one of its original nested actuals contributes its resolved
package routine identity to the caller's row. -/
def Target.packageCallees : (t : Target) → t.Operand → List (Occurrence.Entry ExpressionActual) → PackageBindings.RoutineSet
  | .integer .., term, entries => ReadEffects.directCallees (.integer term) entries
  | .boolean .., term, entries => ReadEffects.directCallees (.boolean term) entries
  | _, _, _ => PackageBindings.emptyRoutineSet

def Declaration.packageCallees (d : Declaration) : PackageBindings.RoutineSet :=
  d.target.packageCallees d.rhs d.scope.entries

def packageInitializerCallees (incoming : PackageBindings.RoutineSet) (rows : List Declaration) : PackageBindings.RoutineSet :=
  rows.foldl (fun seen row => PackageBindings.unionCallees seen row.packageCallees) incoming

private theorem scalar_read_agrees {s : Scope} {term : ExpressionActual} {prior : Prefix}
    {schema : StateSchema} (valid : prior.Valid schema) (bodies : s.earlier = prior.bodies)
    {left right : Inputs} (leftFit : schema.Fits left.globals) (rightFit : schema.Fits right.globals)
    (input : right.input = left.input) (inputValid : right.valid = left.valid)
    (shape : ReadEffects.Locality.actualScalar term)
    (actuals : ∀ entry ∈ s.entries, ∀ arg ∈ entry.written, ReadEffects.Locality.actualScalar arg.2.value)
    (same : EqualOn (ReadEffects.Footprint.complete s.layout prior.reads term s.entries) left.globals right.globals)
    (stores : Stores) :
    term.evaluate (s.evaluator right.globals) (s.state right stores) =
      term.evaluate (s.evaluator left.globals) (s.state left stores) := by
  rw [Scope.evaluator_with_caller s _ evaluationCaller, Scope.evaluator_with_caller s _ evaluationCaller, bodies]
  have agree := ReadEffects.Locality.complete_agrees (s.state left stores) s.layout evaluationCaller s.entries term
    valid leftFit rightFit shape actuals
    (show SharedAgreement _ ⟨left.globals, stores.frame⟩ ⟨right.globals, stores.frame⟩ from ⟨same, rfl⟩)
  simpa only [ReadEffects.Locality.state, Scope.state, input, inputValid] using agree

/-- Identical invocation locals and equal captured cells produce identical
initializer values, including nested calls. No initialized value or successful
evaluation is assumed by this comparison. -/
theorem Declaration.package_read_agrees {d : Declaration} {prior : Prefix} {schema : StateSchema}
    (shape : d.PackageShape prior) (valid : prior.Valid schema)
    {left right : Inputs} (leftFit : schema.Fits left.globals) (rightFit : schema.Fits right.globals)
    (input : right.input = left.input) (inputValid : right.valid = left.valid)
    (same : EqualOn (d.packageReads prior) left.globals right.globals) (stores : Stores) :
    d.read right stores = d.read left stores := by
  rcases d with ⟨site, scope, target, rhs⟩
  cases target with
  | integer index mutable domain =>
    have agree := scalar_read_agrees (term := .integer rhs) valid shape.bodies leftFit rightFit
      input inputValid shape.scalar shape.actuals same stores
    change (rhs.evaluate (scope.evaluator right.globals) (scope.state right stores)).map ScalarFunctions.Value.integer =
      (rhs.evaluate (scope.evaluator left.globals) (scope.state left stores)).map ScalarFunctions.Value.integer at agree
    change rhs.evaluate _ _ = rhs.evaluate _ _
    cases a : rhs.evaluate (scope.evaluator right.globals) (scope.state right stores) <;>
      cases b : rhs.evaluate (scope.evaluator left.globals) (scope.state left stores) <;>
      simp_all only [Option.map_none, Option.map_some, Option.some.injEq, ScalarFunctions.Value.integer.injEq, reduceCtorEq]
  | boolean index mutable =>
    have agree := scalar_read_agrees (term := .boolean rhs) valid shape.bodies leftFit rightFit
      input inputValid shape.scalar shape.actuals same stores
    change (rhs.evaluate (scope.evaluator right.globals) (scope.state right stores)).map ScalarFunctions.Value.boolean =
      (rhs.evaluate (scope.evaluator left.globals) (scope.state left stores)).map ScalarFunctions.Value.boolean at agree
    change rhs.evaluate _ _ = rhs.evaluate _ _
    cases a : rhs.evaluate (scope.evaluator right.globals) (scope.state right stores) <;>
      cases b : rhs.evaluate (scope.evaluator left.globals) (scope.state left stores) <;>
      simp_all only [Option.map_none, Option.map_some, Option.some.injEq, ScalarFunctions.Value.boolean.injEq, reduceCtorEq]
  | metadata => rfl
  | integerArray | booleanArray | text => exact False.elim shape.scalar

def packageInitializerReads (prior : Prefix) (rows : List Declaration) : List Cell :=
  rows.flatMap (fun row => row.packageReads prior)

/-- Declaration order carries the same newly computed local snapshots into
the next initializer. Package globals are an immutable input to this walk. -/
theorem package_initializers_agree {prior : Prefix} {schema : StateSchema}
    (valid : prior.Valid schema) {rows : List Declaration}
    (shapes : ∀ row ∈ rows, row.PackageShape prior)
    {left right : Inputs} (leftFit : schema.Fits left.globals) (rightFit : schema.Fits right.globals)
    (input : right.input = left.input) (inputValid : right.valid = left.valid)
    (same : EqualOn (packageInitializerReads prior rows) left.globals right.globals) (stores : Stores) :
    executeDeclarations right stores rows = executeDeclarations left stores rows := by
  induction rows generalizing stores with
  | nil => rfl
  | cons row rows ih =>
    have first := row.package_read_agrees (shapes row List.mem_cons_self) valid leftFit rightFit input inputValid
      (same.mono (fun cell member => List.mem_append_left _ member)) stores
    simp only [executeDeclarations, first, input]
    congr 1
    funext value
    split
    · exact ih (fun item member => shapes item (List.mem_cons_of_mem _ member))
        (same.mono (fun cell member => List.mem_append_right _ member)) _
    · rfl

end Silver.ScalarFunctions.Initializers
