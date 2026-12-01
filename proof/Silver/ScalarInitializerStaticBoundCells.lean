module

public import Silver.ScalarInitializerSourceFlow
public import Silver.ScalarArrayGrammarFrames

@[expose] public section

namespace Silver.ArrayBindings.InitializerCells.StaticBounds
open ScalarExpression Integer

/-- The native header and single-component association require a static
value. Both parse the original expression independently of the physical
interval array used for its evaluation. -/
def observed (result : Result) : Option Result :=
  if result.isStatic then some result else none

def summarize (names : ScalarExpression.Environment) (r : Ranges) : Option ScalarExpression.Parsed → Result
  | none => invalid
  | some value =>
    if value.after = 0 ∨ maxOperands < leaves value.expression then invalid else
      match value.expression.infer r with
      | none => invalid
      | some bounds => ⟨value.after, bounds, leaves value.expression, isStatic names value.expression⟩

private theorem original (names : ScalarExpression.Environment) (arrays : Table) (initials : Initials)
    (elaborating : Bool) (parsed : Option ScalarExpression.Parsed) :
    summarize names (viewRanges arrays.items initials elaborating (ScalarExpression.ranges names)) parsed =
      ArrayGrammar.summarize names arrays initials elaborating parsed := by
  cases parsed <;> rfl

private theorem noArray (names : ScalarExpression.Environment) (e : Integer.Expr) (static : isStatic names e = true) :
    e.hasArray = false := by
  induction e <;> simp_all [isStatic, Integer.Expr.hasArray]

/-- A parse that uses a component can yield different intervals or become
invalid with a different captured array. Neither result passes the static
header guard. A static original expression reads only resolved scalar
identities, where both range maps agree. -/
theorem same {text : Source} (names : ScalarExpression.Environment) (arrays : Table)
    (cells : Storage) (initials : Initials) (elaborating : Bool)
    {fuel p maskFirst maskAfter sign mode} (within : p ≤ text.length + 1) (count : names.length ≤ scalarLimit) :
    let parsed := ArrayGrammar.parseFuel fuel text p names arrays maskFirst maskAfter sign mode
    observed (summarize names (projectRanges arrays.items cells elaborating (ScalarExpression.ranges names)) parsed) =
      observed (ArrayGrammar.summarize names arrays initials elaborating parsed) := by
  dsimp only
  rw [← original]
  cases read : ArrayGrammar.parseFuel fuel text p names arrays maskFirst maskAfter sign mode with
  | none => rfl
  | some value =>
    simp only [summarize]
    split
    · rfl
    · by_cases fixed : isStatic names value.expression = true
      · have source := ArrayGrammar.parseFuel_source within read
        have accesses := source.noArray_readsOnly (noArray names _ fixed)
        have eqRanges := value.expression.infer_readsOnly
          (left := projectRanges arrays.items cells elaborating (ScalarExpression.ranges names))
          (right := viewRanges arrays.items initials elaborating (ScalarExpression.ranges names)) accesses (fun i low => by
          have small : i ≤ scalarLimit := Nat.le_trans low.2 count
          rw [projectRanges_scalar _ _ _ _ small, ← projectRanges_singletons, projectRanges_scalar _ _ _ _ small])
        rw [eqRanges]
      · have dynamic : isStatic names value.expression = false := by simpa using fixed
        cases value.expression.infer (projectRanges arrays.items cells elaborating (ScalarExpression.ranges names)) <;>
          cases value.expression.infer (viewRanges arrays.items initials elaborating (ScalarExpression.ranges names)) <;>
          simp [observed, invalid, dynamic]

end Silver.ArrayBindings.InitializerCells.StaticBounds
