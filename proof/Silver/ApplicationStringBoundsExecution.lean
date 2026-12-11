module

public import Silver.ApplicationExecution
public import Silver.PredicateStringActualExecution

@[expose] public section

namespace Silver.Applications
open Bindings Compose Predicate
open ScalarFunctions (Frame)

/-- Follow the same restored binder and successor stores as executeIterations. -/
def IterationsActualBoundsSafe (step : Frame → Values → Integer.Store → Boolean.Store → Int → Execution)
    (safe : Frame → Values → Integer.Store → Boolean.Store → Int → Prop) :
    Frame → Values → Integer.Store → Boolean.Store → List Int → Prop
  | _, _, _, _, [] => True
  | globals, values, integers, booleans, index :: rest =>
      let first := step globals values integers booleans index
      safe globals values integers booleans index ∧
        IterationsActualBoundsSafe step safe first.globals first.values first.integers first.booleans rest

mutual
  /-- Assigning a fixed String slides into its initialized target bounds. Each
  reached expression uses the header-created bounds store and current values.
  Calls and recursive statements use the current package frame. -/
  def StatementActualBoundsSafe (environment : Environment) (globals : Frame)
      (bounds : BoundsStore) (names : Compose.BindingEnvironment) (input : Source) (valid : Bool)
      (values : Values) (item : Predicate.Statement) (integers : Integer.Store) (booleans : Boolean.Store) : Prop :=
    match item with
    | .choice condition yes no =>
        condition.ActualBoundsSafe bounds names values input valid integers booleans ∧
          if condition.evaluate values input valid integers booleans then
            StatementsActualBoundsSafe environment globals bounds names input valid values yes integers booleans
          else
            StatementsActualBoundsSafe environment globals bounds names input valid values no integers booleans
    | .forLoop index reverse lower upper body =>
        IterationsActualBoundsSafe
          (fun shared current scalars flags value =>
            (executeStatements environment shared input valid current body
              (Integer.put scalars index value) flags).restoreIndex index scalars)
          (fun shared current scalars flags value =>
            StatementsActualBoundsSafe environment shared bounds names input valid current body
              (Integer.put scalars index value) flags)
          globals values integers booleans (Integer.iterationValues reverse (lower.evaluate integers) (upper.evaluate integers))
    | .arrayLoop index reverse array body =>
        IterationsActualBoundsSafe
          (fun shared current scalars flags component =>
            (executeStatements environment shared input valid current body
              (Integer.put scalars index (array.project scalars component)) flags).restoreIndex index scalars)
          (fun shared current scalars flags component =>
            StatementsActualBoundsSafe environment shared bounds names input valid current body
              (Integer.put scalars index (array.project scalars component)) flags)
          globals values integers booleans (Integer.iterationValues reverse array.bounds.lower array.bounds.upper)
    | item => item.ActualBoundsSafe bounds names input valid values integers booleans
        (environment.functionsAt globals) (environment.proceduresAt ⟨input, valid⟩ globals)
  termination_by sizeOf item

  def StatementsActualBoundsSafe (environment : Environment) (globals : Frame)
      (bounds : BoundsStore) (names : Compose.BindingEnvironment) (input : Source) (valid : Bool)
      (values : Values) (items : List Predicate.Statement) (integers : Integer.Store) (booleans : Boolean.Store) : Prop :=
    match items with
    | [] => True
    | item :: rest =>
        let first := executeStatement environment globals input valid values item integers booleans
        StatementActualBoundsSafe environment globals bounds names input valid values item integers booleans ∧
          StatementsActualBoundsSafe environment first.globals bounds names input valid first.values rest
            first.integers first.booleans
  termination_by sizeOf items
end

end Silver.Applications
