module

public import Silver.ScalarCallOutputPrefixExecution
public import Silver.ScalarCallStatementRuntime

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix
open Compose Packages

def Row.valueIn (frame : ParserState) (count : Nat) (bodies : Bodies) (row : Row) (s : State) :=
  row.input.value.term.evaluate
    (evaluateAt (expressionActualOps (callerAt (procedurePrefixContext frame count))) row.input.value.nested bodies) s

def writeLocal (s : Statements.Runtime) (cell : Cell) (value : ScalarFunctions.Value) : Statements.Runtime :=
  {s with shared := s.shared.write (.local cell) value}

/-- Each ordinary source assignment reads the running invocation, writes its named
formal immediately, and passes that store to the following source assignment. -/
def execute (frame : ParserState) (count : Nat) (bodies : Bodies) (layout : FrameLayout) (target : Row → Cell) :
    List Row → Statements.Runtime → Option Statements.Runtime
  | [], s => some s
  | row :: rows, s => do
    let value ← row.valueIn frame count bodies (s.state layout)
    execute frame count bodies layout target rows (writeLocal s (target row) value)

def install (target : Row → Cell) : List Row → List ScalarFunctions.Value → Statements.Runtime → Statements.Runtime
  | row :: rows, value :: values, s => install target rows values (writeLocal s (target row) value)
  | _, _, s => s

private theorem evaluate_congr (frame : ParserState) (count : Nat) (bodies : Bodies)
    (rows : List Row) (left right : State)
    (same : ∀ row ∈ rows, row.valueIn frame count bodies left = row.valueIn frame count bodies right) :
    evaluate frame count bodies left rows = evaluate frame count bodies right rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    change (do let v ← row.valueIn frame count bodies left; let vs ← evaluate frame count bodies left rows; pure (v :: vs)) = _
    rw [same row List.mem_cons_self, ih (fun r h => same r (List.mem_cons_of_mem _ h))]
    rfl

/-- A write/read commutation law for the actual source rows lifts to equality of
the complete body-entry runtime. The two source adapters prove the law from their
respective native binding layouts. -/
theorem execute_eq_evaluate (frame : ParserState) (count : Nat) (bodies : Bodies) (layout : FrameLayout)
    (target : Row → Cell) (rows : List Row) (s : Statements.Runtime)
    (apart : ∀ written ∈ rows, ∀ rhs ∈ rows, ∀ (runtime : Statements.Runtime) value,
      rhs.valueIn frame count bodies ((writeLocal runtime (target written) value).state layout) =
      rhs.valueIn frame count bodies (runtime.state layout)) :
    execute frame count bodies layout target rows s =
      (evaluate frame count bodies (s.state layout) rows).map (fun values => install target rows values s) := by
  induction rows generalizing s with
  | nil => rfl
  | cons row rows ih =>
    have rest := fun (value : ScalarFunctions.Value) => ih (writeLocal s (target row) value)
      (fun a ha b hb => apart a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    have same := fun value => evaluate_congr frame count bodies rows
      ((writeLocal s (target row) value).state layout) (s.state layout)
      (fun rhs member => apart row List.mem_cons_self rhs (List.mem_cons_of_mem _ member) s value)
    simp only [execute, evaluate, ← Row.valueIn.eq_def]
    cases head : row.valueIn frame count bodies (s.state layout) with
    | none => rfl
    | some value =>
      simp only [Bind.bind, Option.bind_some, rest, same]
      cases evaluate frame count bodies (s.state layout) rows <;> rfl

end Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix
