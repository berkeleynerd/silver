module

public import Silver.ScalarCallOutputPrefixSequence

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix
open Predicate Compose PackageBindings

def Row.domain (readFrame : ParserState) (count : Nat) (row : Row) : ScalarType :=
  formalType (procedurePrefixFormal row.formal) (procedurePrefixContext readFrame count).arrayTypes

def schemas (readFrame : ParserState) (count : Nat) (static : Bodies) (rows : List Row) : List Obligation :=
  let ctx := procedurePrefixContext readFrame count
  rows.flatMap fun row => NativeInput.obligations row.input (callerAt ctx) static
    (ctx.flow (procedurePrefixFacts readFrame count)) (row.domain readFrame count)

/-- Every RHS reads the same invocation frame. Earlier output values are kept
in the result list and cannot become inputs to a later RHS. -/
def evaluate (readFrame : ParserState) (count : Nat) (bodies : Bodies) (state : State) :
    List Row → Option (List ScalarFunctions.Value)
  | [] => some []
  | row :: rows => do
    let value ← row.input.value.term.evaluate
      (evaluateAt (expressionActualOps (callerAt (procedurePrefixContext readFrame count))) row.input.value.nested bodies) state
    let rest ← evaluate readFrame count bodies state rows
    return value :: rest

theorem checked_evaluation {file : OriginalFile} {readFrame count static reached state rows}
    (sources : ∀ row ∈ rows,
      PayloadFacts file (callerAt (procedurePrefixContext readFrame count)) (inputStart file.prefixBytes row.frame) row.input ∧
      row.input.value.term.check (callerAt (procedurePrefixContext readFrame count))
        (checkAt (expressionActualOps (callerAt (procedurePrefixContext readFrame count))) row.input.value.nested static)
        ((procedurePrefixContext readFrame count).flow (procedurePrefixFacts readFrame count)) (row.domain readFrame count) = true)
    (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ flow, body.Sound ((callerAt (procedurePrefixContext readFrame count)).Allows flow))
    (allowed : (callerAt (procedurePrefixContext readFrame count)).Allows
      ((procedurePrefixContext readFrame count).flow (procedurePrefixFacts readFrame count)) state) :
    ∃ values, evaluate readFrame count reached state rows = some values ∧
      ArgumentsFit (rows.map (Row.domain readFrame count)) values := by
  induction rows with
  | nil => exact ⟨[], rfl, trivial⟩
  | cons row rows ih =>
    obtain ⟨original, checked⟩ := sources row (List.mem_cons_self ..)
    obtain ⟨value, evaluated, contained⟩ := NativeInput.checked_execution original checked same safe allowed
    obtain ⟨values, rest, fitting⟩ := ih (fun r h => sources r (List.mem_cons_of_mem _ h))
    exact ⟨value :: values, by simp only [evaluate, evaluated, rest]; rfl, contained, fitting⟩

/-- The original ordered prefix supplies complete expression/actual checks and
values in formal order, without allowing an earlier out result to be read. -/
theorem SourceAt.execution {file readFrame count catalog static lengths formals frame rows final}
    (source : SourceAt file readFrame count catalog static lengths formals frame rows final)
    (readers : let ctx := procedurePrefixContext readFrame count
      (reachedSource file ctx catalog ⟨0, 0⟩ (fun facts => ctx.flow facts) static lengths).Valid ctx (fun facts => ctx.flow facts) static)
    (started : file.first ≤ frame.position) (bounded : frame.position ≤ file.prefixBytes.length + 1)
    (compatible : let ctx := procedurePrefixContext readFrame count
      ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount (procedurePrefixFacts readFrame count))
    (within : (procedurePrefixFacts readFrame count).path.Bounded)
    (arrays : (procedurePrefixContext readFrame count).ArraysReady file.prefixBytes)
    {reached : Bodies} (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ flow, body.Sound ((callerAt (procedurePrefixContext readFrame count)).Allows flow))
    {state} (allowed : (callerAt (procedurePrefixContext readFrame count)).Allows
      ((procedurePrefixContext readFrame count).flow (procedurePrefixFacts readFrame count)) state) :
    discharged (schemas readFrame count static rows) = true ∧
      ∃ values, evaluate readFrame count reached state rows = some values ∧
        ArgumentsFit (rows.map (Row.domain readFrame count)) values := by
  have checked := source.checks readers started bounded compatible within arrays
  constructor
  · apply List.all_eq_true.mpr
    intro obligation member
    obtain ⟨row, present, contained⟩ := List.mem_flatMap.mp member
    exact List.all_eq_true.mp (checked row present).2.2.2 obligation contained
  · exact checked_evaluation (fun row present => ⟨(checked row present).2.1, (checked row present).2.2.1⟩)
      same safe allowed

end Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix
