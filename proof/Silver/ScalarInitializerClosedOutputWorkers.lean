module

public import Silver.ScalarInitializerClosedBodyWorkers

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.ClosedPhysical
open Predicate Compose Occurrence Occurrence.Mixed MainPhysical ConditionNative ConditionNative.Reached ApplicationPackages

/-- The native call reads the installed input frame and the source cursor of
this particular output row, with the original formal and empty array cells. -/
def OutputWorker (w : PhysicalWorkers) (file : OriginalFile) (readFrame : ParserState)
    (count : Nat) (cat : Visibility.Catalog) (row : OutputPrefix.Row) : Prop :=
  let c := nativeContext (procedurePrefixContext readFrame count)
  let inputs : Workers.Inputs := ⟨file.prefixBytes, c, ArrayBindings.InitializerCells.ofList [], cat, NativeInput.ordinary⟩
  NativeInput.implementation.eval (w.inputCalls file inputs (procedurePrefixFacts readFrame count))
    (procedurePrefixFormal row.formal) (OutputPrefix.inputStart file.prefixBytes row.frame) =
    NativeInput.parsedResult ⟨procedurePrefixContext readFrame count, cat, none⟩ row.input

theorem outputWorkers {file : OriginalFile} {readFrame count cat bodies lengths formals frame rows final w}
    (source : OutputPrefix.SourceAt file readFrame count cat bodies lengths formals frame rows final)
    (closed : (procedurePrefixContext readFrame count).hasArguments = false)
    (canonical : lengths = initializerLengths file.prefixBytes (procedurePrefixContext readFrame count))
    (workers : BodyWorkerFrame w file (nativeContext (procedurePrefixContext readFrame count)) cat bodies (procedurePrefixFacts readFrame count))
    (first : file.first ≤ frame.position) (bound : frame.position ≤ file.prefixBytes.length + 1) :
    ∀ row ∈ rows, OutputWorker w file readFrame count cat row := by
  induction source with
  | done => simp
  | skip _ _ _ ih => exact ih first bound
  | @output formal rest frame input next rows final _ _ step _ ih =>
    have newFirst : file.first ≤ next.position := step.position ▸ Nat.le_trans first (Nat.le_of_lt step.advances)
    have newBound : next.position ≤ file.prefixBytes.length + 1 := step.position ▸ fixedAfter_result_bound _ _ ";" false (by decide)
    refine List.forall_mem_cons.mpr ⟨?_, ih newFirst newBound⟩
    let p := OutputPrefix.inputStart file.prefixBytes frame
    have start := Nat.le_trans first (Nat.le_of_lt (step.input_started bound))
    have limit : p ≤ file.prefixBytes.length + 1 := fixedAfter_result_bound _ _ ":=" false (by decide)
    have returned := (workers NativeInput.ordinary (Or.inl ⟨rfl, rfl⟩) True.intro p start limit).2.2.2 (procedurePrefixFormal formal)
    rw [nativeContext_model _ closed, ← canonical] at returned
    have read := step.read
    dsimp only [OutputPrefix.readInput] at read
    rw [NativeInput.reached_projection limit, read] at returned
    exact returned

end Silver.ScalarFunctions.Initializers.ClosedPhysical
