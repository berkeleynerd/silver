module

public import Silver.ScalarWorkerDeclarationCalls

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached

def routineFrame (file : OriginalFile) (c : ParseContext) (catalog : Visibility.Catalog) (facts : ActiveFlow) : OperandFrame file :=
  ⟨ClosedPhysical.nativeContext c, ArrayBindings.InitializerCells.ofList [], catalog, NativeInput.ordinary, facts, c.flow,
    CatalogDeclarations.lookup catalog c.arrayTypes, initializerLengths file.prefixBytes c⟩

private theorem input_eq {lib : PhysicalLibrary} {file c catalog facts}
    (closed : c.hasArguments = false) (frame : (routineFrame file c catalog facts).Agreement lib)
    {p} (position : Position file p) (formal : FunctionBindings.Formal) :
    NativeInput.implementation.eval (lib.inputCalls file (routineInputs file.prefixBytes c catalog) facts) formal p =
      NativeInput.implementation.eval
        (NativeInput.callsAt file c catalog NativeInput.ordinary facts c.flow (CatalogDeclarations.lookup catalog c.arrayTypes)
          (initializerLengths file.prefixBytes c)) formal p := by
  have read := (frame.atPosition position).2.2 formal
  change _ = NativeInput.implementation.eval
    (NativeInput.callsAt file (ClosedPhysical.nativeContext c).model catalog _ facts c.flow _ _) formal p at read
  rw [ClosedPhysical.nativeContext_model c closed] at read
  exact read

private theorem originalFile (file : OriginalFile) : CatalogOperands.fileAt file file.prefixBytes = file :=
  ite_eq_left rfl

attribute [local irreducible] NativeInput.callsAt NativeInput.implementation

theorem returned_eq {lib : PhysicalLibrary} {file c catalog} (scan : BodyScan) (mark : FunctionTypeResult)
    (closed : c.hasArguments = false) (frame : (routineFrame file c catalog scan.facts).Agreement lib)
    (entered : Position file scan.position) :
    returned lib.toPhysicalWorkers file file.prefixBytes c scan mark catalog =
      ClosedPhysical.returned file file.prefixBytes c scan mark catalog := by
  have read := input_eq closed frame (entered.token "return" true (by decide)) (RoutineReturn.formal mark)
  dsimp only [returned, ClosedPhysical.returned]
  rw [originalFile file]
  simp only [RoutineReturn.native, RoutineReturn.implementation, RoutineReturn.Tree.eval]
  rw [read]

theorem expression_eq {lib : PhysicalLibrary} {file c catalog} (p : Nat) (mark : FunctionTypeResult)
    (closed : c.hasArguments = false)
    (frame : (routineFrame file c catalog (ActiveFlow.initial c.scalarNames (Predicate.initialFacts c.hasArguments))).Agreement lib)
    (entered : Position file p) :
    expression lib.toPhysicalWorkers file file.prefixBytes c p mark catalog =
      MainPhysical.expression file file.prefixBytes c p mark catalog := by
  have read := input_eq closed frame (entered.token "(" false (by decide)) (RoutineReturn.formal mark)
  dsimp only [expression, MainPhysical.expression]
  rw [originalFile file]
  simp only [ExpressionFunctions.NativeBody.implementation, ExpressionFunctions.NativeBody.Tree.eval]
  rw [read]

private theorem outputStep_eq {lib : PhysicalLibrary} {file readFrame current count catalog}
    (closed : (procedurePrefixContext readFrame count).hasArguments = false)
    (frame : (routineFrame file (procedurePrefixContext readFrame count) catalog (procedurePrefixFacts readFrame count)).Agreement lib)
    (entered : Position file current.position) (formal : ProcedureBindings.Formal) :
    let c := procedurePrefixContext readFrame count
    outputStep lib.toPhysicalWorkers file readFrame current formal count catalog =
      OutputPrefix.nativeStep file readFrame current formal count catalog
        (CatalogDeclarations.lookup catalog c.arrayTypes) (initializerLengths file.prefixBytes c) := by
  apply congrArg (OutputPrefix.finish file.prefixBytes current formal)
  exact input_eq closed frame (entered.afterName.token ":=" false (by decide)) (procedurePrefixFormal formal)

/-- A failed output row or delimiter stops both prefixes. Only a successful
original row is used to carry cursor bounds into the next comparison. -/
theorem outputRun_eq {lib : PhysicalLibrary} {file readFrame count catalog}
    (closed : (procedurePrefixContext readFrame count).hasArguments = false)
    (frame : (routineFrame file (procedurePrefixContext readFrame count) catalog (procedurePrefixFacts readFrame count)).Agreement lib)
    (formals : List ProcedureBindings.Formal) (current : ParserState) (entered : Position file current.position) :
    let c := procedurePrefixContext readFrame count
    outputRun lib.toPhysicalWorkers file readFrame count catalog formals current =
      OutputPrefix.run file readFrame count catalog (CatalogDeclarations.lookup catalog c.arrayTypes)
        (initializerLengths file.prefixBytes c) formals current := by
  let c := procedurePrefixContext readFrame count
  let bodies := CatalogDeclarations.lookup catalog c.arrayTypes
  let lengths := initializerLengths file.prefixBytes c
  change outputRun lib.toPhysicalWorkers file readFrame count catalog formals current =
    OutputPrefix.run file readFrame count catalog bodies lengths formals current
  induction formals generalizing current with
  | nil => rfl
  | cons formal rest ih =>
    let physical := outputRun lib.toPhysicalWorkers file readFrame count catalog rest
    let original := OutputPrefix.run file readFrame count catalog bodies lengths rest
    let next := OutputPrefix.nativeStep file readFrame current formal count catalog bodies lengths
    change (if current.position = 0 then invalidState else if formal.mode ≠ .output then physical current
        else physical (outputStep lib.toPhysicalWorkers file readFrame current formal count catalog)) =
      (if current.position = 0 then invalidState else if formal.mode ≠ .output then original current else original next)
    by_cases zero : current.position = 0
    · simp only [zero, ↓reduceIte]
    simp only [ite_eq_right zero]
    by_cases skip : formal.mode ≠ .output
    · simpa only [ite_eq_left skip] using ih current entered
    simp only [ite_eq_right skip]
    have same : outputStep lib.toPhysicalWorkers file readFrame current formal count catalog = next :=
      outputStep_eq closed frame entered formal
    rw [same]
    apply ih
    by_cases bad : next.position = 0
    · exact Or.inl bad
    obtain ⟨value, parsed⟩ := OutputPrefix.nativeStep_source bad
    have first : file.first ≤ current.position := (entered.resolve_left zero).1
    rw [parsed.position]
    exact Or.inr ⟨Nat.le_trans first (Nat.le_of_lt parsed.advances), fixedAfter_result_bound _ _ ";" false (by decide)⟩

theorem outputs_eq {lib : PhysicalLibrary} {file readFrame count catalog}
    (closed : (procedurePrefixContext readFrame count).hasArguments = false)
    (frame : (routineFrame file (procedurePrefixContext readFrame count) catalog (procedurePrefixFacts readFrame count)).Agreement lib)
    (entered : Position file readFrame.position) (first : 0 < readFrame.firstProcedureParameter) :
    outputs lib.toPhysicalWorkers file file.prefixBytes readFrame count catalog =
      ClosedPhysical.outputs file file.prefixBytes readFrame count catalog := by
  dsimp only [outputs, ClosedPhysical.outputs]
  rw [originalFile file, OutputPrefix.prefix_eq_run _ _ _ _ _ _ first]
  exact outputRun_eq closed frame _ _ entered

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
