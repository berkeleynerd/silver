module

public import Silver.LocalInputDispatch
public import Silver.LocalInputSourceTree
public import Silver.StaticTaskPolicySource
public import Silver.LocalInputToolsAssurance
public import Silver.LocalInputRequests

@[expose] public section
noncomputable section

namespace Silver.LocalInput.Original
open ScalarFunctions.Initializers ScalarFunctions.Initializers.MainPhysical
open ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver.Interactive

/-- The driver calls the previous forms first. It only prepares the
reader library after the qualified child context has been accepted. -/
def calls (workers : PhysicalWorkers) : Calls :=
  ⟨Silver.accepts, fun text => (WorkerScanner.singleResults workers text).accepts, Scanner.analyze⟩

def context (host : Host) : Tools.Context Interactive.Job where
  decode := Scanner.decode
  valid := fun h => (Scanner.decoded h).2.1
  prepare := fun text _ _ => prepare host text (Scanner.analyze text).2
  original := fun unit => unit.main.2
  unchanged := fun _ _ _ => rfl

variable {text : Source} (workers : PhysicalWorkers)
    (execution : PhysicalSource.Execution Silver.Source.outputBodyTokens workers)
    (contracts : PhysicalSource.NativeContracts Silver.Source.outputBodyTokens workers)

include execution contracts
theorem select_iff (uses : Bool) :
    Interactive.route.eval (calls workers) text = .input uses ↔
      ∃ p, Scanner.Reading text p ∧ p.body.outputs = uses := by
  rw [Interactive.selected]
  constructor
  · intro ok
    have eq : Scanner.analyze text = (true, uses) := ok.2.2
    obtain ⟨p, decodes⟩ := Scanner.accepted_iff.mp (congrArg Prod.fst eq)
    exact ⟨p, Scanner.reading_iff.mpr decodes,
      (Scanner.decoded decodes).2.2.symm.trans (congrArg Prod.snd eq)⟩
  · rintro ⟨p, read, rfl⟩
    have decoded := Scanner.reading_iff.mp read
    obtain ⟨headMatch, _, output⟩ := Scanner.decoded decoded
    have prior := headMatch.noOrdinary workers execution contracts
    simp only [WorkerScanner.singleAccepts, headMatch.noNull, Bool.false_eq_true, ↓reduceIte] at prior
    exact ⟨headMatch.noNull, prior, Prod.ext (Scanner.accepted_iff.mpr ⟨_, decoded⟩) output⟩

/-- The same physical bytes determine the package lookup, selector,
output inventory, generated commands, library snapshots and every
generated obligation. No CLI argument enters this job. -/
structure Bound (host : Host) (text : Source) (p : Program) (unit : Interactive.Job) : Prop where
  driver : Source.driver = String.ofList driverSource
  metadata : Source.applicationReportMetadata = String.ofList metadataSource
  checkedRuntime : Runtime.CheckedSource
  table : Source.inputReportsSpec = String.ofList Policy.Table.specification
  classifiers : Source.applicationPolicyBody = Packages.ProtectedObjects.StaticTasks.Policy.sharedPolicy
  model : Tools.Contract (context host) (Tools.modelTools (context host))
  original : Scanner.Reading text p
  unique : ∀ q, Scanner.Reading text q → p = q
  valid : p.Valid
  first : CurrentSource.SingleSourceChecks
  lookup : ∀ prior, ApplicationPackageImport.Native.execute
    (ApplicationPackageImport.importedCalls ApplicationPackageOriginal.Actual.ModelLibraries.shared
      Output.Expressions.modelPrimitives) (text.length + 2) prior text = some []
  chosen : Interactive.route.eval (calls workers) text = .input p.body.outputs
  dependencies : Credit unit
  publish : ∀ ok, .publish ∈ Interactive.succeeded ok (Interactive.trace unit) ↔ ∀ req ∈ Interactive.trace unit, ok req = true
  snapshots : unit = prepare host text p.body.outputs
  files : unit.main = ("main.adb", text) ∧ unit.libraries =
      runtime ++ [("silver_io-input.ads", Source.inputSpec), ("silver_io-input.adb", Source.inputBody),
        ("silver_input_libc.ads", Source.inputLibcSpec)] ∧
    unit.project = ("program.gpr", (projectSources.interactive host ++ naming.interactive host) ++
      ("" ++ compiler.interactive host)) ∧
    unit.prove = proofCommand.interactive host ∧ unit.build = buildCommand.interactive host

variable {host : Host} {Artifact : Type} {tools : Tools.Operations Interactive.Job Artifact}

theorem bound (reading : Tools.Reading (context host) text) :
    Bound workers host text reading.program reading.job := by
  have decoded : Scanner.decode text = some reading.program := reading.selected
  have original := Scanner.reading_iff.mpr decoded
  obtain ⟨headMatch, valid, output⟩ := Scanner.decoded decoded
  have same : reading.job = prepare host text reading.program.body.outputs := by
    change prepare host text (Scanner.analyze text).2 = _
    rw [output]
  have selected := (select_iff workers execution contracts _).mpr ⟨_, original, rfl⟩
  exact ⟨driver_exact, metadata_exact, Runtime.checked_source, Policy.Table.spec_exact,
    Packages.ProtectedObjects.StaticTasks.Policy.shared_exact, Tools.model_contract _, original,
    fun _ h => Scanner.unique original h, valid, CurrentSource.single_source_checks, headMatch.noSibling,
    selected,
    credit _, fun ok => publish_iff ok _, same,
    by rw [same]; exact Interactive.files host text reading.program.body.outputs⟩

theorem completed (contract : Tools.Contract (context host) tools) {unit generated artifact steps}
    (ran : Tools.Run tools unit generated artifact steps) :
    ∃ reading : Tools.Reading (context host) unit.main.2,
      Bound workers host unit.main.2 reading.program unit ∧ unit = reading.job ∧
      Tools.Execution tools reading artifact steps := by
  obtain ⟨reading, same, proof⟩ := ran.from_original contract
  have selected := bound workers execution contracts reading
  exact ⟨reading, Eq.mp (congrArg (Bound workers host unit.main.2 reading.program) same.symm) selected,
    same, proof⟩

end Silver.LocalInput.Original
