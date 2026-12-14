module

public import Silver.ProtectedEmission
public import Silver.ProtectedApplicationExecution

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver

/-- The same two programs select the source and the operations. Assess
uses the directory of the current invocation. Its resolved return flows
into the Main context examined by Read_Proof. -/
structure ReportProgram where
  driver : Gate.Program
  assessment : Assess.Program

def reportProgram : ReportProgram := ⟨Gate.program, Assess.program⟩

def ReportProgram.original (p : ReportProgram) : Prop :=
  Source.driver = String.ofList (driverWith p.driver) ∧
  Source.assessmentBody = String.ofList p.assessment.render ∧
  Source.assessment = String.ofList receiptSource ∧
  Source.applicationReportMetadata = String.ofList metadataSource ∧
  Source.applicationReportMetadataBody = String.ofList Why.metadataBodySource

theorem report_original : reportProgram.original :=
  ⟨driver_exact, Assess.body_exact, receipt_exact, metadata_exact, Why.metadata_body_exact⟩

/-- The options project the three assessment results. A failed unit or
model read cannot satisfy the Complete_Units and Model_Checked guards.
On success Assessment reads the fields of the receipt just computed. -/
def ReportProgram.answer (p : ReportProgram) (pair : Assess.PairReader)
    (model : Assess.ModelReader) (unit : Job) (dir : Assess.Directory) : Option Bool :=
  (p.assessment.execute pair model unit dir).bind (Receipt.assessment unit.analysis)

/-- Conditional on the independent report policy's read, size and
completeness flags, the assessed decision is precisely the value passed
to that policy. This includes a failed return for every combination of
flags that fails either of Compile's two Main guards. -/
def ReportProgram.throughMain (p : ReportProgram) (pair : Assess.PairReader)
    (model : Assess.ModelReader) (unit : Job) (dir : Assess.Directory) (ceiling : Bool) : Prop :=
  ∀ report : Option Bool → Gate.Flags,
    p.driver.execute unit (p.answer pair model unit dir) report =
      let flags := report (some ceiling)
      if flags.read && !flags.tooLong && flags.complete then
        .ok ⟨some ceiling, some (some ceiling), flags⟩
      else .error .report

variable {unit : Job} {dir : Assess.Directory} {pair : Assess.PairReader}
  {model : Assess.ModelReader}

theorem report_decided {r : Receipt} {ceiling : Bool}
    (selected : mode unit.analysis = true)
    (read : Assess.program.execute pair model unit dir = some r)
    (resolved : Receipt.assessment unit.analysis r = some ceiling) :
    reportProgram.answer pair model unit dir = some ceiling ∧
    reportProgram.throughMain pair model unit dir ceiling := by
  have answer : reportProgram.answer pair model unit dir = some ceiling := by
    change (Assess.program.execute pair model unit dir).bind _ = _
    rw [read]
    exact resolved
  refine ⟨answer, fun report => ?_⟩
  rw [answer]
  exact Gate.decided selected ceiling report

theorem report_unresolved (selected : mode unit.analysis = true)
    (unresolved : reportProgram.answer pair model unit dir = none) (report : Option Bool → Gate.Flags) :
    reportProgram.driver.execute unit (reportProgram.answer pair model unit dir) report =
      .error .assessment := by
  rw [unresolved]
  exact Gate.unresolved selected report

theorem report_ordinary {ctx : Context} {sources : ApplicationUnits.Bundle} {host : Host}
    (reading : Reading ctx sources) (ordinary : mode (job host reading).analysis = false) :
    reportProgram.throughMain pair model (job host reading) dir false := by
  have absent : reading.metadata.protectedObject = {} := by
    apply Classical.byContradiction
    intro present
    have nonzero := (owner_present reading).mpr present
    change mode (ctx.answer sources reading.represented) = false at ordinary
    simp only [mode, reading.accepted, Bool.true_and, Bool.eq_false_iff] at ordinary
    exact ordinary (decide_eq_true nonzero)
  exact fun report => Gate.ordinary ordinary absent _ report

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver
