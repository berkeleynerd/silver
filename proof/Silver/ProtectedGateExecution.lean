module

public import Silver.ProtectedEmission
public import Silver.ProtectedApplicationExecution

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver

/-- The source index covers the driver, the receipt package and the
application metadata used by the two readers. -/
structure ReportSource where
  driver : String
  body : String
  spec : String
  metadata : String
  metadataBody : String

def original : ReportSource :=
  ⟨Source.driver, Source.assessmentBody, Source.assessment,
    Source.applicationReportMetadata, Source.applicationReportMetadataBody⟩

structure ReportProgram where
  driver : Gate.Program
  assessment : Assess.Program

def reportProgram : ReportProgram := ⟨Gate.program, Assess.program⟩

def ReportProgram.render (p : ReportProgram) : ReportSource :=
  ⟨String.ofList (driverWith p.driver), String.ofList p.assessment.render,
    String.ofList receiptSource, String.ofList metadataSource, String.ofList Why.metadataBodySource⟩

theorem report_original : original = reportProgram.render := by
  unfold original
  rw [driver_exact, Assess.body_exact, receipt_exact, metadata_exact, Why.metadata_body_exact]
  rfl

/-- The compiled call returns Assessment on the final record, including
on a failed check. The callback takes the actual selected operands. -/
def ReportProgram.answer (p : ReportProgram) (dir : Assess.Directory) (unit : Job) : Option Bool :=
  Receipt.assessment unit.analysis (p.assessment.lastReceipt unit dir)

def ReportProgram.observation (p : ReportProgram) (unit : Job) (dir : Assess.Directory) : Option Receipt :=
  if mode unit.analysis then some (p.assessment.lastReceipt unit dir) else none

/-- Interpret a protected or ordinary Main gate at its rendered source.
The result records the conditional call's final receipt and the decision
handed to the independent raw-report checks. No caller supplies a success
premise about either Silver reader. -/
inductive Runs (unit : Job) (dir : Assess.Directory) (report : Option Bool → Gate.Flags) :
    ReportSource → Option Receipt → Except Gate.Failure Gate.Frame → Prop
  | execute (p : ReportProgram) :
      Runs unit dir report p.render (p.observation unit dir)
        (p.driver.execute unit (p.answer dir) report)

/-- The report outcome is parametric even when the application producer
is faithful. It includes the early exit for every failing combination. -/
def ThroughMain (unit : Job) (dir : Assess.Directory) (seen : Option Receipt) (ceiling : Bool) : Prop :=
  ∀ report : Option Bool → Gate.Flags,
    Runs unit dir report original seen
      (let flags := report (some ceiling)
       if flags.read && !flags.tooLong && flags.complete then
         .ok ⟨some ceiling, some (some ceiling), flags⟩
       else .error .report)

variable {unit : Job} {dir : Assess.Directory}

theorem report_decided {r : Receipt} {ceiling : Bool}
    (selected : mode unit.analysis = true)
    (read : Assess.program.lastReceipt unit dir = r)
    (resolved : Receipt.assessment unit.analysis r = some ceiling) :
    ThroughMain unit dir (some r) ceiling := by
  have answer : reportProgram.answer dir unit = some ceiling := by
    change Receipt.assessment unit.analysis (Assess.program.lastReceipt unit dir) = _
    rw [read, resolved]
  intro report
  have run := Runs.execute (unit := unit) (dir := dir) (report := report) reportProgram
  have seen : reportProgram.observation unit dir = some r := by
    rw [ReportProgram.observation, ite_eq_left selected, ← read]
    rfl
  rw [← report_original, seen] at run
  change Runs _ _ _ _ _ (Gate.program.execute unit (reportProgram.answer dir) report) at run
  rw [Gate.decided selected ceiling answer report] at run
  exact run

theorem report_unresolved (selected : mode unit.analysis = true)
    (unresolved : reportProgram.answer dir unit = none) (report : Option Bool → Gate.Flags) :
    Runs unit dir report original (some (Assess.program.lastReceipt unit dir)) (.error .assessment) := by
  have run := Runs.execute (unit := unit) (dir := dir) (report := report) reportProgram
  rw [← report_original, ReportProgram.observation, ite_eq_left selected] at run
  change Runs _ _ _ _ _ (Gate.program.execute unit (reportProgram.answer dir) report) at run
  rw [Gate.unresolved selected unresolved report] at run
  exact run

theorem report_failed (selected : mode unit.analysis = true)
    (failure : Assess.checked (Assess.program.lastReceipt unit dir) = none)
    (report : Option Bool → Gate.Flags) :
    Runs unit dir report original (some (Assess.program.lastReceipt unit dir)) (.error .assessment) :=
  report_unresolved selected (Assess.failed_unresolved unit failure) report

theorem report_ordinary {ctx : Context} {sources : ApplicationUnits.Bundle} {host : Host}
    (reading : Reading ctx sources) (ordinary : mode (job host reading).analysis = false) :
    ThroughMain (job host reading) dir none false := by
  have absent : reading.metadata.protectedObject = {} := by
    apply Classical.byContradiction
    intro present
    have nonzero := (owner_present reading).mpr present
    change mode (ctx.answer sources reading.represented) = false at ordinary
    simp only [mode, reading.accepted, Bool.true_and, Bool.eq_false_iff] at ordinary
    exact ordinary (decide_eq_true nonzero)
  intro report
  have run := Runs.execute (unit := job host reading) (dir := dir) (report := report) reportProgram
  simp only [← report_original, ReportProgram.observation, ordinary, Bool.false_eq_true, ↓reduceIte] at run
  change Runs _ _ _ _ _ (Gate.program.execute (job host reading) (reportProgram.answer dir) report) at run
  rw [Gate.ordinary ordinary absent (reportProgram.answer dir) report] at run
  exact run

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver
