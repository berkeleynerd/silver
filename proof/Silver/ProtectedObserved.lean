module

public import Silver.ProtectedEmission
public import Silver.ProtectedApplicationExecution

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Packages.ProtectedObjects.Locking
variable {ctx : Context} {sources : ApplicationUnits.Bundle} {host : Driver.Host}
  {Artifact : Type} {tools : Tools Artifact}

namespace Driver

/-- The external producer supplies normalized report identities and its
actual file directory. It supplies no Silver receipt, success flags, or
scanner masks. The remaining raw report policy is checked separately. -/
structure Packet where
  packagePath : String
  mainPath : String
  routines : List Entity
  packageCeiling : List Ceiling
  mainCeiling : List Ceiling
  runtime : List (String × String)
  directory : Assess.Directory

def Packet.receipt (packet : Packet) (unit : Job) : Receipt :=
  if mode unit.analysis then
    (Assess.read unit packet.directory).getD (Ali.Graph.receipt {})
  else Ali.Graph.receipt {}

def Packet.evidence (packet : Packet) (unit : Job) : Evidence :=
  ⟨packet.packagePath, packet.mainPath, packet.routines, packet.packageCeiling,
    packet.mainCeiling, packet.receipt unit, packet.runtime⟩

structure Emitted (host : Host) (reading : Reading ctx sources) (packet : Packet) : Prop where
  packagePath : packet.packagePath = packageReportPath (job host reading)
  mainPath : packet.mainPath = mainReportPath
  routines : packet.routines = reading.metadata.routines.map entity
  packageCeiling : packet.packageCeiling = []
  ordinary : mode (job host reading).analysis = false → packet.mainCeiling = []
  protectedReport : mode (job host reading).analysis = true → ∃ exports ceiling,
    Assess.Translation host reading packet.directory exports ceiling ∧
    packet.mainCeiling = ceilingRows reading.metadata ceiling
  runtime : packet.runtime = (job host reading).libraries

/-- This strengthens the intermediate guard interface. In particular,
every retained direct protected call has a locking row even when the
report itself did not claim a ceiling. -/
structure Decoded (host : Host) (reading : Reading ctx sources) (packet : Packet) : Prop where
  body : Source.assessmentBody = String.ofList Assess.source
  metadata : Source.applicationReportMetadataBody = String.ofList Why.metadataBodySource
  result : let unit := job host reading
           Faithful unit (packet.evidence unit) reading.acquisitionEdge
  extracted : let unit := job host reading
              mode unit.analysis = true →
                Assess.read unit packet.directory = some (packet.receipt unit) ∧
                ∀ caller id, (packet.receipt unit).calls caller id = true →
                  holds reading.metadata (.routine id) = true → (packet.receipt unit).locks caller = true

theorem Emitted.decode {reading : Reading ctx sources} {packet : Packet}
    (emitted : Emitted host reading packet) : Decoded host reading packet := by
  let unit := job host reading
  have physical (selected : mode unit.analysis = true) :
      Assess.read unit packet.directory = some (packet.receipt unit) ∧
      Receipt.Producer unit.analysis (packet.receipt unit) ∧
      Receipt.Written reading.metadata (packet.receipt unit) reading.acquisitionEdge ∧
      packet.mainCeiling = ceilingRows reading.metadata (packet.receipt unit).modelCeiling ∧
      ∀ caller id, (packet.receipt unit).calls caller id = true →
        holds reading.metadata (.routine id) = true → (packet.receipt unit).locks caller = true := by
    obtain ⟨exports, ceiling, translated, names⟩ := emitted.protectedReport selected
    obtain ⟨read, produced, written⟩ := translated.decoded selected
    have computed : packet.receipt unit = Assess.finished exports.receipt ceiling := by
      unfold Packet.receipt
      rw [ite_eq_left selected, read]
      rfl
    rw [computed]
    exact ⟨read, produced, written, names, translated.layout.locked⟩
  refine ⟨Assess.body_exact, Why.metadata_body_exact, ?_, ?_⟩
  · refine ⟨emitted.packagePath, emitted.mainPath, emitted.routines, emitted.packageCeiling,
      emitted.ordinary, ?_, emitted.runtime⟩
    intro selected
    obtain ⟨_, produced, written, names, _⟩ := physical selected
    exact ⟨produced, written, names⟩
  · intro _ selected
    obtain ⟨read, _, _, _, locked⟩ := physical selected
    exact ⟨read, locked⟩

/-- A file observation belongs to the proof invocation with this job,
generated work and step index. The external relation describes what
GNAT emitted. It does not mention acceptance by a Silver consumer. -/
structure Producer (ctx : Context) (host : Host) (tools : Tools Artifact)
    (issued : Job → Generated → Nat → Packet → Prop) : Prop where
  produces : ∀ unit output n, tools.prove unit output n → ∃ packet, issued unit output n packet
  faithful : ∀ {sources} (reading : Reading ctx sources) output n packet,
    issued (job host reading) output n packet → Emitted host reading packet

end Driver

/-- The route, including the projected protected guard, runs on the
packet produced by the very proof supplying the execution. Independent
native checks on raw reports and publication I/O remain separate. -/
def Observed (host : Driver.Host) (tools : Tools Artifact) (reading : Reading ctx sources)
    (artifact : Artifact) (steps : Nat) : Prop :=
  let unit := Driver.job host reading
  ∀ {issued}, Driver.Producer ctx host tools issued → ∀ {workspace}, Driver.Stable unit workspace →
    ∃ output p g proofSteps l b packet,
      Checked unit output ∧ Coverage tools unit reading.checks output ∧
      tools.parse unit p ∧ tools.generate unit output g ∧ tools.prove unit output proofSteps ∧
      tools.verifyFixedLibrary unit l ∧ tools.build unit artifact b ∧
      steps = p + g + proofSteps + l + b ∧
      issued unit output proofSteps packet ∧ Driver.Decoded host reading packet ∧
      Driver.Matched unit (packet.evidence unit) ∧
      Driver.run (Driver.accepts tools output artifact workspace (packet.evidence unit)) (Driver.route unit) =
        Driver.route unit ∧
      (Declared reading → (packet.receipt unit).modelCeiling = true →
        ∃ caller id, Duty.acquire reading.metadata.protectedObject caller id ∈ output.extra ∧
          Duty.Valid reading (.acquire reading.metadata.protectedObject caller id))

theorem Execution.observed {reading : Reading ctx sources} {artifact steps}
    (execution : Execution host tools reading artifact steps) : Observed host tools reading artifact steps := by
  let unit := Driver.job host reading
  intro issued producer workspace stable
  obtain ⟨output, ran, cover, _, duties, valid⟩ := execution.generated
  obtain ⟨p, g, n, l, b, parsed, generated, proved, libraries, built, total⟩ := ran.phases
  obtain ⟨packet, present⟩ := producer.produces unit output n proved
  have decoded := (producer.faithful reading output n packet present).decode
  have reports := Driver.matched reading decoded.result reading.scan_closure
  refine ⟨output, p, g, n, l, b, packet, ran.checked, cover, parsed, generated, proved,
    libraries, built, total, present, decoded, reports, Driver.routed ran stable reports, ?_⟩
  intro declared required
  obtain ⟨caller, id, source⟩ :=
    reports.protectedAcquisition ((selected_iff reading).mpr declared) required
  have member := (duties _).mpr source
  exact ⟨caller, id, member, valid _ member⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
