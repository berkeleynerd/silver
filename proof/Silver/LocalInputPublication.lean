module

public import Silver.LocalInputPrinted
public import Silver.LocalInputRequests
public import Silver.ProtectedToolWorkspace

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver.Interactive
open Silver.LocalInput

/-- The same bounded reader and the common JSON decoders precede the
input-specific checks. The four previously admitted runtime reports are
still required. A library snapshot is observed again after the audit. -/
structure Observation where
  readableMain : Bool
  readableLibraries : Bool
  commonMain : Bool
  commonLibraries : Bool
  main : Policy.MainReport
  reader : Policy.ReaderReport
  libraries : List (String × String)
  orders : List Policy.Order
  sarif : List Policy.Site

namespace Observation

def mainOK (o : Observation) (unit : Job) : Prop :=
  o.readableMain = true ∧ o.commonMain = true ∧ ∃ v, o.main.Accepted unit.replies v

def librariesOK (o : Observation) (unit : Job) : Prop :=
  o.readableLibraries = true ∧ o.commonLibraries = true ∧ o.reader.Accepted ∧
    o.libraries = unit.libraries

structure Issued (o : Observation) (unit : Job) (output : Tools.Generated) : Prop where
  opened : o.readableMain = true ∧ o.readableLibraries = true
  decoded : o.commonMain = true ∧ o.commonLibraries = true
  snapshots : o.libraries = unit.libraries
  printed : ∃ v, Policy.Printed unit.replies output v o.main o.reader o.orders o.sarif

theorem Issued.verified {o unit output} (issued : Issued o unit output) :
    o.mainOK unit ∧ o.librariesOK unit := by
  obtain ⟨v, printed⟩ := issued.printed
  exact ⟨⟨issued.opened.1, issued.decoded.1, v, printed.accepted.1⟩,
    ⟨issued.opened.2, issued.decoded.2, printed.accepted.2, issued.snapshots⟩⟩

end Observation

structure Stable (unit : Job) (w : Workspace) : Prop where
  source : ∀ op, w.author op unit.main.1 = some unit.main.2
  libraries : ∀ op, w.libraries op = unit.libraries
  project : ∀ phase, w.project phase unit.project.1 = some unit.project.2

variable {Artifact : Type} {tools : Tools.Operations Job Artifact}
    {unit : Job} {output : Tools.Generated} {artifact : Artifact} {steps : Nat} {w : Workspace}

/-- Private workspace observations and the specific proof and build
invocations determine the responses. Reaching publish is the event of
interest, with no assumption that an external copy will succeed. -/
def response (tools : Tools.Operations Job Artifact) (output : Tools.Generated)
    (artifact : Artifact) (w : Workspace) (o : Observation) : Request → Prop
  | .author op file => w.author op file.1 = some file.2
  | .libraries op files => w.libraries op = files
  | .writeProject file => w.project .initial file.1 = some file.2
  | .prove job => ∃ p g v, tools.parse job p ∧ tools.generate job output g ∧ tools.prove job output v
  | .mainReport job => o.mainOK job
  | .libraryReports job => o.librariesOK job ∧ ∃ n, tools.verifyFixedLibrary job n
  | .build job => ∃ n, tools.build job artifact n
  | .publish => True

open Classical in
def verdict (tools : Tools.Operations Job Artifact) (output : Tools.Generated)
    (artifact : Artifact) (w : Workspace) (o : Observation) (r : Request) : Bool :=
  decide (response tools output artifact w o r)

open Classical in
theorem response_iff (o : Observation) (r : Request) :
    verdict tools output artifact w o r = true ↔ response tools output artifact w o r :=
  decide_eq_true_iff

/-- If either decoded report group fails, publication is unreachable.
No fidelity premise is used in this direction, even for a stale library. -/
theorem publication_iff (ran : Tools.Run tools unit output artifact steps)
    (stable : Stable unit w) (o : Observation) :
    .publish ∈ succeeded (verdict tools output artifact w o) (trace unit) ↔
      o.mainOK unit ∧ o.librariesOK unit := by
  rw [Interactive.publish_iff, trace_exact]
  constructor
  · intro ok
    exact ⟨(response_iff o _).mp (ok (.mainReport unit) (by simp)),
      ((response_iff o _).mp (ok (.libraryReports unit) (by simp))).1⟩
  · obtain ⟨p, g, v, l, b, parsed, generated, proved, libs, built, _⟩ := ran.phases
    rintro ⟨main, reader⟩ r mem
    apply (response_iff o r).mpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact stable.source _
    · exact stable.source _
    · exact stable.libraries _
    · exact stable.libraries _
    · exact stable.project _
    · exact ⟨p, g, v, parsed, generated, proved⟩
    · exact main
    · exact ⟨reader, l, libs⟩
    · exact stable.libraries _
    · exact stable.source _
    · exact ⟨b, built⟩
    · exact stable.source _
    · exact stable.libraries _
    · trivial

theorem snapshots {o : Observation}
    (published : .publish ∈ succeeded (verdict tools output artifact w o) (trace unit)) :
    (∀ op, w.author op unit.main.1 = some unit.main.2) ∧
    (∀ op, w.libraries op = unit.libraries) ∧ w.project .initial unit.project.1 = some unit.project.2 := by
  rw [Interactive.publish_iff, trace_exact] at published
  refine ⟨fun op => (response_iff o (.author op unit.main)).mp (published _ ?_),
    fun op => (response_iff o (.libraries op unit.libraries)).mp (published _ ?_),
    (response_iff o (.writeProject unit.project)).mp (published _ (by simp))⟩
  all_goals cases op with
    | write => simp
    | same phase => cases phase <;> simp

abbrev Issuance := Job → Tools.Generated → Nat → Observation → Prop

/-- The external producer supplies observations for this invocation,
including faithfully normalized rows and direct references. Whether
those records satisfy the Silver classifier is proved separately. -/
structure Producer (tools : Tools.Operations Job Artifact) (issued : Issuance) : Prop where
  produces : ∀ unit output v, tools.prove unit output v → ∃ o, issued unit output v o
  faithful : ∀ unit output v o, issued unit output v o → o.Issued unit output

structure Publication (tools : Tools.Operations Job Artifact) (issued : Issuance)
    (w : Workspace) (unit : Job) (output : Tools.Generated) (artifact : Artifact) (steps : Nat) : Prop where
  invocation : ∃ p g v l b o,
    tools.parse unit p ∧ tools.generate unit output g ∧ tools.prove unit output v ∧
    tools.verifyFixedLibrary unit l ∧ tools.build unit artifact b ∧ steps = p + g + v + l + b ∧
    issued unit output v o ∧ o.mainOK unit ∧ o.librariesOK unit ∧
    (o.orders.map Policy.Order.obligation).Perm (output.indexed.filter Policy.residual) ∧
    (o.main.proof.map Policy.MainRow.site).Perm o.sarif ∧
    (∀ d : Policy.Duty, ((o.reader.rows d.channel).map Policy.Result.witness).count (some d) = 1) ∧
    .publish ∈ succeeded (verdict tools output artifact w o) (trace unit)

theorem published {issued : Issuance} (ran : Tools.Run tools unit output artifact steps)
    (stable : Stable unit w) (producer : Producer tools issued) :
    Publication tools issued w unit output artifact steps := by
  obtain ⟨p, g, v, l, b, parsed, generated, proved, libs, built, sum⟩ := ran.phases
  obtain ⟨o, seen⟩ := producer.produces _ _ _ proved
  have faithful := producer.faithful _ _ _ _ seen
  obtain ⟨_, printed⟩ := faithful.printed
  have accepted := faithful.verified
  exact ⟨p, g, v, l, b, o, parsed, generated, proved, libs, built, sum, seen, accepted.1, accepted.2,
    printed.work, printed.accounted.1, printed.accounted.2.1, (publication_iff ran stable o).mpr accepted⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver.Interactive
