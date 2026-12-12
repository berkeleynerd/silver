module

public import Silver.ProtectedToolAssurance

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Packages.ProtectedObjects.Locking PackageBindings
variable {ctx : Context} {sources : ApplicationUnits.Bundle} {host : Driver.Host}
  {Artifact : Type} {tools : Tools Artifact}

namespace Driver

private theorem publish_last (ok : Request → Bool) (prior : List Request) (fresh : .publish ∉ prior) :
    .publish ∈ run ok (prior ++ [.publish]) ↔ run ok (prior ++ [.publish]) = prior ++ [.publish] := by
  induction prior with
  | nil => cases passed : ok .publish <;> simp [run, passed]
  | cons next rest ih =>
    obtain ⟨distinct, fresh⟩ := List.ne_and_not_mem_of_not_mem_cons fresh
    cases passed : ok next <;> simp [run, passed, distinct, ih fresh]

/-- The guarded trace reaches Publish exactly when every request succeeds,
including each comparison after the two tool invocations. This statement
also covers every possible failed response, independently of tool fidelity. -/
theorem publish_iff (ok : Request → Bool) (unit : Job) :
    .publish ∈ run ok (route unit) ↔ ∀ request ∈ route unit, ok request = true := by
  let prior := writes unit ++ [.prove unit] ++ reports unit ++ [.libraries (.same .afterProof) unit.libraries] ++
    compared unit .afterProof ++ [.build unit] ++ compared unit .afterBuild ++
    [.libraries (.same .afterBuild) unit.libraries]
  have fresh : Request.publish ∉ prior := by
    cases selected : mode unit.analysis <;> cases configured : unit.configuration <;>
      simp [prior, writes, reports, compared, packageFiles, selected, configured]
  have same : route unit = prior ++ [.publish] := by
    simp only [prior, route_exact, List.append_assoc, List.cons_append, List.nil_append]
  rw [← run_iff, same]
  exact publish_last ok prior fresh

/-- At the interface to the native report reader, an occurrence is located
in the original pool. The first name is Main, the next is the owner package
and the third is the private state singleton. A positive Why work order
has one record, even when several wrappers or direct calls reach it. -/
structure Ceiling where
  main : NameSpan
  packageName : NameSpan
  singleton : NameSpan

def ceilingRows (info : Metadata) (required : Bool) : List Ceiling :=
  if required then [⟨info.mainName, ⟨info.nameFirst, info.nameAfter⟩, info.protectedObject⟩] else []

/-- The active declaration at one package ordinal. Report entities are
normalized by ordinal after resolving the owner and original name span.
No report is required to reproduce an internal compiler routine record. -/
structure Entity where
  name : NameSpan
  kind : RoutineKind

def entity (item : Routine) : Entity := ⟨item.specName, item.kind⟩

/-- Normalized evidence channels after the native report projection. The
producer can eliminate an ordinary call without dropping its declaration,
flow or termination obligations from the source-derived proof. -/
structure Evidence where
  packagePath : String
  mainPath : String
  routines : List Entity
  packageCeiling : List Ceiling
  mainCeiling : List Ceiling
  receipt : Receipt
  runtime : List (String × String)

def packageReportPath (unit : Job) : String :=
  "obj/gnatprove/" ++ stem (packageName unit.sources unit.analysis.packageInfo) ++ "~1.spark"

def mainReportPath := "obj/gnatprove/main~1.spark"

/-- Accurate report identities and complete translation on this job are
external producer premises. The independent work order selects a report
row, not the source-side Main acquisition flag. -/
structure Faithful (unit : Job) (evidence : Evidence) (edge : Caller → Nat → Prop) : Prop where
  packagePath : evidence.packagePath = packageReportPath unit
  mainPath : evidence.mainPath = mainReportPath
  routines : evidence.routines = unit.analysis.packageInfo.routines.map entity
  packageCeiling : evidence.packageCeiling = []
  ordinary : mode unit.analysis = false → evidence.mainCeiling = []
  protectedReport : mode unit.analysis = true →
    Receipt.Producer unit.analysis evidence.receipt ∧
    Receipt.Written unit.analysis.packageInfo evidence.receipt edge ∧
    evidence.mainCeiling = ceilingRows unit.analysis.packageInfo evidence.receipt.modelCeiling
  runtime : evidence.runtime = unit.libraries

def mainAssessment (unit : Job) (evidence : Evidence) : Option Bool :=
  if mode unit.analysis then Receipt.assessment unit.analysis evidence.receipt else some false

/-- This gate is about the projected source identities and the protected
assessment. The raw report parser, bounds and remaining unbounded report
policy are the separate SPARK obligations of the native reader. -/
structure Matched (unit : Job) (evidence : Evidence) : Prop where
  packageReport : evidence.packagePath = packageReportPath unit ∧ evidence.packageCeiling = [] ∧
    (∀ id, 0 < id → id ≤ unit.analysis.packageInfo.routines.length →
      evidence.routines[id - 1]? = some (entity (unit.analysis.packageInfo.routineAt id)))
  mainReport : evidence.mainPath = mainReportPath ∧ ∃ decision,
    mainAssessment unit evidence = some decision ∧
    evidence.mainCeiling = ceilingRows unit.analysis.packageInfo decision
  libraries : evidence.runtime = unit.libraries
  protectedAcquisition : mode unit.analysis = true → evidence.receipt.modelCeiling = true →
    ∃ caller id, Required unit.analysis.packageInfo (.acquire unit.analysis.packageInfo.protectedObject caller id)

theorem matched (reading : Reading ctx sources) {evidence edge}
    (faithful : Faithful (job host reading) evidence edge) (scanner : Receipt.ScanClosure reading.metadata edge) :
    Matched (job host reading) evidence := by
  refine ⟨⟨faithful.packagePath, faithful.packageCeiling, ?_⟩, ⟨faithful.mainPath, ?_⟩, faithful.runtime, ?_⟩
  · intro id positive active
    have inside : id - 1 < (job host reading).analysis.packageInfo.routines.length := by omega
    rw [faithful.routines, List.getElem?_map, Metadata.routineAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem inside]
    rfl
  · cases selected : mode (job host reading).analysis with
    | false =>
      exact ⟨false, by simp only [mainAssessment, selected, Bool.false_eq_true, ↓reduceIte], faithful.ordinary selected⟩
    | true =>
      obtain ⟨producer, written, names⟩ := faithful.protectedReport selected
      refine ⟨_, ?_, names⟩
      rw [mainAssessment, ite_eq_left selected]
      exact Receipt.assessed reading producer written scanner
  · intro selected required
    obtain ⟨caller, id, direct, locked, _⟩ :=
      Receipt.covered reading (faithful.protectedReport selected).1 required
    exact ⟨caller, id, .acquire direct locked⟩

/-- The environment supplies successful I/O with the exact requested bytes
in the private workspace. Project text is written once. Its stability
between commands is a distinct environmental fact. -/
structure Workspace where
  author : Access → String → Option Source
  configuration : Access → String → Option String
  libraries : Access → List (String × String)
  project : Phase → String → Option String

structure Stable (unit : Job) (workspace : Workspace) : Prop where
  author : ∀ op file, file ∈ [unit.specification, unit.body, unit.main] →
    workspace.author op file.1 = some file.2
  configuration : ∀ op file, unit.configuration = some file →
    workspace.configuration op file.1 = some file.2
  libraries : ∀ op, workspace.libraries op = unit.libraries
  project : ∀ phase, workspace.project phase unit.project.1 = some unit.project.2

/-- Interpret successful requests in the same projected job. Each command
consumes the identical concrete bundle, project, flags, ADC and runtime.
Admission, proof, report assessment and build remain distinct gates. -/
def Satisfied (tools : Tools Artifact) (output : Generated) (artifact : Artifact)
    (workspace : Workspace) (evidence : Evidence) : Request → Prop
  | .author op file => workspace.author op file.1 = some file.2
  | .configuration op file => workspace.configuration op file.1 = some file.2
  | .libraries op files => workspace.libraries op = files
  | .writeProject file => workspace.project .initial file.1 = some file.2
  | .prove unit => workspace.project .afterProof unit.project.1 = some unit.project.2 ∧
      ∃ p g v, tools.parse unit p ∧ tools.generate unit output g ∧ tools.prove unit output v
  | .packageReport unit => evidence.packagePath = packageReportPath unit ∧ evidence.packageCeiling = [] ∧
      (∀ id, 0 < id → id ≤ unit.analysis.packageInfo.routines.length →
        evidence.routines[id - 1]? = some (entity (unit.analysis.packageInfo.routineAt id)))
  | .assess unit => ∃ decision, Receipt.assessment unit.analysis evidence.receipt = some decision
  | .mainReport unit => evidence.mainPath = mainReportPath ∧ ∃ decision,
      mainAssessment unit evidence = some decision ∧
      evidence.mainCeiling = ceilingRows unit.analysis.packageInfo decision
  | .libraryReports unit => evidence.runtime = unit.libraries ∧ ∃ l, tools.verifyFixedLibrary unit l
  | .build unit => workspace.project .afterBuild unit.project.1 = some unit.project.2 ∧
      ∃ b, tools.build unit artifact b
  | .publish => True -- Reaching Publish is the marker. The effects of its body are outside the trace.

def accepts (tools : Tools Artifact) (output : Generated) (artifact : Artifact)
    (workspace : Workspace) (evidence : Evidence) (request : Request) : Bool := by
  classical
  exact decide (Satisfied tools output artifact workspace evidence request)

variable {unit : Job} {output : Generated} {artifact : Artifact} {steps : Nat}
  {workspace : Workspace} {evidence : Evidence}

theorem routed (ran : Run tools unit output artifact steps)
    (stable : Stable unit workspace) (reportsMatch : Matched unit evidence) :
    run (accepts tools output artifact workspace evidence) (route unit) = route unit := by
  obtain ⟨p, g, v, l, b, parsed, generated, proved, libraries, built, _⟩ := ran.phases
  let ok := Satisfied tools output artifact workspace evidence
  have packages (op : Access) : ∀ request ∈ packageFiles unit op, ok request := by
    intro request member
    rcases List.mem_append.mp member with source | config
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at source
      rcases source with rfl | rfl
      · exact stable.author op unit.specification (by simp)
      · exact stable.author op unit.body (by simp)
    · obtain ⟨file, present, rfl⟩ := List.mem_map.mp config
      exact stable.configuration op file (Option.mem_toList.mp present)
  have assessed : ∀ request ∈ (if mode unit.analysis then [Request.assess unit] else []), ok request := by
    split
    · intro request member
      cases List.mem_singleton.mp member
      obtain ⟨decision, computed, _⟩ := reportsMatch.mainReport.2
      exact ⟨decision, by simpa only [mainAssessment, ‹mode unit.analysis = true›, ↓reduceIte] using computed⟩
    · simp
  have main (op : Access) : ok (.author op unit.main) := stable.author op unit.main (by simp)
  have library (op : Access) : ok (.libraries op unit.libraries) := stable.libraries op
  have project : ok (.writeProject unit.project) := stable.project .initial
  have proof : ok (.prove unit) := ⟨stable.project .afterProof, p, g, v, parsed, generated, proved⟩
  have packageReport : ok (.packageReport unit) := reportsMatch.packageReport
  have mainReport : ok (.mainReport unit) := reportsMatch.mainReport
  have libraryReports : ok (.libraryReports unit) := ⟨reportsMatch.libraries, l, libraries⟩
  have build : ok (.build unit) := ⟨stable.project .afterBuild, b, built⟩
  have publish : ok .publish := True.intro
  have empty : ∀ request ∈ ([] : List Request), ok request := by simp
  apply (run_iff _ _).mpr
  intro request present
  classical
  apply decide_eq_true
  have accepted : ∀ request ∈ route unit, ok request := by
    rw [route_exact]
    simp only [writes, reports, compared, List.forall_mem_append, List.forall_mem_cons,
      main, library, project, proof, packageReport, mainReport, libraryReports, build, publish, true_and]
    repeat' first | exact empty | exact assessed | exact packages _ | constructor
  exact accepted request present

end Driver

/-- The same witness proceeds through the guarded route after applying
the scanner theorem to the producer's retained edges. The receipt is
allowed to have no Why work item for the singleton. Any positive result
is backed by a discharged acquisition in this very workload. -/
theorem Execution.guarded {reading : Reading ctx sources} {artifact steps}
    (execution : Execution host tools reading artifact steps)
    {workspace : Driver.Workspace} {evidence : Driver.Evidence} {edge : Caller → Nat → Prop}
    (stable : Driver.Stable (Driver.job host reading) workspace)
    (faithful : Driver.Faithful (Driver.job host reading) evidence edge)
    (scanner : Receipt.ScanClosure reading.metadata edge) :
    let unit := Driver.job host reading
    Driver.Matched unit evidence ∧
    ∃ output, Run tools unit output artifact steps ∧
      Driver.run (Driver.accepts tools output artifact workspace evidence) (Driver.route unit) = Driver.route unit ∧
      (Declared reading → evidence.receipt.modelCeiling = true →
        ∃ caller id, Duty.acquire reading.metadata.protectedObject caller id ∈ output.extra ∧
          Duty.Valid reading (.acquire reading.metadata.protectedObject caller id)) := by
  have reports := Driver.matched reading faithful scanner
  obtain ⟨output, ran, _, _, duties, valid⟩ := execution.generated
  refine ⟨reports, output, ran, Driver.routed ran stable reports, ?_⟩
  intro declared required
  obtain ⟨caller, id, source⟩ :=
    reports.protectedAcquisition ((selected_iff reading).mpr declared) required
  have member := (duties _).mpr source
  exact ⟨caller, id, member, valid _ member⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
