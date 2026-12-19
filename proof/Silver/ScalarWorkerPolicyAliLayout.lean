module

public import Silver.ScalarWorkerPolicyAliScan

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Report.Graph
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Ali (Bytes Line Header)
open StaticTasks.Graph.Native (initial clean readerLoop run_layout)

theorem read_of_observed {env : Env} {final phase : Bytes} {rows : List Line} {h : Header}
    (same : final = phase) (layout : Ali.Layout final rows) (observed : Observed env rows h) :
    read env final phase = some ⟨true, !env.source.main, true, h.checksum, h.release⟩ := by
  obtain ⟨seen, events, steps, census⟩ := observed.parsed
  have success := run_layout same layout dispatch env (by intro state; rfl) steps
  unfold read
  rw [success]
  change finish env (.finished h.checksum h.release seen, events) = _
  simp only [finish, (closed_iff ..).mpr census, ↓reduceIte]

/-- The producer describes physical rows and a per-owner census. These
data imply both successful reads, including the checksum and release
comparison. No successful assessment is needed as a producer premise. -/
def Faithful (unit : Driver.Job) (s : Source) (stem : String) (files : Ali.Files)
    (mainRows libraryRows : List Line) : Prop :=
  files.main = files.mainPhaseOne ∧ files.packageFinal = files.packagePhaseOne ∧
    ∃ one two, Observed (environment unit s stem true) mainRows one ∧
      Observed (environment unit s stem false) libraryRows two ∧
      one.checksum = two.checksum ∧ one.release = two.release

theorem assess_iff (unit : Driver.Job) (s : Source) (stem : String) (files : Ali.Files)
    {mainRows libraryRows : List Line}
    (main : Ali.Layout files.main mainRows) (library : Ali.Layout files.packageFinal libraryRows) :
    assess unit s stem files = true ↔ Faithful unit s stem files mainRows libraryRows := by
  refine ⟨paired unit s stem files main library, ?_⟩
  rintro ⟨mainPhase, libraryPhase, one, two, mainRows, libraryRows, checksum, version⟩
  have checked := read_of_observed mainPhase main mainRows
  have second := read_of_observed libraryPhase library libraryRows
  let first : Header := ⟨true, false, true, one.checksum, one.release⟩
  let last : Header := ⟨true, true, true, two.checksum, two.release⟩
  have call1 : invoke unit s stem files StaticTasks.Graph.program.one = some first := checked
  have call2 : invoke unit s stem files StaticTasks.Graph.program.two = some last := second
  simp only [assess, call1, call2, StaticTasks.Graph.compare, first, last, checksum, version,
    beq_self_eq_true, Bool.and_self]
end Silver.Packages.ProtectedObjects.ScalarWorkers.Report.Graph
