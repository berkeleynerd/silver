module

public import Silver.ScalarWorkerPolicyRows
public import Silver.ScalarWorkerPolicyPipeline

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers
open PackageBindings ApplicationUnits ApplicationPackageNames
open ScalarFunctions.Initializers.MainPhysical.Application CurrentTools.Protected
open CurrentTools.Protected.Driver (Job Host)
open Ali (Bytes Line Document Header)

set_option maxHeartbeats 1500000
set_option maxRecDepth 65536

namespace Report.Graph
open StaticTasks.Graph.Native (Parser Input Visits inHeader transition original
  header_visits header_ignored version_row initial)

def printedNames (u : Job) (s : Source) := names s (String.ofList ∘ Ali.spelling u)

/-- U/D records and the version row refer to this unit's actual files.
The graph gives the ordered list of fields of every emitted row, its
distribution by owner and the count of each shared marker. -/
structure DocumentPrinted (unit : Job) (s : Source) (main : Bool)
    (lines : List Line) (doc : Document) : Prop where
  fields : Ali.HeaderFields main doc
  version : Ali.Compatible doc.release
  physical : ∃ header graph trailing events,
    lines = header ++ Ali.versionRow doc.release :: (graph ++ Ali.endMarker :: trailing) ∧
    Ali.Decorated (Ali.HeaderNote unit) (Ali.headerRows unit main doc) header ∧
    Rows (printedNames unit s) main graph events ∧
    (∀ k, (events.filterMap Event.sharedKey).count k = if main then 0 else 1) ∧
    (∀ e, events.filterMap (Event.localStage e) = expected main e) ∧
    (∀ row ∈ trailing, row = [])

/-- The producer supplies physical layouts and the same indexed graph
in the two phases. No acceptance or parser execution is assumed. -/
structure Printed (unit : Job) (s : Source) (files : Ali.Files)
    (mainRows libraryRows : List Line) : Prop where
  mainLayout : Ali.Layout files.main mainRows
  libraryLayout : Ali.Layout files.packageFinal libraryRows
  mainPhase : files.main = files.mainPhaseOne
  libraryPhase : files.packageFinal = files.packagePhaseOne
  distinct : Different (printedNames unit s)
  units : ∃ one two, DocumentPrinted unit s true mainRows one ∧
    DocumentPrinted unit s false libraryRows two ∧ one.hash = two.hash ∧ one.release = two.release

variable {u : Job} {s : Source} {main : Bool} {stem : String} {doc : Document}

private theorem lift_header {env : Env} {d t : Parser} {line : Line} (inside : inHeader d)
    (step : transition env.source d line = some t) :
    StaticTasks.Graph.Native.canonical (dispatch.run env) (d, []) line = some (t, []) := by
  cases d with
  | header part hash =>
    cases line with
    | nil => cases step; rfl
    | cons tag fields =>
      change (StaticTasks.Graph.Native.headerRow env.source part hash (tag :: fields)).bind _ = _
      rw [show StaticTasks.Graph.Native.headerRow env.source part hash (tag :: fields) = _ from step]
      rfl
  | graph | finished => contradiction

private theorem header_run {n : Names} {core rows : List Line} {d f : Parser}
    (visit : Visits (original u [s.first,s.second] main) inHeader d core f)
    (layout : Ali.Decorated (Ali.HeaderNote u) core rows) :
    rows.foldlM (StaticTasks.Graph.Native.canonical (dispatch.run ⟨original u [s.first,s.second] main,n⟩)) (d, []) =
      some (f, []) := by
  let env : Env := ⟨original u [s.first,s.second] main,n⟩
  induction layout generalizing d with
  | nil => cases visit; rfl
  | insert extra _ ih =>
    rw [List.foldlM_cons, lift_header (env := env) visit.start (header_ignored visit.start _ extra)]
    exact ih visit
  | keep _ ih =>
    cases visit with
    | cons inside step tail =>
      rw [List.foldlM_cons, lift_header (env := env) inside step]
      exact ih tail

private theorem trailing_blank {env : Env} (state : State) {rows : List Line}
    (blank : ∀ line ∈ rows, line = []) :
    rows.foldlM (StaticTasks.Graph.Native.canonical (dispatch.run env)) state = some state := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rw [List.foldlM_cons, blank row (.head _)]
    exact ih (fun r mem => blank r (.tail _ mem))

private theorem original_env (capacity : Ali.Capacities u) (actual : stem.toList = Ali.stem u) :
    environment u s stem main = ⟨original u [s.first,s.second] main, printedNames u s⟩ := by
  simp only [environment, StaticTasks.Graph.Native.arguments, StaticTasks.Graph.native_names,
    actual, StaticTasks.Graph.library_spelling capacity, original, StaticTasks.Graph.Entries.uses_entry]
  rw [Ali.Native.spelling_eq, printedNames]

theorem DocumentPrinted.observed {lines : List Line}
    (written : DocumentPrinted u s main lines doc)
    (capacity : Ali.Capacities u) (actual : stem.toList = Ali.stem u)
    (sizes : Widths (printedNames u s)) (unique : Different (printedNames u s)) :
    Observed (environment u s stem main) lines ⟨true, !main, true, doc.hash, doc.release⟩ := by
  obtain ⟨header, graph, trailing, events, rfl, headers, payload, once, order, blank⟩ := written.physical
  let env : Env := ⟨original u [s.first,s.second] main, printedNames u s⟩
  have head := header_run (n := printedNames u s) (s := s)
    (header_visits (ws := [s.first,s.second]) capacity written.fields) headers
  have version := lift_header (env := env) (d := .header .version doc.hash) (by trivial)
    (version_row (doc := doc) env.source written.version)
  obtain ⟨body, valid⟩ := Rows.scan (env := env) payload sizes unique doc.hash doc.release []
  rw [List.append_nil] at body
  have marker : StaticTasks.Graph.Native.canonical (dispatch.run env) (.graph doc.hash doc.release [], events.reverse)
      Ali.endMarker = some (.finished doc.hash doc.release [], events.reverse) := rfl
  rw [original_env capacity actual]
  refine ⟨[], events.reverse, ?_, ?_⟩
  · change (header ++ Ali.versionRow doc.release :: (graph ++ Ali.endMarker :: trailing)).foldlM
      (StaticTasks.Graph.Native.canonical (dispatch.run env)) (initial, []) = some (.finished doc.hash doc.release [], events.reverse)
    rw [List.foldlM_append, head, Option.bind_eq_bind, Option.bind_some, List.foldlM_cons,
      version, Option.bind_eq_bind, Option.bind_some, List.foldlM_append, body, Option.bind_eq_bind,
      Option.bind_some, List.foldlM_cons, marker]
    exact trailing_blank _ blank
  · rw [List.reverse_reverse]
    exact ⟨valid, once, order⟩

end Report.Graph

namespace Admission.Inventory
open Report.Graph
variable {ctx : CurrentTools.Context} {sources : Bundle} (a : Inventory ctx sources) (host : Host)

/-- The original reader and package signature supply every width bound.
The printed producer facts suffice for the paired physical reader, in
either order of the two worker declarations. -/
theorem printed {files : Ali.Files} {mainRows libraryRows : List Line}
    (producer : Report.Graph.Printed (a.job host) a.reportSource files mainRows libraryRows) :
    Report.Graph.Faithful (a.job host) a.reportSource (a.taskInput host).stem
      files mainRows libraryRows := by
  have sizes : Widths (printedNames (a.job host) a.reportSource) := by
    have bound := sized a.reportSource (a.taskInput host).stem false (a.capacities host)
      a.report_signatures.actions a.report_signatures.count rfl a.graph_workers
    simp only [environment, Ali.Native.spelling_eq] at bound
    exact bound
  have stem : (a.taskInput host).stem.toList = Ali.stem (a.job host) := rfl
  obtain ⟨one, two, main, library, checksum, release⟩ := producer.units
  exact ⟨producer.mainPhase, producer.libraryPhase,
    ⟨true, false, true, one.hash, one.release⟩, ⟨true, true, true, two.hash, two.release⟩,
    main.observed (a.capacities host) stem sizes producer.distinct,
    library.observed (a.capacities host) stem sizes producer.distinct, checksum, release⟩

end Admission.Inventory
end Silver.Packages.ProtectedObjects.ScalarWorkers
