module

public import Silver.ScalarWorkerPolicyAli

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Report.Graph
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Ali (Bytes Line Header)
open StaticTasks.Graph.Native (Input Parser Step initial headerRow check clean readerLoop
  same_bytes decode_layout canonical)
open Ali.Native (Fragment)

inductive Event
  | scope
  | marker (key : Shared) (args : List String)
  | owned (entity : Entity) (stage : Stage) (args : List String) (tail : StaticTasks.Graph.Entries.Tail)

/-- Only visibility rows bypass resolution. Unrecognized owners, tags
and malformed rows fail the scan. An entity match commits to that owner. -/
def decode (n : Names) (main : Bool) (kind : Bytes) (args : Line) (tail : StaticTasks.Graph.Entries.Tail) :
    Option Event := do
  if check kind "EK_FLOW_SCOPE".toList then return .scope
  unless 2 ≤ args.length && args.all (fun field => decide (field.length ≤ Ali.maxWord)) do
    return ← none
  if let some k := shared.find? (fun k => check kind k.tag.toList) then
    return .marker k (args.map String.ofList)
  let name ← args.head?
  let e ← entities.find? fun e => (!main || e == .root) && check name (e.name n main).toList
  let stage ← stages.tail.find? fun stage => check kind stage.tag.toList
  return .owned e stage (args.tail.map String.ofList) tail

def Event.valid (n : Names) (main : Bool) : Event → Bool
  | .scope => true
  | .marker k args =>
    !main && (if k = .synchronized then
      (args.head? == some "3") && setMatches (objects n) args.tail
    else decide (args = k.operands n))
  | .owned e stage args tail =>
    (!main || e == .root) && operands n main e args stage &&
      (if stage = .globals then
         StaticTasks.Graph.Entries.done (e.kind main).toList
           (if e.computes n.first then some n.base.entryName.toList else none) tail
       else true)

def Event.sharedKey : Event → Option Shared
  | .marker k _ => some k
  | _ => none

def Event.localStage (e : Entity) : Event → Option Stage
  | .owned owner stage _ _ => if owner = e then some stage else none
  | _ => none

def expected (main : Bool) (e : Entity) : List Stage :=
  if main && e != .root then [] else plan e.worker

def closed (n : Names) (main : Bool) (events : List Event) : Bool :=
  events.all (Event.valid n main) &&
  shared.all (fun k => decide ((events.filterMap Event.sharedKey).count k = if main then 0 else 1)) &&
  entities.all (fun e =>
    let rows := events.filterMap (Event.localStage e)
    if main && e != .root then rows.isEmpty else progress e.worker .empty rows)

/-- A row stream may interleave owners. The projection for each owner
must still contain its complete protocol in the producer's order. -/
structure Census (n : Names) (main : Bool) (events : List Event) : Prop where
  valid : ∀ event ∈ events, event.valid n main = true
  once : ∀ k, (events.filterMap Event.sharedKey).count k = if main then 0 else 1
  order : ∀ e, events.filterMap (Event.localStage e) = expected main e

theorem closed_iff (n : Names) (main : Bool) (events : List Event) :
    closed n main events = true ↔ Census n main events := by
  have classify (e : Entity) :
      (if main && e != .root then (events.filterMap (Event.localStage e)).isEmpty
       else progress e.worker .empty (events.filterMap (Event.localStage e))) = true ↔
      events.filterMap (Event.localStage e) = expected main e := by
    simp only [expected]
    split
    · simp
    · exact progress_iff _ _
  unfold closed
  rw [Bool.and_eq_true, Bool.and_eq_true]
  simp only [List.all_eq_true, decide_eq_true_eq, classify]
  constructor
  · rintro ⟨⟨valid, markers⟩, orders⟩
    exact ⟨valid, fun k => markers k (by cases k <;> decide),
      fun e => orders e (by cases e <;> decide)⟩
  · intro h
    exact ⟨⟨h.valid, fun k _ => h.once k⟩, fun e _ => h.order e⟩

theorem Census.required {n events} (ok : Census n false events) (e : Entity) (s : Stage)
    (active : s ∈ plan e.worker) :
    ∃ xs tail, Event.owned e s xs tail ∈ events ∧ operands n false e xs s = true := by
  have member : s ∈ events.filterMap (Event.localStage e) := by
    rw [ok.order]
    exact active
  obtain ⟨row, inside, key⟩ := List.mem_filterMap.mp member
  have valid := ok.valid row inside
  cases row with
  | scope | marker => contradiction
  | owned owner stage xs tail =>
    simp only [Event.localStage] at key
    split at key
    · rename_i same
      subst owner
      cases Option.some.inj key
      exact ⟨xs, tail, inside, (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2⟩
    · contradiction

theorem Census.direct {n events} (ok : Census n false events) (e : Entity)
    (distinct : (directNames n e).Nodup) :
    ∃ xs tail, Event.owned e .direct xs tail ∈ events ∧
      xs.head? = some (toString (directNames n e).length) ∧ xs.tail.Perm (directNames n e) := by
  obtain ⟨xs, tail, inside, checked⟩ := ok.required e .direct (by cases e <;> decide)
  exact ⟨xs, tail, inside, (direct_iff n false e xs distinct).mp checked⟩

theorem Census.single_lock {n events} (ok : Census n false events) (e : Entity)
    (worker : e.worker = true) :
    (events.filterMap (Event.localStage e)).count .locking = 1 ∧
    ∃ tail, Event.owned e .locking [n.base.singleton, representative n e] tail ∈ events := by
  obtain ⟨xs, tail, inside, checked⟩ := ok.required e .locking (by simp [plan, worker])
  have eq : xs = [n.base.singleton, representative n e] := of_decide_eq_true checked
  subst xs
  exact ⟨by rw [ok.order]; simp [expected, plan, worker], tail, inside⟩

structure Env where
  source : Input
  names : Names

abbrev State := Parser × List Event

def row (env : Env) (state : State) (line : Line) (tail : StaticTasks.Graph.Entries.Tail) : Option State := do
  if line.isEmpty then return state
  match state.1 with
  | .header phase hash =>
    let part ← headerRow env.source phase hash line
    return (part, state.2)
  | .finished .. => none
  | .graph hash release seen =>
    let tag :: kind :: args := line | none
    unless check tag StaticTasks.Graph.graphTag.toList do return ← none
    if check kind (Ali.Tag.word .finish) then
      unless args.isEmpty do return ← none
      return (StaticTasks.Graph.Native.afterMarker.activate hash release seen, state.2)
    let event ← decode env.names env.source.main kind args tail
    return (state.1, event :: state.2)

/-- The existing byte loop is polymorphic in Graph_Row. The scalar
interpretation uses the same paired byte reads, header, tail automaton
and end marker. Its state retains the selected event history as a
witness for the per-owner step and shared flags. -/
def dispatch : Fragment (Env → Step State) := ⟨StaticTasks.Graph.Native.dispatch.source, row⟩

def finish (env : Env) (state : State) : Option Header :=
  match state.1 with
  | .finished hash release _ =>
    if closed env.names env.source.main state.2.reverse then
      some ⟨true, !env.source.main, true, hash, release⟩ else none
  | _ => none

def read (env : Env) (final phase : Bytes) : Option Header :=
  ((readerLoop dispatch).run env final phase (clean (initial, []))).bind fun s => finish env s.state

structure Observed (env : Env) (lines : List Line) (h : Header) : Prop where
  parsed : ∃ seen events,
    lines.foldlM (canonical (dispatch.run env)) (initial, []) =
      some (.finished h.checksum h.release seen, events) ∧
    Census env.names env.source.main events.reverse

theorem read_exact (env : Env) {final phase : Bytes} {lines : List Line} {h : Header}
    (layout : Ali.Layout final lines) (accepted : read env final phase = some h) :
    final = phase ∧ Observed env lines h := by
  obtain ⟨stream, compared, result⟩ := Option.bind_eq_some_iff.mp accepted
  have equal : final = phase := same_bytes (dispatch.run env) compared
  rw [decode_layout equal layout dispatch env (by intro state; rfl), Option.map_eq_some_iff] at compared
  obtain ⟨⟨part, events⟩, steps, rfl⟩ := compared
  change finish env (part, events) = some h at result
  cases part with
  | header | graph => contradiction
  | finished hash release seen =>
    simp only [finish] at result
    split at result
    · rename_i good
      cases Option.some.inj result
      exact ⟨equal, ⟨seen, events, steps, (closed_iff ..).mp good⟩⟩
    · contradiction

def environment (unit : Driver.Job) (s : Source) (stem : String) (main : Bool) : Env :=
  ⟨StaticTasks.Graph.Native.arguments unit [s.first, s.second] main stem,
    names s (String.ofList ∘ Ali.Native.spellingCode.run unit)⟩

theorem bound_names (unit : Driver.Job) (s : Source) (stem : String) (main : Bool)
    (source : s.info = unit.analysis.packageInfo) :
    (environment unit s stem main).names.base =
      StaticTasks.Graph.forJob unit [s.first, s.second] := by
  change StaticTasks.Graph.names _ s.info _ = _
  rw [source, StaticTasks.Graph.native_names]

def invoke (unit : Driver.Job) (s : Source) (stem : String)
    (files : Ali.Files) (call : StaticTasks.Graph.Call) : Option Header :=
  read (environment unit s stem call.main) (call.final.read files) (call.phase.read files)

def assess (unit : Driver.Job) (s : Source) (stem : String) (files : Ali.Files) : Bool :=
  match invoke unit s stem files StaticTasks.Graph.program.one with
  | none => false
  | some one =>
    match invoke unit s stem files StaticTasks.Graph.program.two with
    | none => false
    | some two => StaticTasks.Graph.compare one two

/-- The two calls over the four selected files must agree on release and
specification checksum. Neither phase equality nor successful per-file
auditing is a premise. The layouts describe only the physical bytes. -/
theorem paired (unit : Driver.Job) (s : Source) (stem : String) (files : Ali.Files)
    {mainRows libraryRows : List Line}
    (main : Ali.Layout files.main mainRows) (library : Ali.Layout files.packageFinal libraryRows)
    (ok : assess unit s stem files = true) :
    files.main = files.mainPhaseOne ∧ files.packageFinal = files.packagePhaseOne ∧
      ∃ one two, Observed (environment unit s stem true) mainRows one ∧
        Observed (environment unit s stem false) libraryRows two ∧
        one.checksum = two.checksum ∧ one.release = two.release := by
  unfold assess at ok
  split at ok
  · contradiction
  · rename_i one readMain
    split at ok
    · contradiction
    · rename_i two readLibrary
      obtain ⟨agree, mainObserved⟩ := read_exact (environment unit s stem true) main
        (phase := files.mainPhaseOne) (h := one) readMain
      obtain ⟨agree', libraryObserved⟩ := read_exact (environment unit s stem false) library
        (phase := files.packagePhaseOne) (h := two) readLibrary
      exact ⟨agree, agree', one, two, mainObserved, libraryObserved,
        by simpa [StaticTasks.Graph.compare] using ok⟩

end Silver.Packages.ProtectedObjects.ScalarWorkers.Report.Graph
