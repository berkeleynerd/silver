module

public import Silver.StaticTaskAliCensus
public import Silver.PeriodicAliScan
public import Silver.ProtectedAliHeader

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Graph
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Driver (Job)
open Ali (Bytes Line Header Files Document)
open Ali.Tag (word)

/-- The selected GG rows have no unbounded trailing fields. Discarded
analyses occur in both units, including references to workers in Main. -/
def relevant (line : Line) : Bool :=
  match line with
  | tag :: kind :: _ => tag == graphTag.toList &&
    decide (kind ∈ [Kind.direct.tag.toList, Kind.locking.tag.toList,
      singletonTag.toList, Kind.instanceRow.tag.toList])
  | _ => false

def project (lines : List Line) := (lines.filter relevant).map (List.map String.ofList)

def headerValid (m : Bool) (h : Header) :=
  h.bodySeen && (h.specSeen == !m) && h.dependency

/-- Every field of a selected row is matched. A long field never matches
its stored prefix. Ignored analyses have no width or cardinality bound. -/
def fits (row : List String) := row.all fun field => decide (field.length ≤ Ali.maxWord)

def verifyGraph (ns : Names) (m : Bool) (a n : Nat) (lines : List Line) : Bool :=
  (project lines).all fits &&
  match (project lines).foldlM (consume ns m a n) [] with
  | none => false
  | some s => covered m a n s

inductive HeaderStep | keep | ignore | version | reject

/-- Before QQ every GG is fatal, even one with no kind or a kind used by
another analysis. D needs a filename before it can be ignored. -/
def headerStep (unit : Job) : Line → HeaderStep
  | [] => .ignore
  | tag :: fields =>
    if tag = word .unitRow then .keep
    else if tag = word .dependency then
      match fields with
      | [] => .reject
      | file :: _ => if Ali.matchesWord file (Ali.stem unit ++ word .ads) then .keep else .ignore
    else if tag = word .version then .version
    else if tag = word .graph then .reject
    else .ignore

def splitHeader (unit : Job) : List Line → Option (List Line × List Line)
  | [] => none
  | row :: rest =>
    match headerStep unit row with
    | .ignore => splitHeader unit rest
    | .keep => (splitHeader unit rest).map fun parts => (row :: parts.1, parts.2)
    | .version => some ([row], rest)
    | .reject => none

theorem early_graph (unit : Job) (fields : Line) (rest : List Line) :
    splitHeader unit ((word .graph :: fields) :: rest) = none := rfl

theorem short_dependency (unit : Job) (rest : List Line) :
    splitHeader unit ([word .dependency] :: rest) = none := rfl

/-- Inserting either malformed record anywhere before the first QQ
invalidates both header shapes, regardless of any later valid rows. -/
theorem rejects_in_header (unit : Job) (before rest : List Line)
    (early : ∀ row ∈ before, headerStep unit row ≠ .version)
    (bad : Line) (malformed : bad = [word .dependency] ∨ ∃ fields, bad = word .graph :: fields) :
    splitHeader unit (before ++ bad :: rest) = none := by
  induction before with
  | nil =>
    rcases malformed with rfl | ⟨fields, rfl⟩
    · exact short_dependency unit rest
    · exact early_graph unit fields rest
  | cons row rows ih =>
    have tail := ih (fun r mem => early r (List.mem_cons_of_mem _ mem))
    rw [List.cons_append, splitHeader]
    cases step : headerStep unit row with
    | ignore => exact tail
    | keep => rw [tail]; rfl
    | version => exact False.elim (early row (List.mem_cons_self ..) step)
    | reject => rfl

def nonblank (rows : List Line) := rows.filter fun line => !line.isEmpty

def graphLine (line : Line) : Bool :=
  match line with
  | tag :: kind :: _ => tag == graphTag.toList && kind != word .finish
  | _ => false

def read (unit : Job) (workers : List Reader.Worker) (m : Bool)
    (final phase : Bytes) : Option Header := do
  unless final == phase do return ← none
  let lines := Ali.lex final
  unless lines.all Ali.supportedBytes && final.all Ali.octet do return ← none
  let (beginning, following) ← splitHeader unit lines
  let (h, extra) ← Ali.readHeader unit m beginning
  unless extra.isEmpty && headerValid m h do return ← none
  let timing := Periodic.context unit workers m
  unless Periodic.audit timing lines do return ← none
  let graph := nonblank (following.map (Periodic.project timing))
  unless graph.getLast? == some Ali.endMarker && graph.dropLast.all graphLine do return ← none
  unless verifyGraph (forJob unit workers) m unit.analysis.packageInfo.protectedRoutineCount
      workers.length graph.dropLast do return ← none
  unless Entries.audit (Entries.context unit workers m) (nonblank following).dropLast do return ← none
  return h

def compare (one two : Header) : Bool :=
  one.checksum == two.checksum && one.release == two.release

def assess (unit : Job) (workers : List Reader.Worker) (files : Files) : Bool :=
  match read unit workers true files.main files.mainPhaseOne with
  | none => false
  | some one =>
    match read unit workers false files.packageFinal files.packagePhaseOne with
    | none => false
    | some two => compare one two

variable {unit : Job} {workers : List Reader.Worker} {m : Bool} {final phase : Bytes}
  {files : Files} {lines : List Line} {h : Header}

private theorem header_note {row} (note : Ali.HeaderNote unit row) :
    headerStep unit row = .ignore := by
  cases note with
  | blank => rfl
  | dependency different =>
    simp [headerStep, Ali.matchesWord, different, show word .dependency ≠ word .unitRow by decide]
  | «opaque» other =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
    simp [headerStep, other.1, other.2.1, other.2.2.1, other.2.2.2]

private theorem header_kept (capacity : Ali.Capacities unit) (doc : Document) :
    ∀ row ∈ Ali.headerRows unit m doc, headerStep unit row = .keep := by
  have fitsFile : (Ali.stem unit ++ word .ads).length ≤ Ali.maxWord := by
    have limit := capacity.stemWidth
    rw [List.length_append, show (word .ads).length = 4 by rfl, Ali.maxWord]
    omega
  cases m <;> simp [Ali.headerRows, headerStep, Ali.matches_self fitsFile,
    show word .dependency ≠ word .unitRow by decide]

theorem split_decorated {core header} (notes : Ali.Decorated (Ali.HeaderNote unit) core header)
    (kept : ∀ row ∈ core, headerStep unit row = .keep) (version : Bytes) (rest : List Line) :
    splitHeader unit (header ++ Ali.versionRow version :: rest) =
      some (core ++ [Ali.versionRow version], rest) := by
  induction notes with
  | nil => rfl
  | insert note _ ih =>
    rw [List.cons_append, splitHeader, header_note note]
    exact ih kept
  | keep _ ih =>
    rw [List.cons_append, splitHeader, kept _ (List.mem_cons_self ..)]
    have tail := ih (fun row mem => kept row (List.mem_cons_of_mem _ mem))
    rw [tail]
    rfl

/-- An unrelated analysis in the graph is an actual GG record. In
particular a task instance is never decoration, even in Main. -/
inductive GraphNote : Line → Prop
  | blank : GraphNote []
  | other {tag rest} : tag ≠ word .finish →
      tag ∉ [Kind.direct.tag.toList, Kind.locking.tag.toList,
        singletonTag.toList, Kind.instanceRow.tag.toList] →
      GraphNote (word .graph :: tag :: rest)

def printedLine (ns : Names) (main : Bool) (key : Key) : Line :=
  (physical ns main key).map String.toList

private theorem kept_graph (ns : Names) (main : Bool) (key : Key) :
    let row := printedLine ns main key
    row.isEmpty = false ∧ graphLine row = true ∧ relevant row = true := by
  cases key with
  | worker k i => cases k <;> exact ⟨rfl, rfl, rfl⟩
  | _ => exact ⟨rfl, rfl, rfl⟩

private theorem erase_graph {core body} (notes : Ali.Decorated GraphNote core body)
    (kept : ∀ row ∈ core, row.isEmpty = false ∧ graphLine row = true ∧ relevant row = true) :
    (nonblank body).all graphLine = true ∧
      project (nonblank body) = core.map (List.map String.ofList) := by
  induction notes with
  | nil => exact ⟨rfl, rfl⟩
  | insert note _ ih =>
    obtain ⟨valid, rows⟩ := ih kept
    cases note with
    | blank => exact ⟨valid, rows⟩
    | other finish unrelated =>
      simp only [nonblank, project] at valid rows ⊢
      simp only [List.filter_cons, List.isEmpty_cons, Bool.not_false, ↓reduceIte,
        List.all_cons, graphLine, relevant, show (word .graph == graphTag.toList) = true by rfl,
        bne_iff_ne.mpr finish, decide_eq_false unrelated, Bool.true_and, Bool.false_eq_true,
        valid, rows, and_self]
  | keep _ ih =>
    obtain ⟨used, good, selected⟩ := kept _ (List.mem_cons_self ..)
    obtain ⟨valid, rows⟩ := ih (fun row mem => kept row (List.mem_cons_of_mem _ mem))
    simp only [nonblank, project] at valid rows ⊢
    simp only [List.filter_cons, used, Bool.not_false, ↓reduceIte, List.all_cons,
      good, selected, List.map_cons, valid, rows, Bool.and_self, and_self]

theorem graph_decorated {ns : Names} {keys : List Key} {body : List Line}
    (notes : Ali.Decorated GraphNote (keys.map (printedLine ns m)) body) :
    (nonblank body).all graphLine = true ∧
      project (nonblank body) = keys.map (physical ns m) := by
  have kept : ∀ row ∈ keys.map (printedLine ns m),
      row.isEmpty = false ∧ graphLine row = true ∧ relevant row = true := by
    intro row member
    obtain ⟨key, _, rfl⟩ := List.mem_map.mp member
    exact kept_graph ns m key
  obtain ⟨valid, projected⟩ := erase_graph notes kept
  refine ⟨valid, projected.trans ?_⟩
  rw [List.map_map]
  apply List.map_congr_left
  intro key _
  simp [printedLine, List.map_map, Function.comp_def]

private theorem graph_end (body trailing : List Line) (blank : ∀ row ∈ trailing, row = []) :
    nonblank (body ++ Ali.endMarker :: trailing) = nonblank body ++ [Ali.endMarker] := by
  have empty : nonblank trailing = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro row mem
    rw [blank row mem]
    decide
  unfold nonblank at empty ⊢
  rw [List.filter_append, List.filter_cons, empty]
  rfl

open PackageBindings in
/-- The name supplied to Header_Row and the prefix of every expanded
graph owner use the same original package identifier as the project. -/
theorem library_spelling (capacity : Ali.Capacities unit) :
    (forJob unit workers).libraryName.toList = Ali.unitName unit := by
  have valid := completeMetadata_valid capacity.complete
  simp only [validMetadata, Bool.and_eq_true, and_assoc] at valid
  change (String.ofList (Ali.spelling unit
    ⟨unit.analysis.packageInfo.nameFirst, unit.analysis.packageInfo.nameAfter⟩)).toList = _
  rw [String.toList_ofList, Ali.spelling, ite_eq_left valid.2.1, Ali.unitName,
    Driver.packageName, String.toList_ofList]

structure Widths (unit : Job) (workers : List Reader.Worker) : Prop where
  both : unit.analysis.packageInfo.protectedRoutineCount ≤ workers.length
  target : 0 < workers.length → 0 < unit.analysis.packageInfo.protectedRoutineCount
  entries : ∀ m, Entries.Capacity (Entries.context unit workers m)
  rows : ∀ m key, active m unit.analysis.packageInfo.protectedRoutineCount workers.length key = true →
    fits (physical (forJob unit workers) m key) = true

theorem Widths.timing (w : Widths unit workers) (flag : Bool) :
    Periodic.Capacity (Periodic.context unit workers flag) := by
  intro enabled
  have index := Periodic.producer_index (ws := workers) enabled
  have worker := w.rows false (.worker .instanceRow (Periodic.producer.run workers))
    (Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true index⟩)
  have root := w.rows false .root rfl
  have obj := w.rows false .singleton rfl
  have op := w.rows false (.action 1) (by
    have existsAction := w.target (by omega)
    simp [active]
    omega)
  have field {values : List String} (ok : fits values = true) {v : String} (mem : v ∈ values) :
      v.length ≤ Ali.maxWord := of_decide_eq_true (List.all_eq_true.mp ok _ mem)
  have peer (has : Entries.declared unit = true) :=
    w.rows false (.worker .instanceRow (Periodic.consumer.run workers)) (by
      have two := (of_decide_eq_true has).1
      have le := w.both
      refine Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true ?_⟩
      change 0 < Periodic.consumer.run workers ∧ Periodic.consumer.run workers ≤ workers.length
      simp only [Periodic.consumer, Periodic.other]
      split <;> omega)
  refine ⟨field root (.tail _ (.tail _ (.head _))),
    field op (.tail _ (.tail _ (.head _))),
    field worker (.tail _ (.tail _ (.tail _ (.head _)))),
    field worker (.tail _ (.tail _ (.head _))),
    field obj (.tail _ (.tail _ (.head _))), ?_, ?_,
    fun h => field (peer h) (.tail _ (.tail _ (.tail _ (.head _)))),
    fun h => field (peer h) (.tail _ (.tail _ (.head _)))⟩
  · intro has
    change Entries.declared unit = true at has
    have entry := w.rows false (.action 2) (by simp [active, (of_decide_eq_true has).1])
    exact field entry (.tail _ (.tail _ (.head _)))
  · intro has
    rw [← String.length_toList]
    exact w.entries false .queue (Bool.and_eq_true_iff.mpr ⟨has, rfl⟩)

private theorem written_fits {ns m a n s keys}
    (written : Emitted m a n s keys)
    (widths : ∀ k, active m a n k = true → fits (physical ns m k) = true) :
    (keys.map (physical ns m)).all fits = true := by
  induction written with
  | done => rfl
  | next enabled _ _ _ ih => rw [List.map_cons, List.all_cons, widths _ enabled, ih, Bool.and_self]

theorem graph_complete {ns m a n ks} (projected : project lines = ks.map (physical ns m))
    (distinct : Distinct ns m a n) (written : Emitted m a n [] ks)
    (widths : ∀ k, active m a n k = true → fits (physical ns m k) = true) :
    verifyGraph ns m a n lines = true := by
  obtain ⟨s, seen, full⟩ := emitted_ok distinct written
  simp only [verifyGraph, projected, written_fits written widths, seen, full, Bool.and_self]

/-- This is the producer's physical layout and census, without a premise
that either phase was accepted. The checksums, owner rows and release all
belong to the same document and the same original application. -/
structure Printed (unit : Job) (workers : List Reader.Worker) (m : Bool)
    (final phase : Bytes) (doc : Document) where
  header : List Line
  body : List Line
  trailing : List Line
  keys : List Key
  paired : final = phase
  layout : Ali.Layout final
    (header ++ Ali.versionRow doc.release :: (body ++ Ali.endMarker :: trailing))
  headers : Ali.Decorated (Ali.HeaderNote unit) (Ali.headerRows unit m doc) header
  rows : Ali.Decorated GraphNote (keys.map (printedLine (forJob unit workers) m))
    (body.map (Periodic.project (Periodic.context unit workers m)))
  timing : Periodic.Census (Periodic.context unit workers m)
    (header ++ Ali.versionRow doc.release :: (body ++ Ali.endMarker :: trailing))
  entries : Entries.Census (Entries.context unit workers m) body
  blank : ∀ row ∈ trailing, row = []
  version : Ali.Compatible doc.release
  fields : Ali.HeaderFields m doc
  emitted : Emitted m unit.analysis.packageInfo.protectedRoutineCount workers.length [] keys

def Identified (unit : Job) (workers : List Reader.Worker) (m : Bool) :=
  Distinct (forJob unit workers) m unit.analysis.packageInfo.protectedRoutineCount workers.length

/-- Every original spelling is folded. Even outside the byte domain
Char.ofNat either preserves the code point or produces the NUL character. -/
private theorem spelling_no_K (u : Job) (span : PackageBindings.NameSpan) :
    'K' ∉ Ali.spelling u span := by
  rw [Ali.spelling]
  split
  · intro mem
    obtain ⟨c, _, eq⟩ := List.mem_map.mp mem
    have same := congrArg Char.toNat eq
    rw [Char.ofNat] at same
    split at same
    · change lowercase c = 75 at same
      unfold lowercase at same
      split at same <;> omega
    · change 0 = 75 at same
      contradiction
  · simp

/-- Empty proof sets for the package, either action and the consumer
cannot mask one another. The two task owners are distinguished by the
common graph, and the capital K of the TK suffix is absent from actions. -/
theorem distinct_timing (widths : Widths unit workers) (unique : Identified unit workers m) :
    Periodic.Distinct (Periodic.context unit workers m) := by
  intro main
  change m = false at main
  subst m
  let ns := forJob unit workers
  have rootAction (i : Nat) : ns.libraryName.toList ≠ (ns.action i).toList := by
    intro same
    have sizes := congrArg List.length same
    change ns.libraryName.toList.length = (ns.libraryName ++ separator ++
      String.ofList (Ali.spelling unit unit.analysis.packageInfo.protectedObject) ++ actionSuffix ++
      String.ofList (Ali.spelling unit (unit.analysis.packageInfo.routineAt i).specName)).toList.length at sizes
    simp only [String.length_toList, String.length_append, show separator.length = 2 by rfl] at sizes
    omega
  refine ⟨rootAction 1, ?_⟩
  intro has
  change Entries.declared unit = true at has
  have count := (of_decide_eq_true has).1
  have size := widths.both
  have rootPeer (i : Nat) : ns.libraryName.toList ≠ (ns.worker i ++ taskSuffix).toList := by
    intro same
    have sizes := congrArg List.length same
    change ns.libraryName.toList.length = (ns.libraryName ++ separator ++
      String.ofList (Ali.spelling unit (WorkerName.declaration.atIndex workers i)) ++ taskSuffix).toList.length at sizes
    simp only [String.length_toList, String.length_append, show separator.length = 2 by rfl] at sizes
    omega
  have actionPeer (i j : Nat) : (ns.action i).toList ≠ (ns.worker j ++ taskSuffix).toList := by
    intro same
    have impossible : 'K' ∉ (ns.action i).toList := by
      simp only [ns, forJob, names, Function.comp_apply, String.toList_append, String.toList_ofList,
        List.mem_append, spelling_no_K, show 'K' ∉ separator.toList by decide,
        show 'K' ∉ actionSuffix.toList by decide, or_self, not_false_eq_true]
    rw [same, String.toList_append] at impossible
    exact impossible (List.mem_append_right _ (by decide : 'K' ∈ taskSuffix.toList))
  refine ⟨rootAction 2, rootPeer _, ?_, actionPeer 1 _, actionPeer 2 _, ?_⟩
  · intro same
    change ((forJob unit workers).action 1).toList = ((forJob unit workers).action 2).toList at same
    have names := congrArg String.ofList same
    rw [String.ofList_toList, String.ofList_toList] at names
    have clash := unique (.action 1) (.action 2) (by simp [active, count]) (by simp [active, count])
      ⟨rfl, by simp [physical, names]⟩
    contradiction
  · have different : (ns.worker 1 ++ taskSuffix).toList ≠ (ns.worker 2 ++ taskSuffix).toList := by
      intro same
      have names := congrArg String.ofList same
      rw [String.ofList_toList, String.ofList_toList] at names
      have clash := unique (.worker .instanceRow 1) (.worker .instanceRow 2)
        (by simp [active]; omega) (by simp [active]; omega)
        ⟨rfl, by change (physical ns false _).take 3 = (physical ns false _).take 3; simp [physical, names]⟩
      contradiction
    simp only [Periodic.Value.bytes, Periodic.context, Periodic.Env.consumer, Periodic.other,
      Periodic.producer]
    split
    · exact different
    · exact Ne.symm different

theorem distinct_entries (widths : Widths unit workers) (unique : Identified unit workers m) :
    Entries.Unique (Entries.context unit workers m) := by
  refine Entries.owner_unique ?_ unique
  intro has
  have count := (of_decide_eq_true has).1
  exact count ▸ widths.both

theorem entry_audit {doc} (producer : Printed unit workers m final phase doc)
    (widths : Widths unit workers) (unique : Identified unit workers m) :
    Entries.audit (Entries.context unit workers m) producer.body = true :=
  Entries.audit_complete (widths.entries m) (distinct_entries widths unique) producer.entries

theorem read_printed {doc} (producer : Printed unit workers m final phase doc)
    (capacity : Ali.Capacities unit) (widths : Widths unit workers) (unique : Identified unit workers m)
    (aligned : Periodic.Aligned unit workers) :
    read unit workers m final phase = some ⟨true, !m, true, doc.hash, doc.release⟩ := by
  have bytes := List.all_eq_true.mpr producer.layout.standard
  have chars := List.all_eq_true.mpr producer.layout.characters
  have sections := split_decorated producer.headers (header_kept capacity doc) doc.release
    (producer.body ++ Ali.endMarker :: producer.trailing)
  obtain ⟨gg, rows⟩ := graph_decorated producer.rows
  have header := producer.fields.header producer.version capacity []
  have success := graph_complete rows unique producer.emitted (widths.rows m)
  have entries : Entries.audit (Entries.context unit workers m) (nonblank producer.body) = true := by
    rw [Entries.audit, nonblank, Entries.filter_blank]
    exact entry_audit producer widths unique
  have timing := Periodic.audit_complete (widths.timing m) (distinct_timing widths unique) aligned producer.timing
  have blank := Periodic.project_blank (Periodic.context unit workers m) producer.blank
  simp [read, ← producer.paired, producer.layout.lex, bytes, chars, sections, timing,
    Periodic.project_marker, blank, graph_end _ producer.trailing producer.blank,
    header, headerValid, success, entries]
  exact List.all_eq_true.mp gg

theorem matched {one two} (a : Printed unit workers true files.main files.mainPhaseOne one)
    (b : Printed unit workers false files.packageFinal files.packagePhaseOne two)
    (capacity : Ali.Capacities unit) (widths : Widths unit workers)
    (unique : ∀ flag, Identified unit workers flag) (aligned : Periodic.Aligned unit workers)
    (checksum : one.hash = two.hash) (release : one.release = two.release) :
    assess unit workers files = true := by
  simp [assess, read_printed a capacity widths (unique true) aligned,
    read_printed b capacity widths (unique false) aligned,
    compare, checksum, release]

theorem paired (accepted : read unit workers m final phase = some h) :
    final = phase := by
  by_cases other : final = phase
  · exact other
  simp [read, other] at accepted

theorem phase_agreement (accepted : assess unit workers files = true) :
    files.main = files.mainPhaseOne ∧ files.packageFinal = files.packagePhaseOne ∧
    ∃ one two, read unit workers true files.main files.mainPhaseOne = some one ∧
      read unit workers false files.packageFinal files.packagePhaseOne = some two ∧
      one.checksum = two.checksum ∧ one.release = two.release := by
  unfold assess at accepted
  split at accepted
  · contradiction
  · rename_i one a
    split at accepted
    · contradiction
    · rename_i two b
      exact ⟨paired a, paired b, one, two, a, b, by simpa [compare] using accepted⟩

end Silver.Packages.ProtectedObjects.StaticTasks.Graph
