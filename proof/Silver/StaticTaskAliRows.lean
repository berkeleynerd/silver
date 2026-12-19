module

public import Silver.StaticTaskAli
public import Silver.ProtectedAliNativeResolve
public meta import Silver.ProtectedToolLiterals

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Graph
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Driver (Job)
open Ali (Bytes Line Document)
open Ali.Tag (word)

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

def literal := Ali.Native.quote

/-- Both routes use the same name validator and fold the original
one-based slice. The task route supplies its own declaration and call
spans to the shared, rendered Spelling function. -/
theorem native_names (unit : Job) (workers : List Reader.Worker) :
    names (String.ofList ∘ Ali.Native.spellingCode.run unit) unit.analysis.packageInfo workers =
      forJob unit workers := by
  rw [Ali.Native.spelling_eq, forJob]

/-- The active data slice and Long flag are the same as in the finite
reader. A field longer than Max_Word cannot equal even its own prefix. -/
def matchesFields : List String → List String → Bool
  | [], [] => true
  | item :: rest, value :: tail =>
    Ali.Native.matchBytes (Ali.Native.capture item.toList) value.toList && matchesFields rest tail
  | _, _ => false

theorem fields_exact (row expected : List String) :
    matchesFields row expected = true ↔ fits row = true ∧ row = expected := by
  induction row generalizing expected with
  | nil => cases expected <;> simp [matchesFields, fits]
  | cons field rest ih =>
    cases expected with
    | nil => simp [matchesFields]
    | cons value tail =>
      have same : field.toList = value.toList ↔ field = value := by
        exact ⟨fun h => by simpa only [String.ofList_toList] using congrArg String.ofList h,
          fun h => h ▸ rfl⟩
      have width : fits (field :: rest) = true ↔ field.length ≤ Ali.maxWord ∧ fits rest = true := by
        simp [fits]
      rw [matchesFields, Bool.and_eq_true, Ali.Native.match_capture, Ali.matchesWord,
        decide_eq_true_eq, String.length_toList, same, ih, width, List.cons.injEq]
      exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
        fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

/-- The native counter saturates at fifty-seven. Every selected record checks
an exact count strictly below saturation before reading the operands. -/
theorem saturated_count (ns : Names) (main : Bool) (key : Key) (row : List String) :
    min row.length 57 = (physical ns main key).length ↔
      row.length = (physical ns main key).length := by
  have short : (physical ns main key).length < 57 := by
    cases key with
    | worker k i => cases k <;> exact (by decide : 5 < 57)
    | _ => exact (by decide : 4 < 57)
  omega

def Operand.render : Operand → List Char
  | .worker => driver_chars% "Worker_Name"
  | .one => ['"', '1', '"']
  | .target => driver_chars% "Target"
  | .objectName => driver_chars% "Object_Name"

def Kind.label : Kind → List Char
  | .instanceRow => driver_chars% "Instance"
  | .direct => driver_chars% "Direct"
  | .locking => driver_chars% "Locking"

def Kind.register : Kind → List Char
  | .instanceRow => driver_chars% "State.Instances (I)"
  | .direct => driver_chars% "State.Calls (I)"
  | .locking => driver_chars% "State.Locks (I)"

def Kind.branch (k : Kind) (p : Pattern) : List Char :=
  driver_chars% "when " ++ k.label ++ driver_chars% " =>\n                     State.Good := " ++
  (if p.needsCall then Kind.direct.register ++ driver_chars% " and then " else []) ++
  driver_chars% "not " ++ k.register ++ driver_chars% "\n                       and then Matches (F (4), " ++
  p.first.render ++ driver_chars% ") and then Matches (F (5), " ++ p.second.render ++
  driver_chars% ");\n                     " ++ k.register ++ driver_chars% " := True;"

/-- After the exact final marker the native root and singleton bits,
action array and three independent worker arrays must agree with these
tests. All positive indices beyond the active counts remain clear. -/
def CoveredFlags (main : Bool) (actions workers : Nat) (s : State) : Prop :=
  Key.root ∈ s ∧ (Key.singleton ∈ s ↔ main = false) ∧
  (∀ r, 0 < r → (Key.action r ∈ s ↔ main = false ∧ r ≤ actions)) ∧
  ∀ i, 0 < i →
    (Key.worker .instanceRow i ∈ s ↔ main = false ∧ i ≤ workers) ∧
    (Key.worker .direct i ∈ s ↔ Key.worker .instanceRow i ∈ s) ∧
    (Key.worker .locking i ∈ s ↔ Key.worker .instanceRow i ∈ s)

theorem covered_flags {ns main actions workers rows s}
    (scan : List.foldlM (consume ns main actions workers) [] rows = some s) :
    covered main actions workers s = true ↔ CoveredFlags main actions workers s := by
  constructor
  · intro full
    have cell := (covered_exact scan).mp full
    refine ⟨(cell .root).mpr rfl, ?_, ?_, ?_⟩
    · simp [cell, active]
    · intro r positive
      simp [cell, active, positive]
    · intro i positive
      simp [cell, active, positive]
  · intro valid
    apply List.all_eq_true.mpr
    intro key member
    have enabled := selected_exact.mp member
    apply decide_eq_true
    cases key with
    | root => exact valid.1
    | singleton => exact valid.2.1.mpr (by simpa [active] using enabled)
    | action i =>
      simp [active] at enabled
      exact (valid.2.2.1 i enabled.2.1).mpr ⟨enabled.1, enabled.2.2⟩
    | worker kind i =>
      simp [active] at enabled
      obtain ⟨registered, calls, locks⟩ := valid.2.2.2 i enabled.2.1
      have present := registered.mpr ⟨enabled.1, enabled.2.2⟩
      cases kind with
      | instanceRow => exact present
      | direct => exact calls.mpr present
      | locking => exact locks.mpr present

namespace Native

open Ali.Native (capture matchBytes chars hit miss)

/-- The parameters of Header_Row and Graph_Row are bound once for the
opened unit. Names holds the owner, worker and target spelling functions. -/
structure Input where
  main : Bool
  stem : Bytes
  unitName : Bytes
  ns : Names
  actions : Nat
  workers : Nat
  hasEntry : Bool
  timed : Bool
  producer : Nat
  aligned : Bool

def Input.entries (e : Input) : Entries.Env := ⟨e.main, e.hasEntry, e.ns⟩

def Input.timing (e : Input) : Periodic.Env :=
  ⟨e.main, e.timed, e.hasEntry, e.producer, e.aligned, e.ns⟩

def original (u : Job) (ws : List Reader.Worker) (m : Bool) : Input :=
  ⟨m, Ali.stem u, Ali.unitName u, forJob u ws, u.analysis.packageInfo.protectedRoutineCount,
   ws.length, Entries.declared u, Periodic.enabled.run ws, Periodic.producer.run ws,
   Periodic.aligned.run ws (Entries.declared u)⟩

inductive Need | body | spec | dependency | version
  deriving DecidableEq

/-- Failure stops the loop immediately. Values in a failed parser are
unobservable. The section index records the completed header checks. -/
inductive Parser
  | header (part : Need) (hash : Bytes)
  | graph (hash release : Bytes) (seen : State)
  | finished (hash release : Bytes) (seen : State)

/-- The initial section and every assignment to State.Part use the
same destination in the parser and the rendered Ada. The two branches
after a body differ because Main has no specification row. -/
inductive Section
  | need (part : Need)
  | graph
  | finished

def Section.label : Section → Bytes
  | .need .body => driver_chars% "Need_Body"
  | .need .spec => driver_chars% "Need_Spec"
  | .need .dependency => driver_chars% "Need_Dependency"
  | .need .version => driver_chars% "Need_Version"
  | .graph => driver_chars% "Graph"
  | .finished => driver_chars% "Finished"

def Section.assign (next : Section) : Bytes :=
  driver_chars% "State.Part := " ++ next.label ++ [';']

def Section.assignByMain (next : Bool → Section) : Bytes :=
  driver_chars% "State.Part := (if Main then " ++ (next true).label ++
    driver_chars% " else " ++ (next false).label ++ [')', ';']

def Section.activate (next : Section) (hash : Bytes) (release : Bytes := []) (seen : State := []) :
    Parser :=
  match next with
  | .need part => .header part hash
  | .graph => .graph hash release seen
  | .finished => .finished hash release seen

def initialSection : Section := .need .body
def afterBody (main : Bool) : Section := .need (if main then .dependency else .spec)
def afterSpec : Section := .need .dependency
def afterDependency : Section := .need .version
def afterVersion : Section := .graph
def afterMarker : Section := .finished

def initial : Parser := initialSection.activate []

def check (field value : Bytes) := matchBytes (capture field) value

def validHash (data : Bytes) : Bool :=
  let item := capture data
  !item.long && decide (item.data.length = 8) && (chars item).all Ali.hexadecimal

def supported (data : Bytes) : Bool :=
  let item := capture data
  !item.long && Ali.supported (chars item)

def takeUnit (e : Input) (part : Need) (hash : Bytes) : Line → Option Parser
  | name :: file :: _ :: _ =>
    match part with
    | .body =>
      if check name ((if e.main then Ali.mainName else e.unitName) ++ word .bodyMark) &&
         check file (if e.main then word .mainFile else e.stem ++ word .adb)
      then some ((afterBody e.main).activate hash) else none
    | .spec =>
      if check name (e.unitName ++ word .specMark) && check file (e.stem ++ word .ads)
      then some (afterSpec.activate hash) else none
    | _ => none
  | _ => none

def takeDependency (e : Input) (part : Need) (hash : Bytes) : Line → Option Parser
  | [] => none
  | file :: rest =>
    if check file (e.stem ++ word .ads) then
      match rest with
      | [_, checksum, name] =>
        if part = .dependency ∧ validHash checksum ∧ check name (e.unitName ++ word .specMark)
        then some (afterDependency.activate ((chars (capture checksum)).take 8)) else none
      | _ => none
    else some (.header part hash)

def takeVersion (part : Need) (hash : Bytes) : Line → Option Parser
  | [spark, fsf, release] =>
    if part = .version ∧ check spark (word .spark) ∧ check fsf (word .fsf) ∧ supported release
    then some (afterVersion.activate hash (chars (capture release))) else none
  | _ => none

def headerRow (e : Input) (part : Need) (hash : Bytes) : Line → Option Parser
  | [] => some (.header part hash)
  | tag :: rest =>
    if check tag (word .unitRow) then takeUnit e part hash rest
    else if check tag (word .dependency) then takeDependency e part hash rest
    else if check tag (word .version) then takeVersion part hash rest
    else if check tag (word .graph) then none
    else some (.header part hash)

theorem early_graph (e : Input) (part : Need) (hash : Bytes) (fields : Line) :
    headerRow e part hash (word .graph :: fields) = none := rfl

theorem short_dependency (e : Input) (part : Need) (hash : Bytes) :
    headerRow e part hash [word .dependency] = none := rfl

/-- Search the active owner slots in declaration order at the native
saturated arity. Operand failure never retries a later owner. -/
def locate (e : Input) (row : List String) : Option Key :=
  (selected e.main e.actions e.workers).find? fun key =>
    let candidate := physical e.ns e.main key
    decide (min row.length 57 = candidate.length) && matchesFields (row.take 3) (candidate.take 3)

def register (e : Input) (s : State) (row : List String) : Option State := do
  let key ← locate e row
  if matchesFields row (physical e.ns e.main key) then enter s key else none

theorem locate_exact (e : Input) {row} (short : fits row = true) :
    locate e row = resolve e.ns e.main e.actions e.workers row := by
  have head : fits (row.take 3) = true := by
    apply List.all_eq_true.mpr
    exact fun field mem => List.all_eq_true.mp short field (List.mem_of_mem_take mem)
  unfold locate resolve
  apply congrArg (fun test => (selected e.main e.actions e.workers).find? test)
  funext k
  apply Bool.eq_iff_iff.mpr
  dsimp only
  rw [Bool.and_eq_true, decide_eq_true_eq, saturated_count, fields_exact, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.symm, h.2.2.symm⟩, fun h => ⟨h.1.symm, head, h.2.symm⟩⟩

theorem register_exact (e : Input) (s : State) {row} (short : fits row = true) :
    register e s row = consume e.ns e.main e.actions e.workers s row := by
  unfold register consume
  rw [locate_exact e short]
  cases resolve e.ns e.main e.actions e.workers row with
  | none => rfl
  | some key =>
    by_cases same : row = physical e.ns e.main key
    · have checked := (fields_exact row _).mpr ⟨short, same⟩
      subst row
      simp [checked]
    · have different : matchesFields row (physical e.ns e.main key) ≠ true :=
        fun h => same ((fields_exact _ _).mp h).2
      simp [different, same]

def selectedTag (kind : Bytes) :=
  check kind singletonTag.toList || check kind Kind.direct.tag.toList ||
    check kind Kind.instanceRow.tag.toList || check kind Kind.locking.tag.toList

def graphRow (e : Input) (hash release : Bytes) (s : State) : Line → Option Parser
  | [] => some (.graph hash release s)
  | [_] => none
  | tag :: kind :: tail =>
    if !check tag graphTag.toList then none
    else if check kind (word .finish) then
      if tail.isEmpty then some (afterMarker.activate hash release s) else none
    else if selectedTag kind then
      (register e s ((tag :: kind :: tail).map String.ofList)).map (.graph hash release)
    else some (.graph hash release s)

def transition (e : Input) : Parser → Line → Option Parser
  | .header part hash, row => headerRow e part hash row
  | .graph hash release s, row => graphRow e hash release s row
  | d@(.finished ..), row => if row.isEmpty then some d else none

theorem idle (e : Input) (d : Parser) : transition e d [] = some d := by cases d <;> rfl

inductive Visits (e : Input) (inside : Parser → Prop) : Parser → List Line → Parser → Prop
  | nil {d} : inside d → Visits e inside d [] d
  | cons {d t f row rows} : inside d → transition e d row = some t →
      Visits e inside t rows f → Visits e inside d (row :: rows) f

theorem Visits.start {e inside d f rows} (v : Visits e inside d rows f) : inside d := by
  cases v <;> assumption

theorem Visits.decorate {e inside d f core rows} {note : Line → Prop}
    (visit : Visits e inside d core f) (layout : Ali.Decorated note core rows)
    (ignored : ∀ {s}, inside s → ∀ row, note row → transition e s row = some s) :
    rows.foldlM (transition e) d = some f := by
  induction layout generalizing d with
  | nil => cases visit; rfl
  | insert extra _ ih =>
    rw [List.foldlM_cons, ignored visit.start _ extra]
    exact ih visit
  | keep _ ih =>
    cases visit with
    | cons _ step tail =>
      rw [List.foldlM_cons, step]
      exact ih tail

def inHeader : Parser → Prop
  | .header .. => True
  | _ => False

def inGraph : Parser → Prop
  | .graph .. => True
  | _ => False

variable {u : Job} {ws : List Reader.Worker} {m : Bool} {doc : Document}

theorem header_ignored {s} (h : inHeader s) (row : Line) (note : Ali.HeaderNote u row) :
    transition (original u ws m) s row = some s := by
  cases s with
  | header part hash =>
    cases note with
    | blank => rfl
    | dependency different =>
      simp only [transition, headerRow, check,
        show matchBytes (capture (word .dependency)) (word .unitRow) = false by rfl,
        show matchBytes (capture (word .dependency)) (word .dependency) = true by rfl,
        Bool.false_eq_true, ↓reduceIte, takeDependency, original, miss different]
    | «opaque» other =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
      simp only [transition, headerRow, check, miss other.1, miss other.2.1,
        miss other.2.2.1, miss other.2.2.2, Bool.false_eq_true, ↓reduceIte]
  | graph | finished => contradiction

theorem graph_ignored {e : Input} {s} (h : inGraph s) (row : Line) (note : GraphNote row) :
    transition e s row = some s := by
  cases s with
  | graph hash release seen =>
    cases note with
    | blank => rfl
    | other finish other =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
      simp only [transition, graphRow, selectedTag, check,
        show matchBytes (capture (word .graph)) graphTag.toList = true by rfl,
        miss finish, miss other.1, miss other.2.1, miss other.2.2.1, miss other.2.2.2,
        Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  | header | finished => contradiction

private theorem body_row (capacity : Ali.Capacities u) {tail : Line} (more : tail ≠ []) :
    transition (original u ws m) initial
      (word .unitRow :: ((if m then Ali.mainName else Ali.unitName u) ++ word .bodyMark) ::
        (if m then word .mainFile else Ali.stem u ++ word .adb) :: tail) =
      some (.header (if m then .dependency else .spec) []) := by
  have nameFits : ((if m then Ali.mainName else Ali.unitName u) ++ word .bodyMark).length ≤ Ali.maxWord := by
    have width := capacity.unitWidth
    have fixed : Ali.mainName.length ≤ maxSourceLength := by decide
    rw [List.length_append, show (word .bodyMark).length = 2 by rfl, Ali.maxWord]
    split <;> omega
  have fileFits : (if m then word .mainFile else Ali.stem u ++ word .adb).length ≤ Ali.maxWord := by
    have width := capacity.stemWidth
    split
    · decide
    · rw [List.length_append, show (word .adb).length = 4 by rfl, Ali.maxWord]
      omega
  cases tail with
  | nil => exact (more rfl).elim
  | cons =>
    let name := (if m then Ali.mainName else Ali.unitName u) ++ word .bodyMark
    let file := if m then word .mainFile else Ali.stem u ++ word .adb
    have nameOK : matchBytes (capture name) name = true := hit nameFits
    have fileOK : matchBytes (capture file) file = true := hit fileFits
    change (if matchBytes (capture name) name && matchBytes (capture file) file
      then some (Parser.header (if m then .dependency else .spec) []) else none) = _
    rw [nameOK, fileOK]
    rfl

private theorem spec_row (capacity : Ali.Capacities u) {tail : Line} (more : tail ≠ []) :
    transition (original u ws false) (.header .spec [])
      (word .unitRow :: (Ali.unitName u ++ word .specMark) :: (Ali.stem u ++ word .ads) :: tail) =
      some (.header .dependency []) := by
  have nameFits : (Ali.unitName u ++ word .specMark).length ≤ Ali.maxWord := by
    have width := capacity.unitWidth
    rw [List.length_append, show (word .specMark).length = 2 by rfl, Ali.maxWord]
    omega
  have fileFits : (Ali.stem u ++ word .ads).length ≤ Ali.maxWord := by
    have width := capacity.stemWidth
    rw [List.length_append, show (word .ads).length = 4 by rfl, Ali.maxWord]
    omega
  cases tail with
  | nil => exact (more rfl).elim
  | cons =>
    let name := Ali.unitName u ++ word .specMark
    let file := Ali.stem u ++ word .ads
    have nameOK : matchBytes (capture name) name = true := hit nameFits
    have fileOK : matchBytes (capture file) file = true := hit fileFits
    change (if matchBytes (capture name) name && matchBytes (capture file) file
      then some (Parser.header .dependency []) else none) = _
    rw [nameOK, fileOK]
    rfl

private theorem dependency_row (capacity : Ali.Capacities u) (written : Ali.HeaderFields m doc) :
    transition (original u ws m) (.header .dependency [])
      [word .dependency, Ali.stem u ++ word .ads, doc.timestamp, doc.hash, Ali.unitName u ++ word .specMark] =
      some (.header .version doc.hash) := by
  have nameFits : (Ali.unitName u ++ word .specMark).length ≤ Ali.maxWord := by
    have width := capacity.unitWidth
    rw [List.length_append, show (word .specMark).length = 2 by rfl, Ali.maxWord]
    omega
  have fileFits : (Ali.stem u ++ word .ads).length ≤ Ali.maxWord := by
    have width := capacity.stemWidth
    rw [List.length_append, show (word .ads).length = 4 by rfl, Ali.maxWord]
    omega
  have fitsHash : doc.hash.length ≤ Ali.maxWord := by rw [written.eight]; decide
  have good : validHash doc.hash = true := by
    change (!(capture doc.hash).long && decide ((capture doc.hash).data.length = 8) &&
      (chars (capture doc.hash)).all Ali.hexadecimal) = true
    rw [Ali.Native.chars_capture fitsHash, Ali.Native.captured fitsHash,
      List.length_map, written.eight, List.all_eq_true.mpr written.hex]
    rfl
  simp only [transition, headerRow, check,
    show matchBytes (capture (word .dependency)) (word .unitRow) = false by rfl,
    show matchBytes (capture (word .dependency)) (word .dependency) = true by rfl,
    Bool.false_eq_true, ↓reduceIte, takeDependency, original, hit fileFits, hit nameFits,
    good, and_self, Ali.Native.chars_capture fitsHash, List.take_of_length_le (Nat.le_of_eq written.eight),
    afterDependency, Section.activate]

theorem header_visits (capacity : Ali.Capacities u) (written : Ali.HeaderFields m doc) :
    Visits (original u ws m) inHeader initial (Ali.headerRows u m doc) (.header .version doc.hash) := by
  cases m
  · exact .cons trivial (body_row capacity written.bodyFields)
      (.cons trivial (spec_row capacity (written.specFields rfl))
        (.cons trivial (dependency_row capacity written) (.nil trivial)))
  · exact .cons trivial (body_row capacity written.bodyFields)
      (.cons trivial (dependency_row capacity written) (.nil trivial))

theorem version_row (e : Input) (compatible : Ali.Compatible doc.release) :
    transition e (.header .version doc.hash) (Ali.versionRow doc.release) =
      some (.graph doc.hash doc.release []) := by
  have good : supported doc.release = true := by
    have ok := (Ali.supported_iff _).mpr compatible
    change (!(capture doc.release).long && Ali.supported (chars (capture doc.release))) = true
    rw [Ali.Native.chars_capture compatible.width, Ali.Native.captured compatible.width, ok]
    rfl
  change (if Need.version = .version ∧ check (word .spark) (word .spark) ∧
      check (word .fsf) (word .fsf) ∧ supported doc.release
    then some (Parser.graph doc.hash (chars (capture doc.release)) []) else none) = _
  rw [good, Ali.Native.chars_capture compatible.width]
  rfl

theorem graph_selected (e : Input) (hash release : Bytes) (s : State) (k : Key) :
    transition e (.graph hash release s) (printedLine e.ns e.main k) =
      (register e s ((printedLine e.ns e.main k).map String.ofList)).map (.graph hash release) := by
  cases k with
  | worker kind i => cases kind <;> rfl
  | _ => rfl

theorem graph_visits {e : Input} {s t : State} {keys : List Key} (hash release : Bytes)
    (widths : ∀ k, active e.main e.actions e.workers k = true → fits (physical e.ns e.main k) = true)
    (scan : (keys.map (physical e.ns e.main)).foldlM (consume e.ns e.main e.actions e.workers) s = some t) :
    Visits e inGraph (.graph hash release s) (keys.map (printedLine e.ns e.main)) (.graph hash release t) := by
  induction keys generalizing s with
  | nil =>
    have same : s = t := by simpa using scan
    subst t
    exact .nil trivial
  | cons k tail ih =>
    rw [List.map_cons, List.foldlM_cons] at scan
    cases first : consume e.ns e.main e.actions e.workers s (physical e.ns e.main k) with
    | none => rw [first] at scan; contradiction
    | some next =>
      rw [first, Option.bind_eq_bind, Option.bind_some] at scan
      obtain ⟨j, _, _, _, enabled, same⟩ := consume_exact first
      have short := widths j enabled
      rw [← same] at short
      refine .cons trivial ?_ (ih scan)
      have row : (printedLine e.ns e.main k).map String.ofList = physical e.ns e.main k := by
        simp [printedLine, List.map_map, Function.comp_def]
      rw [graph_selected, row, register_exact e s short, first]
      rfl

end Native
end Silver.Packages.ProtectedObjects.StaticTasks.Graph
