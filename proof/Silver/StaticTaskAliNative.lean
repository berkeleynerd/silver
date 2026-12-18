module

public import Silver.StaticTaskAliBytes
public import Silver.StaticTaskAliRows
public import Silver.PeriodicAliSource
public meta import Silver.ProtectedToolLiterals

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Graph.Native
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Driver (Job)
open Ali (Bytes Line Document Header)
open Ali.Native (Fragment)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def headerCall : Fragment (Input → Need → Bytes → Line → Option Parser) :=
  ⟨driver_chars% "Header_Row (State, Row, Main, Stem, Unit_Name);", headerRow⟩

def graphCall : Fragment (Input → Bytes → Bytes → State → Line → Option Parser) :=
  ⟨driver_chars% "Graph_Row (State, Row, Main, Has_Entry, Source, Unit_Name, Info, Workers);", graphRow⟩

/-- Graph_Row writes the producer's own flag for the ten-word row.
The consumer's five-word row still follows the common worker scan.
A graph record is rejected in the header and after the end marker. -/
def periodicCall : Fragment (Input → Parser → Option Parser) :=
  ⟨driver_chars% r###"         --  Check_Timing has already checked the periodic worker, the
         --  protected target and all five runtime callees on this row.
         if Periodic (Workers) and then Row.Count = 10 then
            State.Good := not Main and then not State.Calls (Producer (Workers));
            State.Calls (Producer (Workers)) := True;
            return;
         end if;"###,
    fun e state =>
      match state with
      | .graph hash release seen =>
        if e.main || decide (Key.worker .direct e.producer ∈ seen) then none else
          some (.graph hash release (.worker .direct e.producer :: seen))
      | _ => none⟩

def common (e : Input) (state : Parser) (row : Line) : Option Parser :=
  if Periodic.isCall e.timing row then periodicCall.run e state else transition e state row

/-- On every input row and initial state, the native producer flag write
is precisely the transition for the projected protected edge. This proof
uses the original inventory and its field widths, never the call result. -/
theorem common_eq {u : Job} {ws : List Reader.Worker} {m : Bool}
    (widths : Widths u ws) (unique : Identified u ws m) (state : Parser) (row : Line) :
    let e := original u ws m
    common e state row = transition e state (Periodic.project e.timing row) := by
  let e := original u ws m
  change common e state row = transition e state (Periodic.project e.timing row)
  rw [common, Periodic.project]
  split
  · rename_i on
    have index := Periodic.producer_index (ws := ws) (Periodic.timed_call on)
    cases state with
    | header | finished => rfl
    | graph hash release seen =>
      change periodicCall.run e (.graph hash release seen) =
        transition e (.graph hash release seen) (printedLine e.ns e.main (.worker .direct e.producer))
      rw [graph_selected]
      have strings : (printedLine e.ns e.main (.worker .direct e.producer)).map String.ofList =
          physical e.ns e.main (.worker .direct e.producer) := by
        simp [printedLine, List.map_map, Function.comp_def]
      rw [strings]
      cases m
      · have activeCall : active false u.analysis.packageInfo.protectedRoutineCount ws.length
            (.worker .direct e.producer) = true :=
          Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true index⟩
        have resolved : resolve e.ns e.main e.actions e.workers
            (physical e.ns e.main (.worker .direct e.producer)) = some (.worker .direct e.producer) :=
          choose unique activeCall
        have fit : fits (physical e.ns e.main (.worker .direct e.producer)) = true :=
          widths.rows false _ activeCall
        rw [register_exact e seen fit, consume, resolved]
        by_cases duplicate : Key.worker .direct (Periodic.producer.run ws) ∈ seen <;>
          simp [enter, ordered, pattern, periodicCall, duplicate, e, original]
      · rfl
  · rfl

abbrev Combined := Parser × Entries.Seen × Periodic.Seen

/-- The additional census runs on the same physical row as the common
worker graph and the entry tail. A periodic direct call contributes its
protected edge to the common bitset only after all six callees match. -/
def dispatch : Fragment (Input → Step Combined) :=
  ⟨driver_chars% r###"if Periodic (Workers) then
               Check_Timing (State, Row, Main, Has_Entry, Source, Unit_Name, Info, Workers);
            end if;
            if State.Good then
               case State.Part is
                  when Need_Body .. Need_Version => "### ++ headerCall.source ++
    driver_chars% r###"
                  when Graph => "### ++ graphCall.source ++ driver_chars% r###"
                  when Finished => State.Good := False;
               end case;
            end if;"###,
   fun e curr row tail => do
     let timing ← Periodic.inspector.run e.timing curr.2.2 row
     let next ← if Periodic.isCall e.timing row then periodicCall.run e curr.1
       else if row.isEmpty then some curr.1 else
       match curr.1 with
       | .header part hash => headerCall.run e part hash row
       | .graph hash release seen => graphCall.run e hash release seen row
       | .finished .. => none
     let entries ← Entries.inspect.run e.entries curr.2.1 row tail
     return (next, entries, timing)⟩

def paired (e : Input) (curr : Combined) (row : Line) : Option Combined := do
  let timing ← Periodic.advance e.timing curr.2.2 row
  let next ← common e curr.1 row
  let entries ← Entries.advance e.entries curr.2.1 row
  return (next, entries, timing)

theorem dispatch_eq (e : Input) : canonical (dispatch.run e) = paired e := by
  funext state row
  obtain ⟨parser, seen, timing⟩ := state
  simp only [canonical, dispatch, paired, common]
  cases Periodic.isCall e.timing row <;> cases parser <;> cases row <;> rfl

theorem paired_idle (e : Input) (s : Combined) : paired e s [] = some s := by
  rw [paired, common, show Periodic.isCall e.timing [] = false by rfl, idle]
  rfl

theorem pair_rows {e : Input} {rows : List Line} {a b : Parser} {s t : Entries.Seen}
    {p q : Periodic.Seen}
    (agree : ∀ state row, common e state row = transition e state (Periodic.project e.timing row))
    (ordinary : (rows.map (Periodic.project e.timing)).foldlM (transition e) a = some b)
    (added : rows.foldlM (Entries.advance e.entries) s = some t)
    (timing : rows.foldlM (Periodic.advance e.timing) p = some q) :
    rows.foldlM (paired e) (a, s, p) = some (b, t, q) := by
  induction rows generalizing a s p with
  | nil =>
    have eq : a = b := by simpa using ordinary
    have more : s = t := by simpa using added
    have time : p = q := by simpa using timing
    rw [eq, more, time]
    rfl
  | cons row rows ih =>
    rw [List.map_cons] at ordinary
    rw [List.foldlM_cons] at ordinary added timing ⊢
    obtain ⟨next, h, rest⟩ := Option.bind_eq_some_iff.mp ordinary
    obtain ⟨seen, j, extra⟩ := Option.bind_eq_some_iff.mp added
    obtain ⟨clock, k, tail⟩ := Option.bind_eq_some_iff.mp timing
    have step : paired e (a, s, p) row = some (next, seen, clock) := by simp [paired, agree, h, j, k]
    rw [step]
    exact ih rest extra tail

open scoped Classical in
def coverage : Fragment (Input → Combined → Bool) :=
  ⟨driver_chars% r###"State.Part = Finished and then State.Root and then State.Singleton = (not Main)
      and then ("### ++ Periodic.coverage.source ++ driver_chars% r###")
      and then ("### ++ Entries.coverage.source ++ driver_chars% r###")
      and then (for all R in Packages.Routine_Index =>
        State.Actions (R) = (not Main and then R <= Info.Protected_Routine_Count))
      and then (for all I in Tasks.Worker_Index =>
        State.Instances (I) = (not Main and then I <= Workers.Count)
        and then State.Calls (I) = State.Instances (I)
        and then State.Locks (I) = State.Instances (I))"###,
   fun e state =>
     match state.1 with
     | .finished _ _ seen => decide (CoveredFlags e.main e.actions e.workers seen) &&
         Periodic.coverage.run e.timing state.2.2 && Entries.coverage.run e.entries state.2.1
     | _ => false⟩

/-- Only a simultaneous EOF with State.Good reaches this continuation.
The section indices encode the U and D checks made before Graph. -/
def outputs : Fragment (Input → Combined → Option Header) :=
  ⟨driver_chars% r###"Spec_Checksum := State.Spec_Hash;
      Release := State.Release;
      Good := State.Good and then EOF and then Covered (State, Main, Has_Entry, Info, Workers);"###,
   fun e state =>
     if coverage.run e state then
       match state.1 with
       | .finished hash release _ => some ⟨true, !e.main, true, hash, release⟩
       | _ => none
     else none⟩

inductive Side | left | right

def opening : Side → Fragment (Bytes → Bytes → Bytes)
  | .left => ⟨driver_chars% r###"Left := C_Open (Interfaces.C.To_C (Final), Interfaces.C.To_C ("rb"));"###,
      fun final _ => final⟩
  | .right => ⟨driver_chars% r###"Right := C_Open (Interfaces.C.To_C (Phase_One), Interfaces.C.To_C ("rb"));"###,
      fun _ phase => phase⟩

/-- The private file observation supplies bytes only for successful
opens, zero stream error indicators and successful closes. Mismatched
bytes or EOF, failed checks, or incomplete flags return no header. -/
def reader : Fragment (Input → Bytes → Bytes → Option Header) :=
  ⟨(opening .left).source ++ driver_chars% "\n      " ++ (opening .right).source ++
    driver_chars% r###"
      State.Good := Left /= System.Null_Address and then Right /= System.Null_Address;
      "### ++ (readerLoop dispatch).source ++ driver_chars% r###"
      if Left /= System.Null_Address then A := C_Close (Left); State.Good := State.Good and then A = 0; end if;
      if Right /= System.Null_Address then B := C_Close (Right); State.Good := State.Good and then B = 0; end if;
      "### ++ outputs.source,
   fun e final phase =>
     ((readerLoop dispatch).run e ((opening .left).run final phase)
       ((opening .right).run final phase) (clean (initial, [], []))).bind fun s => outputs.run e s.state⟩

def arguments (unit : Job) (workers : List Reader.Worker) (main : Bool) (stem : String) : Input :=
  let ns := names (String.ofList ∘ Ali.Native.spellingCode.run unit) unit.analysis.packageInfo workers
  ⟨main, stem.toList, ns.libraryName.toList, ns, unit.analysis.packageInfo.protectedRoutineCount,
    workers.length, Entries.usesEntry.run (text unit.sources) unit.analysis.packageInfo,
    Periodic.enabled.run workers, Periodic.producer.run workers,
    Periodic.aligned.run workers (Entries.usesEntry.run (text unit.sources) unit.analysis.packageInfo)⟩

def readUnit (unit : Job) (workers : List Reader.Worker) (main : Bool) (stem : String)
    (final phase : Bytes) : Option Header :=
  reader.run (arguments unit workers main stem) final phase

variable {u : Job} {ws : List Reader.Worker} {m : Bool} {doc : Document}
  {final phase : Bytes} {stem : String}

private theorem input_eq (capacity : Ali.Capacities u) (actual : stem.toList = Ali.stem u) :
    arguments u ws m stem = original u ws m := by
  simp only [arguments, native_names, actual, library_spelling capacity, original, Entries.uses_entry]

private theorem trailing_blank {e : Input} (hash release : Bytes) (seen : State) {rows : List Line}
    (blank : ∀ row ∈ rows, row = []) :
    rows.foldlM (transition e) (.finished hash release seen) = some (.finished hash release seen) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rw [List.foldlM_cons, blank row (.head _), idle]
    exact ih (fun r mem => blank r (.tail _ mem))

private theorem mapped_header {rows core} (e : Periodic.Env)
    (decorated : Ali.Decorated (Ali.HeaderNote u) core rows)
    (preserved : ∀ row ∈ core, Periodic.project e row = row) :
    rows.map (Periodic.project e) = rows := by
  induction decorated with
  | nil => rfl
  | @insert row core rows note _ ih =>
    have skip : Periodic.project e row = row := by
      cases note with
      | blank | dependency => rfl
      | @«opaque» tag rest other =>
        exact Periodic.project_header e tag
          (fun eq => other (by rw [eq]; exact .tail _ (.tail _ (.tail _ (.head _))))) rest
    rw [List.map_cons, skip, ih preserved]
  | keep _ ih =>
    rw [List.map_cons, preserved _ (.head _), ih (fun r mem => preserved _ (.tail _ mem))]

/-- Run the decorated physical rows with their real section states. The
same successful graph scan supplies the native array check at the end. -/
theorem rows_run (printed : Printed u ws m final phase doc) (capacity : Ali.Capacities u)
    (widths : Widths u ws) (unique : Identified u ws m) :
    ∃ seen, ((printed.header ++ Ali.versionRow doc.release ::
      (printed.body ++ Ali.endMarker :: printed.trailing)).map
        (Periodic.project (original u ws m).timing)).foldlM
        (transition (original u ws m)) initial = some (.finished doc.hash doc.release seen) ∧
      CoveredFlags m u.analysis.packageInfo.protectedRoutineCount ws.length seen := by
  let e := original u ws m
  have headers := (header_visits (ws := ws) capacity printed.fields).decorate printed.headers
    (fun h row note => header_ignored h row note)
  obtain ⟨seen, scan, full⟩ := emitted_ok unique printed.emitted
  have body := (graph_visits (e := e) doc.hash doc.release (widths.rows m) scan).decorate printed.rows
    (fun h row note => graph_ignored h row note)
  refine ⟨seen, ?_, (covered_flags scan).mp full⟩
  have marker : transition e (.graph doc.hash doc.release seen) Ali.endMarker =
      some (.finished doc.hash doc.release seen) := rfl
  have stable : ∀ row ∈ Ali.headerRows u m doc, Periodic.project e.timing row = row := by
    cases m <;> simp only [Ali.headerRows, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] <;>
      intro row mem <;> repeat' first | exact rfl | rcases mem with rfl | mem
  have header := mapped_header e.timing printed.headers stable
  have sameVersion : Periodic.project e.timing (Ali.versionRow doc.release) =
      Ali.versionRow doc.release := rfl
  rw [List.map_append, header, List.map_cons, sameVersion, List.map_append, List.map_cons,
    Periodic.project_marker, Periodic.project_blank _ printed.blank,
    List.foldlM_append, headers, Option.bind_eq_bind, Option.bind_some, List.foldlM_cons,
    version_row _ printed.version, Option.bind_eq_bind, Option.bind_some, List.foldlM_append]
  change (((printed.body.map (Periodic.project (Periodic.context u ws m))).foldlM
    (transition e) (.graph doc.hash doc.release [])).bind _) = _
  rw [body, Option.bind_some, List.foldlM_cons, marker]
  exact trailing_blank _ _ _ printed.blank

private theorem skip_header {rows core} (e : Entries.Env)
    (headers : Ali.Decorated (Ali.HeaderNote u) core rows) (s : Entries.Seen) :
    rows.foldlM (Entries.advance e) s = core.foldlM (Entries.advance e) s := by
  induction headers generalizing s with
  | nil => rfl
  | @insert row core rows note _ ih =>
    have unused : Entries.relevant e row = false := by
      cases note with
      | blank | dependency => rfl
      | @«opaque» tag rest other =>
        have tagDiff : tag ≠ graphTag.toList := fun eq => other (by rw [eq]; exact .tail _ (.tail _ (.tail _ (.head _))))
        cases rest <;> simp [Entries.relevant, tagDiff]
    have skip : Entries.advance e s row = some s := by
      simp [Entries.advance, Entries.selected_eq, unused]
    rw [List.foldlM_cons, skip]
    exact ih s
  | @keep row core rows _ ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    cases Entries.advance e s row with
    | none => rfl
    | some seen => exact ih seen

theorem extra_rows (printed : Printed u ws m final phase doc)
    (widths : Widths u ws) (unique : Identified u ws m) :
    ∃ seen, (printed.header ++ Ali.versionRow doc.release ::
      (printed.body ++ Ali.endMarker :: printed.trailing)).foldlM
        (Entries.advance (original u ws m).entries) [] = some seen ∧
      Entries.coverage.run (original u ws m).entries seen = true := by
  let e := (original u ws m).entries
  have audit : Entries.audit e printed.body = true := entry_audit printed widths unique
  cases body : printed.body.foldlM (Entries.advance e) [] with
  | none => simp [Entries.audit, body] at audit
  | some seen =>
    refine ⟨seen, ?_, by simpa [Entries.audit, body] using audit⟩
    have head : printed.header.foldlM (Entries.advance e) [] = some [] := by
      rw [skip_header e printed.headers]
      cases m <;> rfl
    have version : Entries.advance e [] (Ali.versionRow doc.release) = some [] := rfl
    have marker : Entries.advance e seen Ali.endMarker = some seen := by
      have absent : Entries.relevant e Ali.endMarker = false := by
        change (true && (false || (e.has && false))) = false
        simp
      simp [Entries.advance, Entries.selected_eq, absent]
    have blank {rows : List Line} (empty : ∀ row ∈ rows, row = []) :
        rows.foldlM (Entries.advance e) seen = some seen := by
      induction rows with
      | nil => rfl
      | cons row rest ih =>
        rw [List.foldlM_cons, empty _ (.head _)]
        exact ih (fun r mem => empty _ (.tail _ mem))
    rw [List.foldlM_append, head, Option.bind_eq_bind, Option.bind_some, List.foldlM_cons,
      version, Option.bind_eq_bind, Option.bind_some, List.foldlM_append, body, Option.bind_eq_bind,
      Option.bind_some, List.foldlM_cons, marker]
    exact blank printed.blank

theorem readUnit_exact (printed : Printed u ws m final phase doc) (capacity : Ali.Capacities u)
    (widths : Widths u ws) (unique : Identified u ws m) (aligned : Periodic.Aligned u ws)
    (actual : stem.toList = Ali.stem u) :
    readUnit u ws m stem final phase = some ⟨true, !m, true, doc.hash, doc.release⟩ := by
  obtain ⟨seen, rows, full⟩ := rows_run printed capacity widths unique
  obtain ⟨more, extras, checked⟩ := extra_rows printed widths unique
  obtain ⟨timing, layout, all⟩ := printed.timing
  have timeRows := Periodic.scan_complete (widths.timing m) (distinct_timing widths unique) aligned layout
  have timeChecked : Periodic.coverage.run (original u ws m).timing timing = true :=
    (Periodic.coverage_exact _ _).mpr all
  have run := run_layout (d := (initial, [], [])) (e := (.finished doc.hash doc.release seen, more, timing))
    printed.paired printed.layout dispatch (original u ws m)
    (by rw [dispatch_eq]; exact paired_idle _) (by rw [dispatch_eq]; exact pair_rows (common_eq widths unique) rows extras timeRows)
  rw [readUnit, input_eq capacity actual]
  simp only [reader, opening, run, Option.bind_some]
  change outputs.run (original u ws m) (.finished doc.hash doc.release seen, more, timing) = _
  have complete : coverage.run (original u ws m) (.finished doc.hash doc.release seen, more, timing) = true := by
    simp only [coverage, checked, timeChecked, Bool.and_true, decide_eq_true_eq]
    exact full
  exact ite_eq_left (t := some (⟨true, !m, true, doc.hash, doc.release⟩ : Header))
    (e := none) complete

private theorem extra_seen {e : Input} {rows : List Line} {before after : Combined}
    (checked : rows.foldlM (paired e) before = some after) :
    rows.foldlM (Entries.advance e.entries) before.2.1 = some after.2.1 ∧
      rows.foldlM (Periodic.advance e.timing) before.2.2 = some after.2.2 := by
  induction rows generalizing before with
  | nil =>
    have eq : before = after := by simpa using checked
    rw [eq]; exact ⟨rfl, rfl⟩
  | cons row rest ih =>
    rw [List.foldlM_cons] at checked
    obtain ⟨mid, first, more⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨timing, seenTime, thenGraph⟩ := Option.bind_eq_some_iff.mp first
    obtain ⟨_, _, second⟩ := Option.bind_eq_some_iff.mp thenGraph
    obtain ⟨extra, seen, output⟩ := Option.bind_eq_some_iff.mp second
    have eq := Option.some.inj output
    rw [List.foldlM_cons, List.foldlM_cons, seen, seenTime]
    rw [← eq] at more
    exact ih more

private theorem returned {e : Input} {d : Combined} {h : Header} (ok : outputs.run e d = some h) :
    Entries.coverage.run e.entries d.2.1 = true ∧ Periodic.covered e.timing d.2.2 = true := by
  have full : coverage.run e d = true := by
    by_cases pass : coverage.run e d = true
    · exact pass
    · simp [outputs, pass] at ok
  simp only [coverage] at full
  split at full
  · simp only [Bool.and_eq_true] at full
    exact ⟨full.2, full.1.2⟩
  · contradiction

/-- Necessity for arbitrary well-tokenized ALI bytes. No producer census,
successful source audit or agreement between the two phases is assumed.
Malformed entries cannot be concealed by making the same edit twice. -/
theorem readUnit_records {rows : List Line} {h : Header} (physical : Ali.Layout final rows)
    (ok : readUnit u ws m stem final phase = some h) :
    final = phase ∧ Entries.Census (Entries.context u ws m) rows ∧
      Periodic.audit (Periodic.context u ws m) rows = true := by
  let e := arguments u ws m stem
  change (((readerLoop dispatch).run e final phase (clean (initial, [], []))).bind
    fun s => outputs.run e s.state) = some h at ok
  obtain ⟨stream, compared, result⟩ := Option.bind_eq_some_iff.mp ok
  have same : final = phase := same_bytes (dispatch.run e) compared
  rw [decode_layout same physical dispatch e (by rw [dispatch_eq]; exact paired_idle _),
    dispatch_eq, Option.map_eq_some_iff] at compared
  obtain ⟨state, steps, rfl⟩ := compared
  obtain ⟨scan, check⟩ := extra_seen steps
  obtain ⟨full, present⟩ := returned result
  have source : e.entries = Entries.context u ws m := by
    simp only [e, Input.entries, arguments, native_names, Entries.uses_entry, Entries.context]
  have timing : e.timing = Periodic.context u ws m := by
    simp only [e, Input.timing, arguments, native_names, Entries.uses_entry, Periodic.context]
  refine ⟨same, ?_, ?_⟩
  · rw [← source]
    apply Entries.audit_sound
    change rows.foldlM (Entries.advance e.entries) [] = some state.2.1 at scan
    rw [Entries.audit, scan]
    exact full
  · change rows.foldlM (Periodic.advance e.timing) [] = some state.2.2 at check
    rw [← timing, Periodic.audit, check]
    exact present

theorem readUnit_entries {rows : List Line} {h : Header} (physical : Ali.Layout final rows)
    (ok : readUnit u ws m stem final phase = some h) :
    final = phase ∧ Entries.Census (Entries.context u ws m) rows :=
  let records := readUnit_records physical ok
  ⟨records.1, records.2.1⟩

theorem readUnit_periodic {rows : List Line} {h : Header} (physical : Ali.Layout final rows)
    (widths : Widths u ws) (ok : readUnit u ws m stem final phase = some h) :
    final = phase ∧ Periodic.Census (Periodic.context u ws m) rows :=
  let records := readUnit_records physical ok
  ⟨records.1, Periodic.audit_sound (widths.timing m) records.2.2⟩

theorem refines (printed : Printed u ws m final phase doc) (capacity : Ali.Capacities u)
    (widths : Widths u ws) (unique : Identified u ws m) (aligned : Periodic.Aligned u ws)
    (actual : stem.toList = Ali.stem u) :
    readUnit u ws m stem final phase = read u ws m final phase :=
  (readUnit_exact printed capacity widths unique aligned actual).trans
    (read_printed printed capacity widths unique aligned).symm

end Silver.Packages.ProtectedObjects.StaticTasks.Graph.Native
