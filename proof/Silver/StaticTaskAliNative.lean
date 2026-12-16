module

public import Silver.StaticTaskAliBytes
public import Silver.StaticTaskAliRows
public import Silver.StaticTaskWidths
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

abbrev Combined := Parser × Entries.Seen

/-- The old graph columns and the additional entry columns are disjoint.
Any failing transition ends the read. Their successful transitions run
over the same physical rows, never independently supplied ALI streams. -/
def dispatch : Fragment (Input → Step Combined) :=
  ⟨driver_chars% r###"case State.Part is
               when Need_Body .. Need_Version => "### ++ headerCall.source ++
    driver_chars% r###"
               when Graph => "### ++ graphCall.source ++ driver_chars% r###"
               when Finished => State.Good := False;
            end case;"###,
   fun e curr row tail => do
     let next ← if row.isEmpty then some curr.1 else
       match curr.1 with
       | .header part hash => headerCall.run e part hash row
       | .graph hash release seen => graphCall.run e hash release seen row
       | .finished .. => none
     let entries ← Entries.inspect.run e.entries curr.2 row tail
     return (next, entries)⟩

def paired (e : Input) (curr : Combined) (row : Line) : Option Combined := do
  let next ← transition e curr.1 row
  let entries ← Entries.advance e.entries curr.2 row
  return (next, entries)

theorem dispatch_eq (e : Input) : canonical (dispatch.run e) = paired e := by
  funext state row
  obtain ⟨parser, seen⟩ := state
  cases parser <;> cases row <;> rfl

theorem paired_idle (e : Input) (s : Combined) : paired e s [] = some s := by
  rw [paired, idle]
  rfl

theorem pair_rows {e : Input} {rows : List Line} {a b : Parser} {s t : Entries.Seen}
    (ordinary : rows.foldlM (transition e) a = some b)
    (added : rows.foldlM (Entries.advance e.entries) s = some t) :
    rows.foldlM (paired e) (a, s) = some (b, t) := by
  induction rows generalizing a s with
  | nil =>
    have eq : a = b := by simpa using ordinary
    have more : s = t := by simpa using added
    rw [eq, more]
    rfl
  | cons row rows ih =>
    rw [List.foldlM_cons] at ordinary added ⊢
    cases first : transition e a row with
    | none => rw [first] at ordinary; contradiction
    | some next =>
      cases second : Entries.advance e.entries s row with
      | none => rw [second] at added; contradiction
      | some seen =>
        have step : paired e (a, s) row = some (next, seen) := by simp [paired, first, second]
        rw [step]
        exact ih (by simpa [first] using ordinary) (by simpa [second] using added)

open scoped Classical in
def coverage : Fragment (Input → Combined → Bool) :=
  ⟨driver_chars% r###"State.Part = Finished and then State.Root and then State.Singleton = (not Main)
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
         Entries.coverage.run e.entries state.2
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
       ((opening .right).run final phase) (clean (initial, []))).bind fun s => outputs.run e s.state⟩

def arguments (unit : Job) (workers : List Reader.Worker) (main : Bool) (stem : String) : Input :=
  let ns := names (String.ofList ∘ Ali.Native.spellingCode.run unit) unit.analysis.packageInfo workers
  ⟨main, stem.toList, ns.libraryName.toList, ns, unit.analysis.packageInfo.protectedRoutineCount,
    workers.length, Entries.usesEntry.run (text unit.sources) unit.analysis.packageInfo⟩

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

/-- Run the decorated physical rows with their real section states. The
same successful graph scan supplies the native array check at the end. -/
theorem rows_run (printed : Printed u ws m final phase doc) (capacity : Ali.Capacities u)
    (widths : Widths u ws) (unique : Identified u ws m) :
    ∃ seen, (printed.header ++ Ali.versionRow doc.release ::
      (printed.body ++ Ali.endMarker :: printed.trailing)).foldlM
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
  rw [List.foldlM_append, headers, Option.bind_eq_bind, Option.bind_some, List.foldlM_cons,
    version_row _ printed.version, Option.bind_eq_bind, Option.bind_some, List.foldlM_append]
  change ((printed.body.foldlM (transition e) (.graph doc.hash doc.release [])).bind _) = _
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
    (widths : Widths u ws) (unique : Identified u ws m) (actual : stem.toList = Ali.stem u) :
    readUnit u ws m stem final phase = some ⟨true, !m, true, doc.hash, doc.release⟩ := by
  obtain ⟨seen, rows, full⟩ := rows_run printed capacity widths unique
  obtain ⟨more, extras, checked⟩ := extra_rows printed widths unique
  have run := run_layout (d := (initial, [])) (e := (.finished doc.hash doc.release seen, more))
    printed.paired printed.layout dispatch (original u ws m)
    (by rw [dispatch_eq]; exact paired_idle _) (by rw [dispatch_eq]; exact pair_rows rows extras)
  rw [readUnit, input_eq capacity actual]
  simp only [reader, opening, run, Option.bind_some]
  change outputs.run (original u ws m) (.finished doc.hash doc.release seen, more) = _
  have complete : coverage.run (original u ws m) (.finished doc.hash doc.release seen, more) = true := by
    simp only [coverage, checked, Bool.and_true, decide_eq_true_eq]
    exact full
  exact ite_eq_left (t := some (⟨true, !m, true, doc.hash, doc.release⟩ : Header))
    (e := none) complete

private theorem extra_seen {e : Input} {rows : List Line} {before after : Combined}
    (checked : rows.foldlM (paired e) before = some after) :
    rows.foldlM (Entries.advance e.entries) before.2 = some after.2 := by
  induction rows generalizing before with
  | nil =>
    have eq : before = after := by simpa using checked
    rw [eq]; rfl
  | cons row rest ih =>
    rw [List.foldlM_cons] at checked ⊢
    obtain ⟨mid, first, more⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨_, _, second⟩ := Option.bind_eq_some_iff.mp first
    obtain ⟨extra, seen, output⟩ := Option.bind_eq_some_iff.mp second
    have eq := Option.some.inj output
    rw [seen]
    rw [← eq] at more
    exact ih more

private theorem returned {e : Input} {d : Combined} {h : Header} (ok : outputs.run e d = some h) :
    Entries.coverage.run e.entries d.2 = true := by
  have full : coverage.run e d = true := by
    by_cases pass : coverage.run e d = true
    · exact pass
    · simp [outputs, pass] at ok
  simp only [coverage] at full
  split at full
  · exact (Bool.and_eq_true_iff.mp full).2
  · contradiction

/-- Necessity for arbitrary well-tokenized ALI bytes. No producer census,
successful source audit or agreement between the two phases is assumed.
Malformed entries cannot be concealed by making the same edit twice. -/
theorem readUnit_entries {rows : List Line} {h : Header} (physical : Ali.Layout final rows)
    (ok : readUnit u ws m stem final phase = some h) :
    final = phase ∧ Entries.Census (Entries.context u ws m) rows := by
  let e := arguments u ws m stem
  change (((readerLoop dispatch).run e final phase (clean (initial, []))).bind
    fun s => outputs.run e s.state) = some h at ok
  obtain ⟨stream, compared, result⟩ := Option.bind_eq_some_iff.mp ok
  have same : final = phase := same_bytes (dispatch.run e) compared
  rw [decode_layout same physical dispatch e (by rw [dispatch_eq]; exact paired_idle _),
    dispatch_eq, Option.map_eq_some_iff] at compared
  obtain ⟨state, steps, rfl⟩ := compared
  have scan := extra_seen steps
  have full : Entries.coverage.run e.entries state.2 = true := returned result
  have source : e.entries = Entries.context u ws m := by
    simp only [e, Input.entries, arguments, native_names, Entries.uses_entry, Entries.context]
  refine ⟨same, ?_⟩
  rw [← source]
  apply Entries.audit_sound
  change rows.foldlM (Entries.advance e.entries) [] = some state.2 at scan
  rw [Entries.audit, scan]
  exact full

theorem refines (printed : Printed u ws m final phase doc) (capacity : Ali.Capacities u)
    (widths : Widths u ws) (unique : Identified u ws m) (actual : stem.toList = Ali.stem u) :
    readUnit u ws m stem final phase = read u ws m final phase :=
  (readUnit_exact printed capacity widths unique actual).trans
    (read_printed printed capacity widths unique).symm

end Silver.Packages.ProtectedObjects.StaticTasks.Graph.Native
