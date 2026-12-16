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
  ⟨driver_chars% "Graph_Row (State, Row, Main, Source, Unit_Name, Info, Workers);", graphRow⟩

def dispatch : Fragment (Input → Step Parser) :=
  ⟨driver_chars% r###"case State.Part is
               when Need_Body .. Need_Version => "### ++ headerCall.source ++
    driver_chars% r###"
               when Graph => "### ++ graphCall.source ++ driver_chars% r###"
               when Finished => State.Good := False;
            end case;"###,
   fun e state row =>
     if row.isEmpty then some state else
     match state with
     | .header part hash => headerCall.run e part hash row
     | .graph hash release seen => graphCall.run e hash release seen row
     | .finished .. => none⟩

theorem dispatch_eq (e : Input) : dispatch.run e = transition e := by
  funext state row
  cases state <;> cases row <;> rfl

open scoped Classical in
def coverage : Fragment (Input → Parser → Bool) :=
  ⟨driver_chars% r###"State.Part = Finished and then State.Root and then State.Singleton = (not Main)
      and then (for all R in Packages.Routine_Index =>
        State.Actions (R) = (not Main and then R <= Info.Protected_Routine_Count))
      and then (for all I in Tasks.Worker_Index =>
        State.Instances (I) = (not Main and then I <= Workers.Count)
        and then State.Calls (I) = State.Instances (I)
        and then State.Locks (I) = State.Instances (I))"###,
   fun e state =>
     match state with
     | .finished _ _ seen => decide (CoveredFlags e.main e.actions e.workers seen)
     | _ => false⟩

/-- Only a simultaneous EOF with State.Good reaches this continuation.
The section indices encode the U and D checks made before Graph. -/
def outputs : Fragment (Input → Parser → Option Header) :=
  ⟨driver_chars% r###"Spec_Checksum := State.Spec_Hash;
      Release := State.Release;
      Good := State.Good and then EOF and then Covered (State, Main, Info, Workers);"###,
   fun e state =>
     if coverage.run e state then
       match state with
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
       ((opening .right).run final phase) (clean initial)).bind fun s => outputs.run e s.state⟩

def arguments (unit : Job) (workers : List Reader.Worker) (main : Bool) (stem : String) : Input :=
  let ns := names (String.ofList ∘ Ali.Native.spellingCode.run unit) unit.analysis.packageInfo workers
  ⟨main, stem.toList, ns.libraryName.toList, ns, unit.analysis.packageInfo.protectedRoutineCount,
    workers.length⟩

def readUnit (unit : Job) (workers : List Reader.Worker) (main : Bool) (stem : String)
    (final phase : Bytes) : Option Header :=
  reader.run (arguments unit workers main stem) final phase

variable {u : Job} {ws : List Reader.Worker} {m : Bool} {doc : Document}
  {final phase : Bytes} {stem : String}

private theorem input_eq (capacity : Ali.Capacities u) (actual : stem.toList = Ali.stem u) :
    arguments u ws m stem = original u ws m := by
  simp only [arguments, native_names, actual, library_spelling capacity, original]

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
  have body := (graph_visits (e := e) doc.hash doc.release (widths m) scan).decorate printed.rows
    (fun h row note => graph_ignored h row note)
  refine ⟨seen, ?_, (covered_flags scan).mp full⟩
  have marker : transition e (.graph doc.hash doc.release seen) Ali.endMarker =
      some (.finished doc.hash doc.release seen) := rfl
  rw [List.foldlM_append, headers, Option.bind_eq_bind, Option.bind_some, List.foldlM_cons,
    version_row _ printed.version, Option.bind_eq_bind, Option.bind_some, List.foldlM_append]
  change ((printed.body.foldlM (transition e) (.graph doc.hash doc.release [])).bind _) = _
  rw [body, Option.bind_some, List.foldlM_cons, marker]
  exact trailing_blank _ _ _ printed.blank

theorem readUnit_exact (printed : Printed u ws m final phase doc) (capacity : Ali.Capacities u)
    (widths : Widths u ws) (unique : Identified u ws m) (actual : stem.toList = Ali.stem u) :
    readUnit u ws m stem final phase = some ⟨true, !m, true, doc.hash, doc.release⟩ := by
  obtain ⟨seen, rows, full⟩ := rows_run printed capacity widths unique
  have run := run_layout (d := initial) (e := .finished doc.hash doc.release seen)
    printed.paired printed.layout dispatch (original u ws m)
    (by rw [dispatch_eq]; exact idle _) (by rw [dispatch_eq]; exact rows)
  rw [readUnit, input_eq capacity actual]
  simp only [reader, opening, run, Option.bind_some]
  change outputs.run (original u ws m) (.finished doc.hash doc.release seen) = _
  simp only [outputs, coverage, original, decide_eq_true_eq, full, ↓reduceIte]

theorem refines (printed : Printed u ws m final phase doc) (capacity : Ali.Capacities u)
    (widths : Widths u ws) (unique : Identified u ws m) (actual : stem.toList = Ali.stem u) :
    readUnit u ws m stem final phase = read u ws m final phase :=
  (readUnit_exact printed capacity widths unique actual).trans
    (read_printed printed capacity widths unique).symm

end Silver.Packages.ProtectedObjects.StaticTasks.Graph.Native
