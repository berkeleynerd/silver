module

public import Silver.StaticTaskAliNative
public import Silver.PeriodicAliGroups
public import Silver.ProtectedToolRoute
public meta import Silver.ProtectedToolLiterals

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Graph
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Driver (Job)
open Ali (Files Bytes Line)

set_option maxRecDepth 8192
set_option maxHeartbeats 550000

namespace Entries

private theorem Layout.member {e : Env} {rows : List Line} {ks : List Item} {k : Item}
    (layout : Layout e rows ks) (inside : k ∈ ks) :
    ∃ row ∈ rows, Shape (expect e k) row := by
  induction layout with
  | nil => contradiction
  | skip _ _ ih =>
    obtain ⟨row, mem, actual⟩ := ih inside
    exact ⟨row, .tail _ mem, actual⟩
  | keep _ shape _ ih =>
    rcases List.mem_cons.mp inside with rfl | later
    · exact ⟨_, .head _, shape⟩
    · obtain ⟨row, mem, actual⟩ := ih later
      exact ⟨row, .tail _ mem, actual⟩

/-- The same spelling is required for the queue and each selected
entry-call set. The target is read at the worker's declaration index,
so swapping the two task declarations requires no change of policy. -/
theorem package_records {rows : List Line} {u : Job} {ws : List Reader.Worker}
    (evidence : Census (context u ws false) rows) (present : declared u = true) :
    [graphTag.toList, queueTag, (forJob u ws).entryName.toList, zero] ∈ rows ∧
    (∀ i, i = 1 ∨ i = 2 → ∀ w, ws[i-1]? = some w →
      ∃ row ∈ rows, Shape (.globals ((forJob u ws).worker i ++ taskSuffix).toList taskKind
        (if w.target = 2 then some (forJob u ws).entryName.toList else none)) row) := by
  obtain ⟨ks, layout, _, all⟩ := evidence
  have actual (k : Item) := layout.member ((all k).mpr (by simp [required, context, present]))
  obtain ⟨row, member, printed⟩ := actual .queue
  rw [printed] at member
  refine ⟨member, ?_⟩
  intro i index w selected
  have workerRow : ∃ row ∈ rows, Shape (worker (context u ws false) i) row := by
    rcases index with rfl | rfl
    · exact actual .first
    · exact actual .second
  have target : (context u ws false).ns.target i = w.target := by
    change ((ws[i - 1]?).map Reader.Worker.target).getD 0 = w.target
    rw [selected]; rfl
  simp only [worker, target] at workerRow
  exact workerRow

end Entries

inductive File | main | mainPhase | library | libraryPhase

def File.read (files : Files) : File → Bytes
  | .main => files.main
  | .mainPhase => files.mainPhaseOne
  | .library => files.packageFinal
  | .libraryPhase => files.packagePhaseOne

def File.head : File → String
  | .main => "/main~1.ali"
  | .mainPhase => "/phase1/main~1.ali"
  | .library => "/"
  | .libraryPhase => "/phase1/"

def File.indexed : File → Bool
  | .main | .mainPhase => false
  | .library | .libraryPhase => true

def extension := "~1.ali"

def File.path (input : Driver.Gate.TaskInput) (f : File) : String :=
  input.directory ++ f.head ++ (if f.indexed then input.stem ++ extension else "")

/-- A stream is available only when opening, reading through EOF and
closing that path succeed. This is the stable I/O interpretation of the
same four path expressions used by the source reconstruction. -/
def openFiles (input : Driver.Gate.TaskInput) (lookup : String → Option Bytes) : Option Files := do
  let main ← lookup (File.main.path input)
  let mainPhase ← lookup (File.mainPhase.path input)
  let library ← lookup (File.library.path input)
  let libraryPhase ← lookup (File.libraryPhase.path input)
  return ⟨main, mainPhase, library, libraryPhase⟩

def File.render (f : File) : List Char :=
  driver_chars% "Directory & " ++ ['"'] ++ f.head.toList ++ ['"'] ++
    (if f.indexed then driver_chars% " & Stem & " ++ ['"'] ++ extension.toList ++ ['"'] else [])

def File.label : File → List Char
  | .main => driver_chars% "Main"
  | .mainPhase => driver_chars% "Main_Phase_One"
  | .library => driver_chars% "Unit_File"
  | .libraryPhase => driver_chars% "Unit_Phase_One"

structure Call where
  main : Bool
  final : File
  phase : File

def first : Call := ⟨true, .main, .mainPhase⟩
def second : Call := ⟨false, .library, .libraryPhase⟩

def Call.invoke (call : Call) (input : Driver.Gate.TaskInput) (files : Files) :=
  Native.readUnit input.unit input.workers call.main input.stem
    (call.final.read files) (call.phase.read files)

def Call.render (call : Call) : List Char :=
  driver_chars% "Read_Unit (" ++ call.final.label ++ driver_chars% ", " ++ call.phase.label ++
    (if call.main then driver_chars% ", True," else driver_chars% ", False,") ++
    driver_chars% " Source, Stem, Unit_Name, Info, Workers,\n" ++
    (if call.main then driver_chars% "                       Main_Checksum, Main_Release, Good);"
     else driver_chars% "                          Unit_Checksum, Unit_Release, Good);")

inductive Reject | directory | length

def Reject.bad (q : Driver.Gate.TaskInput) (validPath : String → Bool) : Reject → Bool
  | .directory => !validPath q.directory
  | .length => !decide (0 < q.stem.length ∧ q.stem.length ≤ 64)

def Reject.render : Reject → Bytes
  | .directory => driver_chars% "not Silver_Platform.Valid_Path (Report_Directory)"
  | .length => driver_chars% "Package_Stem'Length not in 1 .. Metadata.Max_Package_Stem_Length"

inductive Required | spelling | valid (file : File)

/-- Recompute the stem from Spelling on the original metadata span.
The caller supplies the separate physical stem in q.stem. -/
def Required.passes (q : Driver.Gate.TaskInput) (validPath : String → Bool) : Required → Bool
  | .spelling =>
    let info := q.unit.analysis.packageInfo
    let name := Ali.Native.spellingCode.run q.unit ⟨info.nameFirst, info.nameAfter⟩
    q.stem == Driver.stem (String.ofList name)
  | .valid file => validPath (file.path q)

def Required.render : Required → Bytes
  | .spelling => driver_chars% "Stem = Metadata.Package_Stem (Unit_Name)"
  | .valid file => driver_chars% "Silver_Platform.Valid_Path (" ++ file.label ++ [')']

structure Program where
  outer : List Reject
  inner : List Required
  one : Call
  two : Call

def program : Program :=
  ⟨[.directory, .length],
   [.spelling, .valid .main, .valid .mainPhase, .valid .library, .valid .libraryPhase], first, second⟩

def Program.outerSource (p : Program) : Bytes :=
  p.outer.flatMap fun guard => driver_chars% "\n        or else " ++ guard.render

def Program.innerSource (p : Program) : Bytes :=
  match p.inner with
  | [] => []
  | firstGuard :: tail =>
    firstGuard.render ++ tail.flatMap fun guard =>
      (if guardFile guard then driver_chars% "\n           and then " else driver_chars% " and then ") ++
        guard.render
where
  guardFile : Required → Bool
    | .valid .main | .valid .library => true
    | _ => false

def Paths (q : Driver.Gate.TaskInput) (validPath : String → Bool) : Prop :=
  validPath q.directory = true ∧ ∀ file : File, validPath (file.path q) = true

def Program.enabled (p : Program) (q : Driver.Gate.TaskInput) (validPath : String → Bool) :=
  !(p.outer.any (Reject.bad q validPath)) && p.inner.all (Required.passes q validPath)

/-- The bound inventory, independent path and spelling guards precede
the two reads. The package read is reached only after Main succeeds. -/
def Program.execute (p : Program) (input : Driver.Gate.TaskInput)
    (valid : Bool) (validPath : String → Bool) (files : Option Files) : Bool :=
  if !valid then false else
  if p.enabled input validPath then
    match files with
    | none => false
    | some streams =>
      match p.one.invoke input streams with
      | none => false
      | some one =>
        match p.two.invoke input streams with
        | none => false
        | some two => compare one two
  else false

theorem fail_closed (input : Driver.Gate.TaskInput) (validPath : String → Bool) (files : Option Files) :
    program.execute input false validPath files = false ∧ program.execute input true validPath none = false :=
  ⟨rfl, by simp [Program.execute]⟩

/-- In the converse direction successful assessment alone identifies the
two actual reads and the release and checksum comparison. In particular
neither a producer census nor a paired-stream assumption is used here. -/
theorem accepted_reads {q : Driver.Gate.TaskInput} {valid : Bool}
    {validPath : String → Bool} {files : Option Files}
    (accepted : program.execute q valid validPath files = true) :
    ∃ (fs : Files) (one two : Ali.Header), files = some fs ∧
      Native.readUnit q.unit q.workers true q.stem fs.main fs.mainPhaseOne = some one ∧
      Native.readUnit q.unit q.workers false q.stem fs.packageFinal fs.packagePhaseOne = some two ∧
      one.checksum = two.checksum ∧ one.release = two.release := by
  cases files with
  | none => simp [Program.execute] at accepted
  | some fs =>
    cases firstRead : program.one.invoke q fs with
    | none => simp [Program.execute, firstRead] at accepted
    | some one =>
      cases secondRead : program.two.invoke q fs with
      | none => simp [Program.execute, firstRead, secondRead] at accepted
      | some two =>
        refine ⟨fs, one, two, rfl, firstRead, secondRead, ?_⟩
        simp only [Program.execute, firstRead, secondRead] at accepted
        split at accepted
        · contradiction
        · split at accepted
          · simpa [compare] using accepted
          · contradiction

/-- Acceptance gives paired phases and all required periodic records
on the original rows. No producer graph or agreement of phases is assumed. -/
theorem accepted_periodic {q : Driver.Gate.TaskInput} {valid : Bool}
    {validPath : String → Bool} {fs : Files} {mainRows unitRows : List Line}
    (accepted : program.execute q valid validPath (some fs) = true)
    (widths : Widths q.unit q.workers) (main : Ali.Layout fs.main mainRows)
    (library : Ali.Layout fs.packageFinal unitRows) :
    (fs.main = fs.mainPhaseOne ∧ Periodic.Census (Periodic.context q.unit q.workers true) mainRows) ∧
    (fs.packageFinal = fs.packagePhaseOne ∧ Periodic.Census (Periodic.context q.unit q.workers false) unitRows) := by
  obtain ⟨files, one, two, same, firstRead, secondRead, _⟩ := accepted_reads accepted
  cases Option.some.inj same
  exact ⟨Native.readUnit_periodic main widths firstRead,
    Native.readUnit_periodic library widths secondRead⟩

open PackageBindings in
theorem stem_bounds {unit : Job} (capacity : Ali.Capacities unit) :
    let stem := Driver.stem (Driver.packageName unit.sources unit.analysis.packageInfo)
    0 < stem.length ∧ stem.length ≤ 64 := by
  have valid := completeMetadata_valid capacity.complete
  simp only [validMetadata, Bool.and_eq_true, and_assoc] at valid
  have name := valid.2.1
  dsimp only [Driver.stem]
  split
  · refine ⟨?_, by assumption⟩
    simp only [validName, Bool.and_eq_true, decide_eq_true_eq] at name
    simp only [Driver.packageName, String.length_ofList, ApplicationUnits.Native.SourceValue.slice,
      List.length_map, List.length_take, List.length_drop, text] at name ⊢
    omega
  · decide

theorem enabled {unit : Job} {workers : List Reader.Worker} {validPath : String → Bool}
    (paths : Paths (Driver.Gate.taskCall.inputs unit workers) validPath)
    (capacity : Ali.Capacities unit) :
    program.enabled (Driver.Gate.taskCall.inputs unit workers) validPath = true := by
  let q := Driver.Gate.taskCall.inputs unit workers
  have room : 0 < q.stem.length ∧ q.stem.length ≤ 64 := stem_bounds capacity
  have same : Required.passes q validPath .spelling = true := by
    have name := library_spelling (workers := workers) capacity
    have sameName := congrArg String.ofList name
    simp only [Ali.unitName, String.ofList_toList] at sameName
    rw [Required.passes, Ali.Native.spelling_eq]
    change (Driver.stem (Driver.packageName unit.sources unit.analysis.packageInfo) ==
      Driver.stem (forJob unit workers).libraryName) = true
    rw [sameName, beq_self_eq_true]
  have valid : ∀ f, Required.passes q validPath (.valid f) = true := paths.2
  have folder : Reject.bad q validPath .directory = false := by
    change (!validPath (Driver.Gate.taskCall.inputs unit workers).directory) = false
    rw [paths.1]; rfl
  have length : Reject.bad q validPath .length = false := by
    rw [Reject.bad, decide_eq_true room]; rfl
  change program.enabled q validPath = _
  simp only [Program.enabled, program, List.any_cons, List.any_nil, List.all_cons, List.all_nil,
    folder, length, same, valid, Bool.or_self, Bool.not_false, Bool.and_self]

theorem calls (unit : Job) (workers : List Reader.Worker) (files : Files)
    (validPath : String → Bool) (paths : Paths (Driver.Gate.taskCall.inputs unit workers) validPath)
    {one two : Ali.Document}
    (a : Printed unit workers true files.main files.mainPhaseOne one)
    (b : Printed unit workers false files.packageFinal files.packagePhaseOne two)
    (capacity : Ali.Capacities unit) (widths : Widths unit workers)
    (unique : ∀ flag, Identified unit workers flag) (aligned : Periodic.Aligned unit workers) :
    program.execute (Driver.Gate.taskCall.inputs unit workers) true validPath (some files) =
      assess unit workers files := by
  let q := Driver.Gate.taskCall.inputs unit workers
  have main : program.one.invoke q files = read unit workers true files.main files.mainPhaseOne :=
    Native.refines a capacity widths (unique true) aligned (stem := q.stem) rfl
  have library : program.two.invoke q files =
      read unit workers false files.packageFinal files.packagePhaseOne :=
    Native.refines b capacity widths (unique false) aligned (stem := q.stem) rfl
  have passed : program.enabled q validPath = true := enabled paths capacity
  change program.execute q true validPath (some files) = _
  simp only [Program.execute, passed, Bool.not_true, Bool.false_eq_true, ↓reduceIte, main, library, assess]
  rfl

theorem calls_at_paths (unit : Job) (workers : List Reader.Worker) (files : Files)
    (lookup : String → Option Bytes) (validPath : String → Bool)
    (stable : ∀ f : File, lookup (f.path (Driver.Gate.taskCall.inputs unit workers)) =
      some (f.read files))
    (paths : Paths (Driver.Gate.taskCall.inputs unit workers) validPath)
    {one two : Ali.Document}
    (a : Printed unit workers true files.main files.mainPhaseOne one)
    (b : Printed unit workers false files.packageFinal files.packagePhaseOne two)
    (capacity : Ali.Capacities unit) (widths : Widths unit workers)
    (unique : ∀ flag, Identified unit workers flag) (aligned : Periodic.Aligned unit workers) :
    let input := Driver.Gate.taskCall.inputs unit workers
    program.execute input true validPath (openFiles input lookup) = assess unit workers files := by
  dsimp only
  have readAll : openFiles (Driver.Gate.taskCall.inputs unit workers) lookup = some files := by
    rw [openFiles, stable .main, stable .mainPhase, stable .library, stable .libraryPhase]
    rfl
  rw [readAll]
  exact calls unit workers files validPath paths a b capacity widths unique aligned

end Silver.Packages.ProtectedObjects.StaticTasks.Graph
