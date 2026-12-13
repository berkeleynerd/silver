module

public import Silver.ProtectedAliGroups

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali
open Driver (Job)

/-- Final conjuncts of Read_Unit, in order. An unsuccessful decode has no
normal projection. Successful stable I/O makes it possible to reach EOF
after reading the complete list, including either form of the last line. -/
inductive FinalCheck | good | eof | finished | unitBody | specification | singleton | checksum | coverage

def checks : List FinalCheck :=
  [.good, .eof, .finished, .unitBody, .specification, .singleton, .checksum, .coverage]

structure Scan where
  good : Bool := false
  eof : Bool := false
  header : Header := ⟨false, false, false, [], []⟩
  graph : Graph := {}

def FinalCheck.test (unit : Job) (main : Bool) (scan : Scan) : FinalCheck → Prop
  | .good => scan.good = true
  | .eof => scan.eof = true
  | .finished => scan.graph.finished = true
  | .unitBody => scan.header.bodySeen = true
  | .specification => main = true ∨ scan.header.specSeen = true
  | .singleton => scan.graph.hasInstance = !scan.graph.locks.isEmpty
  | .checksum => scan.header.dependency = true
  | .coverage => ∀ s, s ∈ scan.graph.seen ↔ s ∈ owners unit main

def complete (unit : Job) (main : Bool) (scan : Scan) : Prop :=
  ∀ check ∈ checks, check.test unit main scan

def parse (unit : Job) (main : Bool) (prior : List Symbol) (final phaseOne : Bytes) : Option Scan := do
  let rows ← input unit final phaseOne
  let (header, graph) ← readHeader unit main rows
  let out ← graph.foldlM (step unit main prior) {}
  return ⟨true, true, header, out⟩

structure UnitResult where
  good : Bool
  checksum : Bytes
  release : Bytes
  graph : Graph

open scoped Classical in
def readUnit (unit : Job) (main : Bool) (prior : List Symbol) (final phaseOne : Bytes) : UnitResult :=
  let scan := (parse unit main prior final phaseOne).getD {}
  ⟨decide (complete unit main scan), scan.header.checksum, scan.header.release, scan.graph⟩

variable {unit : Job} {main : Bool} {exports : Exports} {doc : Document} {prior : List Symbol}

theorem registered_iff (doc : Document) : registered doc = !(prefixGraph doc.groups).locks.isEmpty := by
  unfold registered prefixGraph
  generalize doc.groups = groups
  induction groups with
  | nil => rfl
  | cons g rest ih =>
    cases found : g.locking.isSome <;> simp [lockOwner, found, ih]

theorem Inventory.complete (inv : Inventory unit main doc) :
    Ali.complete unit main ⟨true, true, ⟨true, !main, true, doc.hash, doc.release⟩, finishedGraph doc⟩ := by
  have covered : ∀ s, s ∈ (finishedGraph doc).seen ↔ s ∈ owners unit main := by
    intro s
    change s ∈ (prefixGraph doc.groups).seen ↔ _
    rw [prefix_seen]
    exact inv.census.mem_iff
  have specification : main = true ∨ (!main) = true := by cases main <;> simp
  simp only [Ali.complete, checks, List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨rfl, rfl, rfl, rfl, specification, registered_iff doc, rfl, covered, fun _ => trivial⟩

/-- Every accepted graph record is read from this unit's bytes. The
accumulator starts with no owners. Only the duplicate lock check consults
the result of a previous Read_Unit. -/
theorem Emitted.readUnit {final phaseOne} (printed : Emitted unit main doc final phaseOne)
    (names : Identities unit) (sizes : Capacities unit)
    (bound : Receipt.SourceBound unit.analysis exports.receipt) (source : LockSource unit exports) (members : doc.groups ⊆ exports.groups)
    (separate : ∀ owner ∈ owners unit main, owner ∉ prior) :
    Ali.readUnit unit main prior final phaseOne = ⟨true, doc.hash, doc.release, finishedGraph doc⟩ := by
  have run : parse unit main prior final phaseOne =
      some ⟨true, true, ⟨true, !main, true, doc.hash, doc.release⟩, finishedGraph doc⟩ := by
    simp only [parse, printed.input, Option.bind_eq_bind, Option.bind_some,
      printed.inventory.header printed.version sizes, printed.inventory.graph names sizes bound source members separate]
    rfl
  simp only [Ali.readUnit, run, Option.getD_some, printed.inventory.complete, decide_true]

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali
