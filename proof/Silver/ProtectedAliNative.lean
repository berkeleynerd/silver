module

public import Silver.ProtectedAliNativeRows
public import Silver.ProtectedAliNativeLayout

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
open Driver (Job)
open Packages.ProtectedObjects.Locking

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Output where
  good : Bool
  checksum : Bytes
  release : Bytes
  bits : Cells

/-- Returning some from compareLoop reaches the only simultaneous EOF
branch with Good still set. The specialization of the external interface
to successful opens, absence of errors and zero close results is the same
as for the projected reader. -/
structure Return where
  good : Bool
  eof : Bool
  data : Data

def finalCheck : FinalCheck → Fragment (Job → Bool → Return → Prop)
  | .good => ⟨driver_chars% "State.Good", fun _ _ r => r.good = true⟩
  | .eof => ⟨driver_chars% " and then EOF", fun _ _ r => r.eof = true⟩
  | .finished => ⟨driver_chars% " and then State.Section = Finished",
      fun _ _ r => r.data.phase = .finished⟩
  | .unitBody => ⟨driver_chars% " and then State.Unit_Body", fun _ _ r => r.data.header.bodySeen = true⟩
  | .specification => ⟨driver_chars% "\n        and then (Main or else State.Unit_Spec)",
      fun _ m r => m = true ∨ r.data.header.specSeen = true⟩
  | .singleton => ⟨driver_chars% " and then State.Has_Instance = State.Has_Locking_Call",
      fun _ _ r => r.data.hasInstance = r.data.locked⟩
  | .checksum => ⟨driver_chars% "\n        and then State.Spec_Dependency",
      fun _ _ r => r.data.header.dependency = true⟩
  | .coverage =>
    ⟨driver_chars% r###"
        and then (for all I in Symbol => State.Seen_Owners (I) = Is_Owner (I, Main, Info, Main_Functions, Main_Procedures))"###,
     fun u m r => ∀ n ≤ unknown, n ∈ r.data.seen.map code ↔ ownerTest.run u m n = true⟩

def passed (u : Job) (m : Bool) (r : Return) := ∀ c ∈ checks, (finalCheck c).run u m r

theorem pass {u m doc} (printed : Inventory u m doc) (base : Cells) :
    passed u m ⟨true, true, finalData m doc base⟩ := by
  have covered : ∀ n ≤ unknown, n ∈ (doc.groups.map Group.owner).map code ↔ ownerTest.run u m n = true := by
    intro n _
    rw [owner_iff]
    exact (printed.census.map code).mem_iff
  have spec : m = true ∨ (!m) = true := by cases m <;> simp
  simp only [passed, checks, List.forall_mem_cons, List.not_mem_nil, false_implies]
  exact ⟨rfl, rfl, rfl, rfl, spec, registered_iff doc, rfl, covered, fun _ => trivial⟩

open scoped Classical in
def outputs : Fragment (Job → Bool → Return → Output) :=
  let checksum : Fragment (Data → Bytes) :=
    ⟨driver_chars% "Spec_Checksum := State.Spec_Hash;", fun d => d.header.checksum⟩
  let release : Fragment (Data → Bytes) :=
    ⟨driver_chars% "Release := State.Release;", fun d => d.header.release⟩
  ⟨checksum.source +++ nl 6 +++ release.source +++ driver_chars% r###"
      --  Phase one serializes the union of this unit's registered locking
      --  calls. Declaring a singleton with only call-free operations
      --  contributes no instance row to its package ALI.
      Good := "### +++ checks.flatMap (fun c => (finalCheck c).source) +++ [';'],
    fun u m r => ⟨decide (passed u m r), checksum.run r.data, release.run r.data, r.data.bits⟩⟩

inductive Handle | left | right

def Handle.name : Handle → Bytes
  | .left => driver_chars% "Left"
  | .right => driver_chars% "Right"

def opening (h : Handle) : Fragment (Bytes → Bytes → Bytes) :=
  let input : Fragment (Bytes → Bytes → Bytes) := match h with
    | .left => ⟨driver_chars% "Final", fun f _ => f⟩
    | .right => ⟨driver_chars% "Phase_One", fun _ p => p⟩
  ⟨h.name +++ driver_chars% " := C_Open (Interfaces.C.To_C (" +++ input.source +++
    driver_chars% r###"), Interfaces.C.To_C ("rb"));"###, input.run⟩

def closing (h : Handle) : Fragment (Return → Int → Return) :=
  let code := match h with | .left => 'A' | .right => 'B'
  ⟨driver_chars% "if " +++ h.name +++ driver_chars% " /= System.Null_Address then " +++ [code] +++
    driver_chars% " := C_Close (" +++ h.name +++ driver_chars% "); State.Good := State.Good and then " +++
    [code] +++ driver_chars% " = 0; end if;",
    fun r status => {r with good := r.good && decide (status = 0)}⟩

def reader : Fragment (Job → Bool → Cells → Bytes → Bytes → Output) :=
  let left := opening .left
  let right := opening .right
  let closeLeft := closing .left
  let closeRight := closing .right
  ⟨left.source +++ nl 6 +++ right.source +++
    driver_chars% "\n      State.Good := Left /= System.Null_Address and then Right /= System.Null_Address;\n      " +++
    readerLoop.source +++ nl 6 +++ closeLeft.source +++ nl 6 +++ closeRight.source +++ nl 6 +++ outputs.source,
    fun u m a f p =>
      let start := initial a
      let returned : Return :=
        match readerLoop.run u m (left.run f p) (right.run f p) (clean (boundary start)) with
        | some s => ⟨true, true, s.parser.data⟩
        | none => ⟨false, false, start⟩
      outputs.run u m (closeRight.run (closeLeft.run returned 0) 0)⟩

def readUnit (unit : Job) (main : Bool) (bits : Cells) (final phaseOne : Bytes) : Output :=
  reader.run unit main bits final phaseOne

theorem readUnit_exact {u m final phaseOne doc base} {exports : Exports} (printed : Emitted u m doc final phaseOne)
    (names : Identities u) (sizes : Capacities u) (bound : Receipt.SourceBound u.analysis exports.receipt)
    (source : LockSource u exports) (members : doc.groups ⊆ exports.groups) (fresh : Fresh u m base) :
    readUnit u m base final phaseOne =
      ⟨true, doc.hash, doc.release, base.includeGraph (finishedGraph doc)⟩ := by
  obtain ⟨rows, layout, run⟩ := rows_run printed names sizes bound source members fresh
  have done := run_layout printed.identical layout run
  unfold readUnit
  simp only [reader, opening, done]
  change outputs.run u m ⟨true, true, finalData m doc base⟩ = _
  simp only [outputs, pass printed.inventory base, decide_true]
  rfl

def selected (unit : Job) (files : Files) (main : Bool) (bits : Cells) : Output :=
  if main then readUnit unit true bits files.main files.mainPhaseOne
  else readUnit unit false bits files.packageFinal files.packagePhaseOne

/-- The parameters are also used by the two rendered calls in Assess.
The second reader sees precisely the first reader's four updated arrays. -/
def readUnitsWith (first second : Bool) (unit : Job) (files : Files) : Result :=
  let m := selected unit files first clear
  if m.good then
    let p := selected unit files second m.bits
    ⟨m.good, p.good, m.checksum, p.checksum, m.release, p.release, p.bits.receipt⟩
  else ⟨false, false, m.checksum, [], m.release, [], m.bits.receipt⟩

def readUnits := readUnitsWith true false

theorem refines {unit files exports} (fmt : Format unit files exports)
    (bound : Receipt.SourceBound unit.analysis exports.receipt) (sizes : Capacities unit)
    (source : LockSource unit exports) : readUnits unit files = Ali.readUnits unit files := by
  have fresh : Fresh unit false (clear.includeGraph (finishedGraph exports.main)) := by
    intro who active
    exact decide_eq_false (fmt.separate (.caller who) active)
  have m := readUnit_exact fmt.main fmt.names sizes bound source (fun _ h => List.mem_append_left _ h)
    (base := clear) (fun _ _ => rfl)
  have p := readUnit_exact fmt.packageUnit fmt.names sizes bound source (fun _ h => List.mem_append_right _ h) fresh
  simp only [readUnits, readUnitsWith, selected, Bool.false_eq_true, ↓reduceIte, m, p,
    include_join, joined, projected, readUnits_exact fmt bound sizes source]

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
