module

public import Silver.ScalarInitializerPackedCalleeInstallation
public import Silver.ScalarInitializerPackedCatalogues
public import Silver.ScalarExecutableMainCallees

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Compose.Expressions Predicate Packages Occurrence Occurrence.Mixed Occurrence.Mixed.Executable
open ApplicationPackageRoutineSources ApplicationPackageDeclarations ApplicationPackageBodies
open ApplicationPackageInitializers ControlNative.PackageBody

inductive InstalledCallee where
  | expression (body : CheckedBody)
  | ordinary (installation : Installation)

def InstalledCallee.Closed : InstalledCallee → Prop
  | .expression body => ClosedInput body.result.originalInput.value
  | .ordinary i => ClosedPackageCode i.code

/-- The two body forms keep the literal operand or the complete ordinary
installation that the ranked completion reader returned at this cursor. -/
def OriginalCallee (s : RoutineSources) (row : RoutineRead) (p : Prefix) (library : RoutineLibrary) :
    InstalledCallee → Prop
  | .expression body =>
    let h := packageHeader s.file.prefixBytes row.before.globals row.before.info
    selected s.file.prefixBytes h ∧ ∃ (valid : ValidText s.file.prefixBytes)
      (frame : ReaderFrame s.file.prefixBytes h.frame) (start close : Nat),
      let readers := h.sourceReaders s.file p valid frame
      readPackage s.file (fun _ _ => readers) row.before.globals row.before.info p = some body ∧
        BodyAt readers (callerAt h.context) h.frame.position body start close
  | .ordinary i =>
    ¬selected s.file.prefixBytes (packageHeader s.file.prefixBytes row.before.globals row.before.info) ∧
      i.Original s.file s.calls row.before.globals row.before.info s.specText s.specEnd s.seeds
        ⟨p, ScalarProcedures.Environment.empty, library⟩ row.result

theorem RoutineRow.hasCallee {s row p library next nextLibrary checks}
    (head : RoutineRow s row p library next nextLibrary checks) : ∃ callee, OriginalCallee s row p library callee := by
  have actual := head.source
  dsimp only at actual
  by_cases hit : selected s.file.prefixBytes (packageHeader s.file.prefixBytes row.before.globals row.before.info)
  · rw [ite_eq_left hit] at actual
    obtain ⟨valid, frame, body, start, close, parsed, atBody, _⟩ := actual
    exact ⟨.expression body, hit, valid, frame, start, close, parsed, atBody⟩
  · rw [ite_eq_right hit] at actual
    obtain ⟨i, source, _⟩ := actual
    exact ⟨.ordinary i, hit, source⟩

/-- An inventory follows the native row order, with the prefix and library
actually installed by each preceding completion. -/
inductive RoutineCallees {s : RoutineSources} : {rows : List RoutineRead} → {p : Prefix} → {library : RoutineLibrary} →
    {final : Prefix} → {finalLibrary : RoutineLibrary} → {checks : List Predicate.Check} →
    RoutineChain s rows p library final finalLibrary checks → List InstalledCallee → Prop
  | done {p library} : RoutineCallees (RoutineChain.finished (s := s) p library) []
  | step {row later p library next nextLibrary final finalLibrary checks rest callee remaining}
      {head : RoutineRow s row p library next nextLibrary checks}
      {tail : RoutineChain s later next nextLibrary final finalLibrary rest} :
      OriginalCallee s row p library callee → RoutineCallees tail remaining →
      RoutineCallees (RoutineChain.added head tail) (callee :: remaining)

theorem RoutineChain.callees {s rows p library final finalLibrary checks}
    (chain : RoutineChain s rows p library final finalLibrary checks) : ∃ entries, RoutineCallees chain entries := by
  induction chain with
  | finished => exact ⟨[], .done⟩
  | added head _ ih =>
    obtain ⟨first, selected⟩ := head.hasCallee
    obtain ⟨later, rest⟩ := ih
    exact ⟨first :: later, .step (head := head) selected rest⟩

theorem RoutineCallees.closed {s rows p library final finalLibrary checks entries}
    {chain : RoutineChain s rows p library final finalLibrary checks} (original : RoutineCallees chain entries)
    (contracts : ∀ row ∈ rows, ∀ previous lib callee, OriginalCallee s row previous lib callee → callee.Closed) :
    ∀ callee ∈ entries, callee.Closed := by
  induction original with
  | done => simp
  | step first _ later =>
    exact List.forall_mem_cons.mpr ⟨contracts _ List.mem_cons_self _ _ _ first,
      later (fun row member => contracts row (List.mem_cons_of_mem _ member))⟩

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Compose.Expressions Predicate Packages Occurrence Occurrence.Mixed Occurrence.Mixed.Executable
open ExpressionFunctions ExpressionFunctions.PackageNative ApplicationPackageRoutineSources ApplicationPackageDeclarations
open ApplicationPackageBodies ApplicationPackageInitializers

def Program.PackageCalleeBounds {imports reader sources represented ambient answer}
    (p : Program imports reader sources represented ambient answer) : Prop :=
  (∃ entries, RoutineCallees p.routineSource.chain entries) ∧
    ∀ entries, RoutineCallees p.routineSource.chain entries → ∀ c ∈ entries, c.Closed

theorem Program.packageCalleeBounds {imports reader sources represented ambient answer}
    (p : Program imports reader sources represented ambient answer) : p.PackageCalleeBounds := by
  refine ⟨p.routineSource.chain.callees, ?_⟩
  intro entries source
  apply source.closed
  intro row member previous lib callee actual
  let file := OriginalFile.packed sources .packageBody
  let expression := MainPhysical.expression file
  let routines := ControlNative.PackageBody.ordinaryCalls file (bodyLength represented) reader imports.cells imports.ordinary
  let base := mixedUnitCalls reader expression routines
  obtain ⟨n, atRow⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨_, parsed, advance⟩ := (source_history (base := base) p.history.completions).2 n row atRow
  have ran : run expression routines file.prefixBytes row.before.globals row.before.info = row.result := parsed
  have live : (run expression routines file.prefixBytes row.before.globals row.before.info).globals.position ≠ 0 := by
    rw [ran]
    exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advance)
  have size := specification_prefix_valid sources p.valid .packageBody
  obtain ⟨before, _, start⟩ := (p.history.physical_frames p.valid p.specified p.specAccepted p.bodyGuard p.complete).2 row member
  cases callee with
  | expression body =>
    obtain ⟨chosen, _, _, position, _, _, atBody⟩ := actual
    have closed := packageHeader_closed (file := file) before.tables (selected_eligible chosen live)
    have cursor : position ≤ file.prefixBytes.length + 1 :=
      atBody.opening.2.2.2 ▸ Nat.succ_le_succ atBody.opening.2.1
    exact expressionResultClosed ⟨closed.pure, closed.noArguments, closed.noNames⟩ cursor atBody.operand
  | ordinary i =>
    obtain ⟨_, signed, _, entered, _⟩ := accepted_arm live
    exact packageInstallationClosed (file := file) size before start signed entered actual.2

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
