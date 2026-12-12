module

public import Silver.ProtectedOrdinaryLibraryHistory
public import Silver.ProtectedRoutineChecks

@[expose] public section

namespace Silver.Packages.ProtectedObjects.OrdinaryRuntime
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageInitializers ApplicationPackageFrameLayout
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

/-- A row's complete check list belongs to the very source installation that
produces its two successor tables. The Current completion and invocation facts
remain available through the retained LibraryRow. -/
structure RowInventory (workers : ConditionNative.Reached.PhysicalWorkers) (file : OriginalFile)
    (calls : Completion.Calls) (declarationCalls : OrdinaryCalls) (specText : Silver.Source)
    (specResult : SpecificationResult) (seeds : List ConstantSeed) (row : RoutineRead)
    (p : Prefix) (library : RoutineLibrary) (next : Prefix) (nextLibrary : RoutineLibrary)
    (checks : List Predicate.Check) : Prop
    extends LibraryRow workers file calls declarationCalls specText specResult seeds row p library next nextLibrary where
  checksSource :
    let globals := row.before.globals
    let info := row.before.info
    let h := packageHeader file.prefixBytes globals info
    if selected file.prefixBytes h then
      ∃ (valid : ValidText file.prefixBytes) (frame : ReaderFrame file.prefixBytes h.frame)
          (body : CheckedBody) (start close : Nat),
        let readers := h.sourceReaders file p valid frame
        readPackage file (fun _ _ => readers) globals info p = some body ∧
        BodyAt readers (callerAt h.context) h.frame.position body start close ∧
        row.result = h.finish globals body.after (h.bodyReads body) ∧
        let f := h.function file p body (routineInputs h.signature.info h.item) (seeds.map ConstantSeed.initializer)
        next = p.appendRoutine (some f) ∧ nextLibrary = f.extend info.stateSchema library ∧
        checks = body.result.checks (callerAt h.context) (p.bodies (initialState h.signature.info.stateSchema))
          (initialFlow h.context) h.item.resultDomain
    else
      let env : Statements.Environment := ⟨p, ScalarProcedures.LocalTable.empty, library⟩
      ∃ i : Installation,
        i.Original workers file calls declarationCalls globals info specText specResult seeds env row.result ∧
        i.checks file declarationCalls globals info specText specResult seeds env = some checks ∧
        let body := i.body file declarationCalls h seeds env row.result
        let successor := body.extend info.stateSchema library
        next = p.appendRoutine (ordinarySlot successor row.result.info row.result.info.completed) ∧
        nextLibrary = successor
  fragment : ∀ check ∈ checks, check.InFragment

/-- Recover checks from the selected Current source without rebuilding or
substituting either successor environment. -/
theorem LibraryRow.inventory {workers file calls declarationCalls specText specResult seeds row p library next nextLibrary}
    (source : LibraryRow workers file calls declarationCalls specText specResult seeds row p library next nextLibrary) :
    ∃ checks, RowInventory workers file calls declarationCalls specText specResult seeds
      row p library next nextLibrary checks := by
  let h := packageHeader file.prefixBytes row.before.globals row.before.info
  have original := source.source
  dsimp only at original
  by_cases chosen : selected file.prefixBytes h
  · rw [ite_eq_left chosen] at original
    obtain ⟨valid, frame, body, start, close, read, spelling, finished, safe, _, nextPrefix, nextDispatch, _⟩ := original
    let checks := body.result.checks (callerAt h.context) (p.bodies (initialState h.signature.info.stateSchema))
      (initialFlow h.context) h.item.resultDomain
    refine ⟨checks, {toLibraryRow := source, checksSource := ?_, fragment := safe}⟩
    dsimp only
    rw [ite_eq_left chosen]
    exact ⟨valid, frame, body, start, close, read, spelling, finished, nextPrefix, nextDispatch, rfl⟩
  · rw [ite_eq_right chosen] at original
    obtain ⟨i, installed, nextPrefix, nextDispatch, _⟩ := original
    obtain ⟨checks, read, safe⟩ := installed.checks_complete
    refine ⟨checks, {toLibraryRow := source, checksSource := ?_, fragment := safe}⟩
    dsimp only
    rw [ite_eq_right chosen]
    exact ⟨i, installed, read, nextPrefix, nextDispatch⟩

/-- Every row consumes the exact prefix and library produced by its
predecessor. Concatenation follows source order and includes unused routines. -/
inductive Inventory (workers : ConditionNative.Reached.PhysicalWorkers) (file : OriginalFile)
    (calls : Completion.Calls) (declarationCalls : OrdinaryCalls) (specText : Silver.Source)
    (specResult : SpecificationResult) (seeds : List ConstantSeed) :
    Prefix → RoutineLibrary → List RoutineRead → Prefix → RoutineLibrary → List Predicate.Check → Prop
  | nil (p library) : Inventory workers file calls declarationCalls specText specResult seeds p library [] p library []
  | cons {p library row rows next nextLibrary finalP finalLibrary checks rest}
      (source : RowInventory workers file calls declarationCalls specText specResult seeds
        row p library next nextLibrary checks)
      (later : Inventory workers file calls declarationCalls specText specResult seeds
        next nextLibrary rows finalP finalLibrary rest) :
      Inventory workers file calls declarationCalls specText specResult seeds
        p library (row :: rows) finalP finalLibrary (checks ++ rest)

theorem Inventory.fragment {workers file calls declarationCalls specText specResult seeds p library rows finalP finalLibrary checks}
    (inventory : Inventory workers file calls declarationCalls specText specResult seeds p library rows finalP finalLibrary checks) :
    ∀ check ∈ checks, check.InFragment := by
  induction inventory with
  | nil => simp
  | cons source later ih =>
    intro check member
    exact (List.mem_append.mp member).elim (source.fragment check) (ih check)

theorem Inventory.history {workers file calls declarationCalls specText specResult seeds p library rows finalP finalLibrary checks}
    (inventory : Inventory workers file calls declarationCalls specText specResult seeds p library rows finalP finalLibrary checks) :
    LibraryHistory workers file calls declarationCalls specText specResult seeds p library rows finalP finalLibrary := by
  induction inventory with
  | nil p library => exact .nil p library
  | cons source later ih => exact .cons source.toLibraryRow ih

/-- The complete Current history supplies a single inventory for its actual
initial, intermediate and final environments. No completion is reinterpreted
through an older ordinary scanner. -/
theorem LibraryHistory.inventory {workers file calls declarationCalls specText specResult seeds p library rows finalP finalLibrary}
    (history : LibraryHistory workers file calls declarationCalls specText specResult seeds p library rows finalP finalLibrary) :
    ∃ checks, Inventory workers file calls declarationCalls specText specResult seeds p library rows finalP finalLibrary checks ∧
      ∀ check ∈ checks, check.InFragment := by
  induction history with
  | nil p library => exact ⟨[], .nil p library, by simp⟩
  | cons source later ih =>
    obtain ⟨checks, head⟩ := source.inventory
    obtain ⟨rest, tail, safe⟩ := ih
    exact ⟨checks ++ rest, .cons head tail, fun check member =>
      (List.mem_append.mp member).elim (head.fragment check) (safe check)⟩

end Silver.Packages.ProtectedObjects.OrdinaryRuntime
