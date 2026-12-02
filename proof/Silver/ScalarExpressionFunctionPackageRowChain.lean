module

public import Silver.ScalarControlPackageInventory
public import Silver.ScalarExpressionFunctionPackagePrefixFold

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Compose.Expressions Predicate Packages Occurrence ApplicationPackageDeclarations ApplicationPackageBodies
open ApplicationPackageRoutineSources ApplicationPackageInitializers ApplicationPackageObjectRows

/-- Inputs shared by all completions in one original package body. The seeds
come from its preceding specification walk. -/
structure RoutineSources where
  file : OriginalFile
  calls : OrdinaryCalls
  specText : Source
  specEnd : SpecificationState
  seeds : List ConstantSeed

/-- A positive completion selects its own expression or ordinary syntax. Its
check list and both successor dispatch tables are fixed by that very syntax. -/
structure RoutineRow (s : RoutineSources) (row : RoutineRead) (p : Prefix) (library : RoutineLibrary)
    (next : Prefix) (nextLibrary : RoutineLibrary) (checks : List Predicate.Check) : Prop where
  source :
    let globals := row.before.globals
    let info := row.before.info
    let h := packageHeader s.file.prefixBytes globals info
    if selected s.file.prefixBytes h then
      ∃ (valid : ValidText s.file.prefixBytes) (frame : ReaderFrame s.file.prefixBytes h.frame)
          (body : CheckedBody) (start close : Nat),
        let readers := h.sourceReaders s.file p valid frame
        readPackage s.file (fun _ _ => readers) globals info p = some body ∧
        BodyAt readers (callerAt h.context) h.frame.position body start close ∧
        row.result = h.finish globals body.after (h.bodyReads body).stateReads ∧
        let f := h.function s.file p body (routineInputs h.signature.info h.item) (s.seeds.map ConstantSeed.initializer)
        next = p.appendRoutine (some f) ∧ nextLibrary = f.extend info.stateSchema library ∧
        checks = body.result.checks (callerAt h.context) (p.bodies (initialState h.signature.info.stateSchema))
          (initialFlow h.context) h.item.resultDomain
    else
      let env : Mixed.Statements.Environment := ⟨p, ScalarProcedures.Environment.empty, library⟩
      ∃ i : Mixed.ControlNative.PackageBody.Installation,
        i.Original s.file s.calls globals info s.specText s.specEnd s.seeds env row.result ∧
        i.checks s.file s.calls globals info s.specText s.specEnd s.seeds env = some checks ∧
        let body := i.body s.file s.calls h s.seeds env row.result
        let successor := body.extend info.stateSchema library
        next = p.appendRoutine (ordinarySlot successor row.result.info row.result.info.completed) ∧
        nextLibrary = successor
  fragment : ∀ check ∈ checks, check.InFragment
  prior : PrefixFacts row.before.info p library
  noLocals : p.locals = []

/-- Every row consumes the two tables produced by its predecessor. The
ordered list includes all completion checks even when Main never calls a row. -/
inductive RoutineChain (s : RoutineSources) :
    List RoutineRead → Prefix → RoutineLibrary → Prefix → RoutineLibrary → List Predicate.Check → Prop
  | finished (p : Prefix) (library : RoutineLibrary) : RoutineChain s [] p library p library []
  | added {row later p library next nextLibrary final finalLibrary checks rest} :
      RoutineRow s row p library next nextLibrary checks →
      RoutineChain s later next nextLibrary final finalLibrary rest →
      RoutineChain s (row :: later) p library final finalLibrary (checks ++ rest)

theorem RoutineChain.fragment {s rows p library final finalLibrary checks}
    (chain : RoutineChain s rows p library final finalLibrary checks) :
    ∀ check ∈ checks, check.InFragment := by
  induction chain with
  | finished => simp
  | added head _ rest =>
    intro check member
    exact (List.mem_append.mp member).elim (head.fragment check) (rest check)

/-- Accumulate the source witnesses while folding the same cursor history
that ends at the native footer. -/
theorem routine_prefix_chain {base expression routines text before rows result} (s : RoutineSources)
    (history : RoutineHistory (unitCalls base expression routines) text before rows result)
    (successor : ∀ row ∈ rows, ∀ p library, PrefixFacts row.before.info p library → p.locals = [] →
      ∃ next ordinary checks, PrefixFacts row.result.info next ordinary ∧ next.locals = [] ∧
        RoutineRow s row p library next ordinary checks)
    {p : Prefix} {library : RoutineLibrary} (initial : PrefixFacts before.info p library)
    (locals : p.locals = []) :
    ∃ final ordinary checks, PrefixFacts result.info final ordinary ∧ final.locals = [] ∧
      RoutineChain s rows p library final ordinary checks := by
  induction history generalizing p library with
  | finished phase allRead footer =>
    dsimp only [unitStep] at footer
    cases footer
    exact ⟨p, library, [], initial, locals, .finished p library⟩
  | @added row later result phase pending read advanced rest ih =>
    obtain ⟨next, ordinary, head, valid, empty, step⟩ := successor row (by simp) p library initial locals
    obtain ⟨final, lib, tail, finished, localEnd, chain⟩ :=
      ih (fun item member => successor item (List.mem_cons_of_mem _ member)) valid empty
    exact ⟨final, lib, head ++ tail, finished, localEnd, .added step chain⟩

/-- The original public declarations provide the seed list, the original
package-unit history provides the rows, and each successor starts at the
previous row's tables. -/
structure UnitHistory.RoutineInventory {reader expression routines sources specification result}
    (history : UnitHistory reader expression routines sources specification result)
    (final : Prefix) (library : RoutineLibrary) (checks : List Predicate.Check) where
  specStart : SpecificationState
  specEnd : SpecificationState
  specRows : List SpecificationItem
  started : specificationStart (modelSpecificationCalls reader) (sources.prefix .packageSpecification)
    {units := sources.units} = .loop specStart
  specified : SpecificationInventories reader (sources.prefix .packageSpecification) specStart specRows (.ready specEnd)
  chain : RoutineChain ⟨.packed sources .packageBody, routines, sources.prefix .packageSpecification,
    specEnd, specificationSeeds specRows⟩ history.rows {} .empty final library checks

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
