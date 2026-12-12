module

public import Silver.ProtectedActionBlockSource
public import Silver.ProtectedCompletionReturnSource
public import Silver.ScalarControlPackageTerminalLocality

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Completion
open Compose Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

attribute [local irreducible] stateUnion

/-- The current return stage uses the shared ordinary callback on every
input, including rejected scans. Its catalogue is the actual header's. -/
theorem checkedReturn_ordinary (calls : Calls) (text : Source) (h : PackageHeader)
    (ctx : ParseContext) (scanned : ApplicationScan) :
    checkedReturn calls text h ctx scanned =
      PackageNative.checkedReturn calls.ordinary text h.catalog h ctx scanned := rfl

theorem checkedReturn_procedure {calls : Calls} {text ctx scanned returned} {h : PackageHeader}
    (kind : h.item.kind = .procedure)
    (parsed : checkedReturn calls text h ctx scanned = some returned) : returned = scanned := by
  rw [checkedReturn_ordinary] at parsed
  exact PackageNative.checkedReturn_procedure kind parsed

theorem checkedReturn_function_reads {calls : Calls} {text ctx scanned returned} {h : PackageHeader}
    (kind : h.item.kind = .function)
    (parsed : checkedReturn calls text h ctx scanned = some returned) :
    returned.reads = stateUnion scanned.reads
      (calls.ordinary.returned text ctx scanned.scan (mark h) h.catalog).reads.stateReads := by
  simp only [checkedReturn, kind, ↓reduceIte] at parsed
  split at parsed
  · contradiction
  · split at parsed
    · contradiction
    · exact (congrArg ApplicationScan.reads (Option.some.inj parsed)).symm

/-- These are the footer's actual masks. Runtime-summary normalization and
protected acquisition are independent fields and do not enter this fact. -/
theorem checkedEnding_masks {calls : Calls} {text globals h scanned result}
    (parsed : checkedEnding calls text globals h scanned = some result) :
    result.value.reads = scanned.reads ∧ result.value.writes = scanned.writes := by
  obtain ⟨value, ending, saved⟩ := Option.map_eq_some_iff.mp parsed
  cases saved
  obtain ⟨_, _, source⟩ := PackageNative.checkedEnding_source ending
  rw [source]
  exact ⟨rfl, rfl⟩

end Silver.Packages.ProtectedObjects.Completion

namespace Silver.Packages.ProtectedObjects.ActionSource
open Compose Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Occurrence.Mixed.ControlBlocks
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ApplicationPackageFrameLayout ApplicationPackageRoutineResults Initializers

theorem ActionBlockAt.function_context {file calls h state static env scanned code}
    (block : ActionBlockAt file calls h state static env scanned code)
    (kind : h.item.kind = .function)
    (reader : calls.ordinary.primitives.contextFor = Predicate.contextFor) :
    Completion.context calls h state = PackageBody.bodyContext h state :=
  (current_context calls h state block.locked reader).trans
    (PackageBody.bodyContext_function state kind).symm

theorem ActionBlockAt.function_input {file calls h state static env scanned code}
    (block : ActionBlockAt file calls h state static env scanned code)
    (kind : h.item.kind = .function)
    (reader : calls.ordinary.primitives.bodyFor = Predicate.bodyFor) :
    Completion.input calls h state = PackageBody.input h state := by
  rw [current_input calls h state block.locked reader]
  simp only [PackageBody.input, kind, reduceCtorEq, decide_false]
  rfl

/-- Only a function has the ordinary closed-body operands. This bridge
retains the action's exact source-selected code; it cannot be applied to a
protected procedure with its distinct disabled-effect entry. -/
theorem ActionBlockAt.function_block {file calls h state static env scanned code}
    (block : ActionBlockAt file calls h state static env scanned code)
    (kind : h.item.kind = .function)
    (contexts : calls.ordinary.primitives.contextFor = Predicate.contextFor)
    (bodies : calls.ordinary.primitives.bodyFor = Predicate.bodyFor) :
    PackageBody.BlockAt file h state static env scanned code := by
  have ctx := block.function_context kind contexts
  have entered := block.function_input kind bodies
  refine ⟨?_, ?_, block.shape, fun _ => block.silent, ?_, fun _ => block.noProcedures,
    Block.noProcedures_match block.noProcedures env, ?_, ?_, ?_, ?_,
    block.started, block.bounded, ?_, block.path⟩
  · rw [← ctx, ← entered]
    exact block.source
  · have anchored := block.anchored
    dsimp only [blockMachine] at anchored
    rw [ctx, entered] at anchored
    exact anchored
  · rw [← ctx]
    exact block.binders
  · rw [← ctx]
    exact block.covered
  · rw [← entered]
    exact block.incoming
  · rw [← ctx]
    exact block.readers
  · rw [← ctx]
    exact block.arrays
  · rw [← ctx]
    exact block.compatible

/-- Terminal checks use the current action operands for both kinds. Only
the function branch invokes the ordinary function bridge. -/
theorem terminal_checked {file calls h state static env scanned code arm value}
    (source : PackageBody.TerminalAt file h state static env scanned code arm value)
    (block : ActionBlockAt file calls h state static env scanned code)
    (contexts : calls.ordinary.primitives.contextFor = Predicate.contextFor)
    (bodies : calls.ordinary.primitives.bodyFor = Predicate.bodyFor) :
    let ctx := Completion.context calls h state
    let frame := layout file.prefixBytes.length h.signature.info ctx
    match value with
    | none => ∃ checks, code.check ctx frame static (ctx.flow (Completion.input calls h state).scan.facts) =
        some ⟨ctx.flow scanned.scan.facts, checks⟩ ∧ discharged checks = true
    | some v => ∃ checks, (Mixed.Ordinary.Tail.mk code v).check ctx frame static
        (ctx.flow (Completion.input calls h state).scan.facts) (RoutineReturn.domain (mark h)) =
        some checks ∧ discharged checks = true := by
  cases source with
  | procedure => exact block.checked
  | function kind returned =>
    have ordinary := block.function_block kind contexts bodies
    dsimp only
    rw [block.function_context kind contexts, block.function_input kind bodies]
    exact returned.original.checked ordinary.readers ordinary.arrays

/-- Procedures collect their actual writable formals in signature order
from the disabled action frame. Functions execute the original return term.
Neither branch imposes a validity guard on an incoming caller world. -/
theorem terminal_executed {file calls h state env scanned code arm value}
    {reference : ScalarFunctions.Frame} {schema : StateSchema}
    (source : PackageBody.TerminalAt file h state (env.functions.bodies reference) env scanned code arm value)
    (block : ActionBlockAt file calls h state (env.functions.bodies reference) env scanned code)
    (contexts : calls.ordinary.primitives.contextFor = Predicate.contextFor)
    (bodies : calls.ordinary.primitives.bodyFor = Predicate.bodyFor)
    (prefixValid : env.functions.Valid schema) (empty : state.frame.arrayNames.names = [])
    {runtime : Statements.Runtime}
    (fit : runtime.Fits (Completion.context calls h state)
      (layout file.prefixBytes.length h.signature.info (Completion.context calls h state)) schema
      ((Completion.context calls h state).flow scanned.scan.facts)) :
    ∃ values, PackageBody.resultValues file h state env.functions runtime value = some values ∧
      ArgumentsFit (h.item.signature h.signature.info).outputTypes values := by
  cases source with
  | procedure kind rows localNames =>
    have actual := current_context calls h state block.locked contexts
    rw [actual] at fit
    refine ⟨_, rfl, ?_⟩
    simp only [Routine.signature, kind, RoutineSignature.outputTypes]
    exact PackageBody.procedure_outputs_fit rows localNames empty runtime.world runtime.shared fit.declared
  | function kind returned =>
    have ordinary := block.function_block kind contexts bodies
    rw [block.function_context kind contexts] at fit
    exact PackageBody.TerminalAt.executed (.function kind returned) ordinary prefixValid empty fit

end Silver.Packages.ProtectedObjects.ActionSource

namespace Silver.Packages.ProtectedObjects.ActionReturns
open Compose Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Occurrence.Mixed.ControlBlocks
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ApplicationPackageFrameLayout ApplicationPackageRoutineResults ApplicationPackageSourceEffects Initializers
open ActionSource

attribute [local irreducible] stateUnion Metadata.effectCells ReadEffects.complete

/-- Current function acceptance supplies the original scalar return, its
complete checked body and result-read footprint in the actual footer masks.
No protected-procedure runtime summary participates in this construction. -/
theorem function_result {file : OriginalFile} {length reader cells base h state static env scanned code returned result globals}
    (block : ActionBlockAt file (PackageReaders.completionCalls file length reader cells base)
      h state static env scanned code)
    (kind : h.item.kind = .function) (closed : ClosedFunctionContext (context state))
    (same : SameDeclarations (CatalogDeclarations.lookup h.catalog (context state).arrayTypes) static)
    (stored : env.functions.StoredReads h.signature.info)
    (capacity : h.signature.info.states.length ≤ maxStates)
    (parsed : let calls := PackageReaders.completionCalls file length reader cells base
      Completion.checkedReturn calls file.prefixBytes h (Completion.context calls h state) scanned = some returned)
    (ending : Completion.checkedEnding (PackageReaders.completionCalls file length reader cells base)
      file.prefixBytes globals h returned = some result) :
    ∃ value, PackageBody.ResultAt file h state static env scanned code result.value value ∧
      actionExpression value.value = true := by
  let calls := PackageReaders.completionCalls file length reader cells base
  have shared : Completion.checkedReturn (Completion.originalCalls file length reader cells base)
      file.prefixBytes h (Completion.context (Completion.originalCalls file length reader cells base) h state)
      scanned = some returned := parsed
  obtain ⟨value, read, projected, allowed, readOnly⟩ := current_read block.locked kind closed same shared
  have ordinary := block.function_block kind rfl rfl
  have ctx := PackageBody.bodyContext_function state kind
  have current := current_context calls h state block.locked rfl
  have original : RoutineReturn.read file (PackageBody.bodyContext h state) h.catalog scanned.scan static
      (initializerLengths file.prefixBytes (PackageBody.bodyContext h state)) (mark h) = some value := by
    rw [ctx]
    exact read
  have projection : calls.ordinary.returned file.prefixBytes (Completion.context calls h state)
      scanned.scan (mark h) h.catalog =
      NativeInput.parsedResult ⟨PackageBody.bodyContext h state, h.catalog, none⟩ value := by
    rw [current, ctx]
    exact projected
  have masks := Completion.checkedEnding_masks ending
  have reads := Completion.checkedReturn_function_reads kind parsed
  refine ⟨value, ⟨⟨ordinary.source, original, ordinary.started, ordinary.bounded,
    ordinary.compatible, ordinary.path⟩, ?_, masks.2.trans readOnly⟩, allowed⟩
  have privateRole : h.catalog.role = .packageRoutine ∨ h.catalog.role = .protectedAction :=
    Or.inr (locked_role block.locked)
  have covered := ReadEffects.complete_covered
    (⟨PackageBody.bodyContext h state, h.catalog, none⟩ : ReadEffects.Context) (Or.inr privateRole)
    capacity file.prefixBytes.length env.functions.reads
    (stored.covered (ctx := ⟨PackageBody.bodyContext h state, h.catalog, none⟩))
    value.value.term value.value.nested
  intro cell used
  rw [masks.1, reads, projection]
  exact union_right (info := h.signature.info) capacity scanned.reads _ cell (covered cell used)

/-- Result rows and their local-name facts come from the actual prelude.
They remain explicit structural premises until that prelude is assembled;
no totality or runtime-result property is assumed in their place. -/
theorem terminal_at {file : OriginalFile} {length reader cells base h state static env scanned code returned result globals}
    (block : ActionBlockAt file (PackageReaders.completionCalls file length reader cells base)
      h state static env scanned code)
    (closed : ClosedFunctionContext (context state))
    (same : SameDeclarations (CatalogDeclarations.lookup h.catalog (context state).arrayTypes) static)
    (stored : env.functions.StoredReads h.signature.info)
    (capacity : h.signature.info.states.length ≤ maxStates)
    (parsed : let calls := PackageReaders.completionCalls file length reader cells base
      Completion.checkedReturn calls file.prefixBytes h (Completion.context calls h state) scanned = some returned)
    (ending : Completion.checkedEnding (PackageReaders.completionCalls file length reader cells base)
      file.prefixBytes globals h returned = some result)
    (rows : h.item.kind = .procedure → ∃ actuals,
      ProcedureResultsAt (PackageBody.context state) (h.item.formals h.signature.info) actuals)
    (localNames : h.item.kind = .procedure → ∀ formal ∈ h.item.formals h.signature.info,
      ApplicationPackageNames.outerDeclaration h.signature.info formal.bodyName = false) :
    ∃ value, PackageBody.TerminalAt file h state static env scanned code result.value value ∧
      (∀ v, value = some v → actionExpression v.value = true) := by
  cases kind : h.item.kind with
  | function =>
    obtain ⟨value, original, allowed⟩ := function_result block kind closed same stored capacity parsed ending
    refine ⟨some value, .function kind original, ?_⟩
    intro v equal
    cases equal
    exact allowed
  | procedure =>
    obtain ⟨actuals, ordered⟩ := rows kind
    exact ⟨none, .procedure kind ordered (localNames kind), fun _ impossible => nomatch impossible⟩

end Silver.Packages.ProtectedObjects.ActionReturns
