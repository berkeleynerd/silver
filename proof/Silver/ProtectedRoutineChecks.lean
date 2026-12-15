module

public import Silver.ProtectedActionLibrary
public import Silver.ProtectedOrdinaryLibrary

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionRuntime
open Compose Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageInitializers ApplicationPackageFrameLayout
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Occurrence.Mixed.ControlBlocks ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Initializers

/-- A protected procedure is checked at its actual disabled-effect entry.
Functions add their source return against the original result domain. -/
def terminalChecks (file : OriginalFile) (calls : Completion.Calls) (h : PackageHeader)
    (ready : InitializationFrame) (static : Bodies) (code : Block)
    (result : Option (ParsedInput ReadExpression)) : Option (List Predicate.Obligation) :=
  let ctx := Completion.context calls h ready
  let storage := layout file.prefixBytes.length h.signature.info ctx
  let entry := ctx.flow (Completion.input calls h ready).scan.facts
  match result with
  | none => (code.check ctx storage static entry).map (·.obligations)
  | some value => (Mixed.Ordinary.Tail.mk code value).check ctx storage static entry
      (RoutineReturn.domain (mark h))

theorem Source.check_inventory {code file calls h before ready seeds env schema scan arm effects}
    (source : Source code file calls h before ready seeds env schema scan arm effects) :
    ∃ checks, terminalChecks file calls h ready (env.functions.bodies (initialState schema))
      code.statements code.result = some checks ∧ discharged checks = true := by
  rcases code with ⟨init, statements, result⟩
  cases result with
  | none =>
    obtain ⟨checks, read, safe⟩ :=
      ActionSource.terminal_checked source.terminal source.block source.contexts source.bodies
    exact ⟨checks, by simp only [terminalChecks, read, Option.map_some], safe⟩
  | some value =>
    obtain ⟨checks, read, safe⟩ :=
      ActionSource.terminal_checked source.terminal source.block source.contexts source.bodies
    exact ⟨checks, read, safe⟩

def Installation.preludeChecks (i : Installation) (file : OriginalFile) (calls : Completion.Calls)
    (globals : ParserState) (info : Metadata) (specText : Silver.Source) (specResult : SpecificationResult)
    (seeds : List ConstantSeed) (env : Statements.Environment) : List Predicate.Obligation :=
  let h := packageHeader file.prefixBytes globals info
  let s := begun calls.ordinary file.prefixBytes i.locals
  let ctx := PackageSeed.context h.signature.info specText.length specResult.exports h.frame
  let entry := PackageSeed.facts h.signature.info specText.length specResult.exports h.frame
    (routineInputs h.signature.info h.item) seeds
  initializerChecks ctx entry i.code.init.declarations ++
    OutputPrefix.schemas s.frame 0 (env.functions.bodies (initialState info.stateSchema)) i.code.init.outputs

/-- Checks retain the original declaration, output, statement and return
order and the incoming callable prefix used to interpret those source bytes. -/
def Installation.checks (i : Installation) (file : OriginalFile) (calls : Completion.Calls)
    (row : BodyFrame.OperationRow)
    (specText : Silver.Source) (specResult : SpecificationResult) (seeds : List ConstantSeed)
    (env : Statements.Environment) : Option (List Predicate.Check) :=
  let h := packageHeader file.prefixBytes row.before row.info
  let prelude := i.preludeChecks file calls row.before row.info specText specResult seeds env
  (terminalChecks file calls h i.ready (env.functions.bodies (initialState row.info.stateSchema))
    i.code.statements i.code.result).map fun terminal => (prelude ++ terminal).map Predicate.Check.path

theorem Installation.Original.checks_complete {i file calls declarations row specText specResult seeds env}
    (original : Installation.Original i file calls declarations row specText specResult seeds env) :
    ∃ checks, i.checks file calls row specText specResult seeds env = some checks ∧
      ∀ check ∈ checks, check.InFragment := by
  obtain ⟨checks, body, safe⟩ := original.source.check_inventory
  let prelude := i.preludeChecks file calls row.before row.info specText specResult seeds env
  refine ⟨(prelude ++ checks).map Predicate.Check.path, ?_, ?_⟩
  · exact congrArg (Option.map fun terminal => (prelude ++ terminal).map Predicate.Check.path) body
  · intro check member
    obtain ⟨obligation, included, rfl⟩ := List.mem_map.mp member
    exact (List.mem_append.mp included).elim
      (List.all_eq_true.mp original.discharged obligation) (List.all_eq_true.mp safe obligation)

end Silver.Packages.ProtectedObjects.ActionRuntime

namespace Silver.Packages.ProtectedObjects.OrdinaryRuntime
open Compose Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageInitializers ApplicationPackageFrameLayout
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Occurrence.Mixed.ControlBlocks ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Initializers

def terminalChecks (file : OriginalFile) (h : PackageHeader) (ready : InitializationFrame)
    (static : Bodies) (code : Block) (result : Option (ParsedInput ReadExpression)) : Option (List Predicate.Obligation) :=
  let ctx := bodyContext h ready
  let storage := layout file.prefixBytes.length h.signature.info ctx
  let entry := ctx.flow (input h ready).scan.facts
  match result with
  | none => (code.check ctx storage static entry).map (·.obligations)
  | some value => (Mixed.Ordinary.Tail.mk code value).check ctx storage static entry (RoutineReturn.domain (mark h))

theorem source_check_inventory {w code file h before ready seeds env schema scan arm effects}
    (source : OrdinarySource.FullRoutineSource w code file h before ready seeds env schema scan arm effects) :
    ∃ checks, terminalChecks file h ready (env.functions.bodies (initialState schema))
      code.statements code.result = some checks ∧ discharged checks = true := by
  rcases code with ⟨init, statements, result⟩
  cases result with
  | none =>
    obtain ⟨checks, read, safe⟩ := source.returned.checked source.original
    exact ⟨checks, by simp only [terminalChecks, read, Option.map_some], safe⟩
  | some value =>
    obtain ⟨checks, read, safe⟩ := source.returned.checked source.original
    exact ⟨checks, read, safe⟩

def Installation.preludeChecks (i : Installation) (file : OriginalFile) (declarations : OrdinaryCalls)
    (globals : ParserState) (info : Metadata) (specText : Silver.Source) (specResult : SpecificationResult)
    (seeds : List ConstantSeed) (env : Statements.Environment) : List Predicate.Obligation :=
  let h := packageHeader file.prefixBytes globals info
  let s := begun declarations file.prefixBytes i.locals
  let ctx := PackageSeed.context h.signature.info specText.length specResult.exports h.frame
  let entry := PackageSeed.facts h.signature.info specText.length specResult.exports h.frame
    (routineInputs h.signature.info h.item) seeds
  initializerChecks ctx entry i.code.init.declarations ++
    OutputPrefix.schemas s.frame 0 (env.functions.bodies (initialState info.stateSchema)) i.code.init.outputs

def Installation.checks (i : Installation) (file : OriginalFile) (declarations : OrdinaryCalls)
    (globals : ParserState) (info : Metadata) (specText : Silver.Source) (specResult : SpecificationResult)
    (seeds : List ConstantSeed) (env : Statements.Environment) : Option (List Predicate.Check) :=
  let h := packageHeader file.prefixBytes globals info
  let prelude := i.preludeChecks file declarations globals info specText specResult seeds env
  (terminalChecks file h i.ready (env.functions.bodies (initialState info.stateSchema))
    i.code.statements i.code.result).map fun terminal => (prelude ++ terminal).map Predicate.Check.path

theorem Installation.Original.checks_complete {i workers file calls declarations globals info specText specResult seeds env out}
    (original : Installation.Original i workers file calls declarations globals info specText specResult seeds env out) :
    ∃ checks, i.checks file declarations globals info specText specResult seeds env = some checks ∧
      ∀ check ∈ checks, check.InFragment := by
  obtain ⟨checks, body, safe⟩ := source_check_inventory original.source
  let prelude := i.preludeChecks file declarations globals info specText specResult seeds env
  refine ⟨(prelude ++ checks).map Predicate.Check.path, ?_, ?_⟩
  · exact congrArg (Option.map fun terminal => (prelude ++ terminal).map Predicate.Check.path) body
  · intro check member
    obtain ⟨obligation, included, rfl⟩ := List.mem_map.mp member
    exact (List.mem_append.mp included).elim
      (List.all_eq_true.mp original.discharged obligation) (List.all_eq_true.mp safe obligation)

end Silver.Packages.ProtectedObjects.OrdinaryRuntime
