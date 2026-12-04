module

public import Silver.ScalarControlPackageLibrary

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Compose Predicate Packages PackageBindings ApplicationPackages ApplicationPackageFrameLayout
open ApplicationPackageBodies ApplicationPackageDeclarations ApplicationPackageInitializers
open ExpressionFunctions ExpressionFunctions.PackageNative Initializers ControlBlocks

/-- The statement checks of a procedure end at its body exit. A function also
checks its written return against the domain from its own physical header. -/
def terminalChecks (file : OriginalFile) (h : PackageHeader) (ready : InitializationFrame)
    (static : Bodies) (code : Block) (result : Option (ParsedInput ReadExpression)) : Option (List Predicate.Obligation) :=
  let ctx := bodyContext h ready
  let storage := layout file.prefixBytes.length h.signature.info ctx
  let entry := ctx.flow (input h ready).scan.facts
  match result with
  | none => (code.check ctx storage static entry).map (·.obligations)
  | some value => (Mixed.Ordinary.Tail.mk code value).check ctx storage static entry (RoutineReturn.domain (mark h))

theorem TerminalAt.check_inventory {file h ready static env scan code arm value}
    (source : TerminalAt file h ready static env scan code arm value) (block : BlockAt file h ready static env scan code) :
    ∃ checks, terminalChecks file h ready static code value = some checks ∧ Predicate.discharged checks = true := by
  cases source with
  | procedure =>
    obtain ⟨checks, body, valid⟩ := block.source.checked block.readers
    exact ⟨checks, by simp only [terminalChecks, body, Option.map_some], valid⟩
  | function _ returned => exact returned.original.checked block.readers block.arrays

def Installation.preludeChecks (i : Installation) (file : OriginalFile) (c : OrdinaryCalls) (globals : ParserState)
    (info : Metadata) (specText : Source) (specEnd : SpecificationState) (seeds : List ConstantSeed)
    (env : Statements.Environment) : List Predicate.Obligation :=
  let h := packageHeader file.prefixBytes globals info
  let s := begun c file.prefixBytes i.locals
  let ctx := PackageSeed.context h.signature.info specText.length specEnd.exports h.frame
  let entry := PackageSeed.facts h.signature.info specText.length specEnd.exports h.frame (routineInputs h.signature.info h.item) seeds
  initializerChecks ctx entry i.code.init.declarations ++
    OutputPrefix.schemas s.frame 0 (env.functions.bodies (initialState info.stateSchema)) i.code.init.outputs

/-- Declaration, output-initialization, statement and return checks for this
installation in their source order. The function uses the incoming prefix. -/
def Installation.checks (i : Installation) (file : OriginalFile) (c : OrdinaryCalls) (globals : ParserState)
    (info : Metadata) (specText : Source) (specEnd : SpecificationState) (seeds : List ConstantSeed)
    (env : Statements.Environment) : Option (List Predicate.Check) :=
  let h := packageHeader file.prefixBytes globals info
  let static := env.functions.bodies (initialState info.stateSchema)
  let prelude := i.preludeChecks file c globals info specText specEnd seeds env
  (terminalChecks file h i.ready static i.code.statements i.code.result).map fun terminal => (prelude ++ terminal).map Predicate.Check.path

theorem Installation.Original.checks_complete {i file c globals info specText specEnd seeds env out}
    (original : Installation.Original i file c globals info specText specEnd seeds env out) :
    ∃ checks, i.checks file c globals info specText specEnd seeds env = some checks ∧
      ∀ check ∈ checks, check.InFragment := by
  let h := packageHeader file.prefixBytes globals info
  let static := env.functions.bodies (initialState info.stateSchema)
  obtain ⟨checks, body, valid⟩ := original.source.returned.check_inventory original.source.original
  let prelude := i.preludeChecks file c globals info specText specEnd seeds env
  refine ⟨(prelude ++ checks).map Predicate.Check.path, ?_, ?_⟩
  · exact congrArg (Option.map fun terminal => (prelude ++ terminal).map Predicate.Check.path) body
  · intro check member
    obtain ⟨obligation, included, rfl⟩ := List.mem_map.mp member
    rcases List.mem_append.mp included with prelude | result
    · exact List.all_eq_true.mp original.discharged obligation prelude
    · exact List.all_eq_true.mp valid obligation result

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
