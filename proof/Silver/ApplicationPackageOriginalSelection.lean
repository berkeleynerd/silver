module

public import Silver.ApplicationPackageOriginalSyntaxUnique

@[expose] public section

namespace Silver.ApplicationPackageOriginal.OriginalTools
open Compose Compose.Expressions Packages ApplicationPackages ApplicationPackageInitializers
open ApplicationPackageBodies.Recursive ApplicationPackageMain ApplicationAdmission

/-- The native readers and the equations identifying their source interpretation. -/
structure Context where
  completion : ApplicationPackageCompletion.Library
  reader : BooleanElaboration.Native.Reader
  packageReaders : Readers
  main : BodyLibraries
  mainOther : ApplicationPackageMain.Calls
  mainReaders : Readers
  other : ApplicationAdmission.Calls
  packageInterpreted : completion.readers = ApplicationPackageBodies.SourceSyntax.sourceReaders packageReaders
  mainInterpreted : main.readers = ApplicationPackageBodies.SourceSyntax.sourceReaders mainReaders

abbrev Context.Meaning (context : Context) (sources : ApplicationUnits.Bundle) :=
  SourceMeaning context.completion context.reader context.packageReaders context.main
    context.mainOther context.mainReaders context.other sources

/-- The original storage and native admission decision precede all tool operations. -/
def Context.Admitted (context : Context) (sources : ApplicationUnits.Bundle) : Prop :=
  sources.Representable ∧
    (analyzeApplication (packageCalls context.completion context.reader
      (context.main.calls context.mainOther) context.other) sources).accepted = true

structure Program (context : Context) (sources : ApplicationUnits.Bundle) where
  source : context.Meaning sources
  fallback : Source
  argument : MainArgumentAt (textOf sources)
    (argumentFrame (context.main.model context.mainOther) sources
      source.parsed.specification.exports source.parsed.body.info)
    (contextClauses (context.main.model context.mainOther) sources source.parsed.body.info).argumentsWith fallback

structure Reading (context : Context) (sources : ApplicationUnits.Bundle) where
  program : Program context sources
  native : program.source.NativeFacts
  checked : program.source.Checked

private theorem argument_literal_fields {text fallback : Source} {before after : ParserState}
    (read : ArgumentAt text before fallback after) :
    argumentFirst text before = after.dynamicFirst ∧ before.contextFirst = after.contextFirst ∧
      before.packageFirst = after.packageFirst ∧ before.packageAfter = after.packageAfter ∧
      LiteralReading text (argumentDefaultPosition text before) fallback (argumentParts text before).fallback := by
  cases read with
  | argument parts _ _ _ literal =>
    refine ⟨congrArg ArgumentParts.first parts, rfl, rfl, rfl, ?_⟩
    rwa [parts]

private theorem argument_literal_unique {text left right : Source} {first second entry : ParserState}
    (one : ArgumentAt text first left entry) (two : ArgumentAt text second right entry) :
    left = right := by
  obtain ⟨name₁, context₁, package₁, after₁, literal₁⟩ := argument_literal_fields one
  obtain ⟨name₂, context₂, package₂, after₂, literal₂⟩ := argument_literal_fields two
  have position : argumentDefaultPosition text first = argumentDefaultPosition text second := by
    unfold argumentDefaultPosition argumentAfter
    rw [name₁.trans name₂.symm, context₁.trans context₂.symm,
      package₁.trans package₂.symm, after₁.trans after₂.symm]
  rw [position] at literal₁
  exact literalReading_unique literal₁ literal₂

/-- The retained post-argument frame fixes the literal even when the two
readings have different hidden pre-frames. -/
theorem argument_fallback_unique {text left right : Source} {entry : ParserState} {hasArgument : Bool}
    (first : MainArgumentAt text entry hasArgument left) (second : MainArgumentAt text entry hasArgument right) :
    left = right := by
  cases first with
  | absent => cases second; rfl
  | present one =>
    cases second with
    | present two => exact argument_literal_unique one two

/-- Independent programs on the original Bundle have the same parsed histories,
syntax and argument literal. This comparison takes only source witnesses. -/
theorem Program.unique {context : Context} {sources : ApplicationUnits.Bundle}
    (left right : Program context sources) : left = right := by
  rcases left with ⟨source, fallback, argument⟩
  rcases right with ⟨source', fallback', argument'⟩
  cases SourceMeaning.unique source source'
  cases argument_fallback_unique argument argument'
  rfl

/-- Follow the actual specification and body reads, their routine and header
inventories, then Main in that exact package environment. Mathematical choice
extracts finite data at each existing source-reader existence theorem. Every
extracted history is indexed by its own original inputs and output. The
optional argument is read in the resulting Main entry frame. -/
noncomputable def Context.read (context : Context) (sources : ApplicationUnits.Bundle)
    (admitted : context.Admitted sources) : Reading context sources := by
  have parsedRead := package_domains context.completion context.reader context.main
    context.mainOther context.other sources admitted.1 admitted.2
  let parsed := Classical.choose parsedRead
  obtain ⟨valid, bodyFrame, mainFrame, typed, units, mainAccepted⟩ := Classical.choose_spec parsedRead
  have packageRead := package_syntax context.completion context.reader context.packageReaders
    context.packageInterpreted parsed valid bodyFrame typed
  let package := Classical.choose packageRead
  obtain ⟨phases, summaries, headerChecks⟩ := Classical.choose_spec packageRead
  have signatures : (buildSummaryLibrary package.entries).environment.signatures =
      (ApplicationPackageCalls.completedEnvironment parsed.body.info).map RoutineEffects.signature := by
    rw [summary_signatures, summaries]
  have inventoryRead := context.main.original_assembly context.mainOther context.mainReaders context.mainInterpreted
    parsed valid mainFrame typed units (buildSummaryLibrary package.entries).environment signatures mainAccepted
  let inventory := Classical.choose inventoryRead
  have codeRead := Classical.choose_spec inventoryRead
  let code := Classical.choose codeRead
  obtain ⟨declarations, entry, functions, procedures, _tree, body, bodyChecked, bodyChecks⟩ :=
    Classical.choose_spec codeRead
  have headerRead := ApplicationPackageScalarHeaders.main_headers declarations
  let headers := Classical.choose headerRead
  obtain ⟨headerSource, scalarChecks⟩ := Classical.choose_spec headerRead
  let main : MainSyntax parsed context.main context.mainOther context.mainReaders
      (buildSummaryLibrary package.entries).environment :=
    ⟨inventory, code, declarations, body, headers, headerSource⟩
  let source : context.Meaning sources := ⟨parsed, package, main⟩
  have native : source.NativeFacts := ⟨valid, bodyFrame, mainFrame, typed, units, mainAccepted⟩
  have checked : source.Checked := by
    refine ⟨phases, summaries, headerChecks, entry, functions, procedures, bodyChecked, ?_⟩
    change Predicate.discharged (headers.obligations.map Predicate.Obligation.scalar ++ _) = true
    rw [Predicate.discharged_append, Predicate.scalar_discharged, scalarChecks, bodyChecks]
    rfl
  have argumentRead := source.original_argument native
  exact ⟨⟨source, Classical.choose argumentRead, Classical.choose_spec argumentRead⟩, native, checked⟩

/-- The program picked by admission, whose source data agree with every
independent reading by `Program.unique`. -/
def Program.Selected {context : Context} {sources : ApplicationUnits.Bundle}
    (program : Program context sources) : Prop :=
  ∃ admitted : context.Admitted sources, program = (context.read sources admitted).program

theorem Program.Selected.unique {context : Context} {sources : ApplicationUnits.Bundle}
    {left right : Program context sources} (_first : left.Selected) (_second : right.Selected) : left = right :=
  Program.unique left right

end Silver.ApplicationPackageOriginal.OriginalTools
