module

public import Silver.ScalarExpressionFunctionPackageInvocation

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Compose.Expressions Predicate Packages Occurrence
open ApplicationPackageDeclarations ApplicationPackageBodies ApplicationPackageRoutineSources
open ApplicationPackageInitializers ApplicationPackageObjectRows ApplicationPackageFrameLayout

/-- Construct the next callable prefix directly from a successful physical
expression completion. The executable callback's declaration-only catalogue
agrees with the growing semantic prefix; no completed-body premise is added. -/
theorem physical_expression_prefix {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    {reader : BooleanElaboration.Native.Reader} {specText : Source} {specStart specEnd : SpecificationState}
    {specRows : List SpecificationItem} (specified : SpecificationInventories reader specText specStart specRows (.ready specEnd))
    (specValid : ValidText specText) (specFrame : ReaderFrame specText specStart.exports)
    (specOrder : FrameOrder specStart.exports) (specEmpty : specStart.exports.scalarNames = [])
    (original : file.Valid) (valid : ValidText file.prefixBytes)
    (history : RoutineFrameFacts specText specEnd.exports.scalarNames file.prefixBytes globals info)
    (schemaValid : info.stateSchema.Valid) {p : Prefix} {library : RoutineLibrary} (before : PrefixFacts info p library)
    (locals : p.locals = []) (calls : OrdinaryCalls) (started : file.first ≤ globals.position)
    (chosen : selected file.prefixBytes (packageHeader file.prefixBytes globals info))
    (present : (run (Initializers.MainPhysical.expression file) calls file.prefixBytes globals info).globals.position ≠ 0) :
    let out := run (Initializers.MainPhysical.expression file) calls file.prefixBytes globals info
    ∃ next ordinary, PrefixFacts out.info next ordinary ∧ next.locals = [] := by
  have equality := expression_run before locals valid history.framed history.typed calls (selected_eligible chosen present)
  rw [equality] at present ⊢
  obtain ⟨_, body, start, close, _, _, _, _, next, _⟩ :=
    expression_successor specified specValid specFrame specOrder specEmpty original valid history schemaValid
      before calls started chosen present
  exact ⟨_, _, next, locals⟩

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
