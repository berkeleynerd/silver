module

public import Silver.ProtectedOrdinaryExpressionPrefix

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Completion
open Compose Predicate PackageBindings ApplicationPackageBodies
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

/-- Only the source-selected, non-action expression branch shares the old
expression dispatcher. No ordinary block or protected operation is replaced. -/
theorem expression_dispatch {expression : RunExpression} {calls : Calls} {text globals info}
    (eligible : (packageHeader text globals info).Eligible text info)
    (outside : (packageHeader text globals info).inAction = false) :
    run expression calls text globals info =
      PackageNative.dispatch text globals info expression (PackageNative.ordinaryBody calls.ordinary) := by
  let h := packageHeader text globals info
  obtain ⟨room, signed, formals, frame, kind, opening⟩ := eligible
  have chosen : selected text (packageHeader text globals info) := ⟨kind, opening⟩
  rw [PackageNative.eligible_dispatch ⟨room, signed, formals, frame, kind, opening⟩]
  simp only [run, Nat.not_le_of_gt room, signed, formals, Bool.false_eq_true, frame,
    arm, chosen, Completion.expression, outside, ↓reduceIte]
  cases value : expressionResult globals (expression text h.context h.frame.position (mark h) h.catalog) with
  | none => rfl
  | some result => rfl

theorem selected_outside {expression : RunExpression} {calls : Calls} {text globals info}
    (chosen : selected text (packageHeader text globals info))
    (present : (run expression calls text globals info).globals.position ≠ 0) :
    (packageHeader text globals info).inAction = false := by
  obtain ⟨_, _, _, _, result, accepted, _⟩ := accepted_arm present
  simp only [arm, chosen, ↓reduceIte, Completion.expression] at accepted
  split at accepted
  · contradiction
  · rename_i outside
    exact Bool.eq_false_iff.mpr outside

end Silver.Packages.ProtectedObjects.Completion

namespace Silver.Packages.ProtectedObjects.OrdinarySource
open Compose Compose.Expressions Predicate Packages ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageRoutineSources ApplicationPackageInitializers
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

/-- Construct an expression-function successor from the actual Current
completion. The checked source result supplies both callable dispatch views. -/
theorem current_expression_library {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    {reader : BooleanElaboration.Native.Reader} {specText : Source}
    {specInfo : PackageBindings.Metadata} {specResult : SpecificationResult}
    (specified : Specification.ExportSource reader specText specInfo specResult)
    (acceptedSpec : specResult.exports.position ≠ 0)
    (specValid : ValidText specText) (specTyped : specInfo.Typed)
    (original : file.Valid) (valid : ValidText file.prefixBytes)
    (history : ActionSource.RoutineSources specText specResult.exports.scalarNames file.prefixBytes globals info)
    (schemaValid : info.stateSchema.Valid) {p : Prefix} {library : RoutineLibrary}
    (before : PrefixFacts info p library) (noLocals : p.locals = [])
    (calls : Completion.Calls) (started : file.first ≤ globals.position)
    (chosen : selected file.prefixBytes (packageHeader file.prefixBytes globals info))
    (present : (Completion.run (MainPhysical.expression file) calls file.prefixBytes globals info).globals.position ≠ 0) :
    let out := Completion.run (MainPhysical.expression file) calls file.prefixBytes globals info
    ∃ next ordinary, PrefixFacts out.info next ordinary ∧ next.locals = [] := by
  have accepted := Completion.accepted_arm present
  have eligible : (packageHeader file.prefixBytes globals info).Eligible file.prefixBytes info :=
    ⟨accepted.1, accepted.2.1, accepted.2.2.1, accepted.2.2.2.1, chosen⟩
  have selectedOnly := Completion.expression_dispatch (expression := MainPhysical.expression file)
    (calls := calls) eligible (Completion.selected_outside chosen present)
  have equality := selectedOnly.trans
    ((run_dispatch (MainPhysical.expression file) calls.ordinary file.prefixBytes globals info).symm.trans
      (expression_run before noLocals valid history.reader history.typed calls.ordinary eligible))
  rw [equality] at present ⊢
  have matched := matched_of_native calls.ordinary original valid history.reader history.typed started chosen present
  obtain ⟨body, start, close, _, _, _, _, _, next, _⟩ :=
    matched_expression_library specified acceptedSpec specValid specTyped original valid history schemaValid before started matched
  exact ⟨_, _, next, noLocals⟩

end Silver.Packages.ProtectedObjects.OrdinarySource
