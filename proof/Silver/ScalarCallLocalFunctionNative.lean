module

public import Silver.ScalarCallLocalFunction
public import Silver.ScalarCallFunctionBodyNative

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Ordinary
open Predicate Compose Packages PackageBindings Initializers ExpressionFunctions ApplicationPackages

/-- The original wrapper observes these exact local, parameter, statement and
return readings. These are data equalities, not assumptions of body safety. -/
structure FunctionObservations (d : LocalFunction) (calls : FunctionBodyNative.Calls)
    (outer : ParserState) (arguments : Bool) (after : ApplicationScan) : Prop where
  ordinary : fixedAfter d.file.prefixBytes (functionHeaderFrame d.file.prefixBytes outer arguments).position "(" false = 0
  locals : calls.locals d.file.prefixBytes (functionHeaderFrame d.file.prefixBytes outer arguments) arguments
    (localCatalog (functionHeaderFrame d.file.prefixBytes outer arguments)) = d.locals.control
  bound : parameterFrame d.file.prefixBytes d.locals.control = d.bound
  body : calls.body d.file.prefixBytes d.context d.start.scan .returnOnly
    (localCatalog (functionHeaderFrame d.file.prefixBytes outer arguments)) {} = after.scan
  returned : calls.returned d.file.prefixBytes d.context after.scan d.resultType
    (localCatalog (functionHeaderFrame d.file.prefixBytes outer arguments)) =
      NativeInput.projected ⟨d.context, localCatalog (functionHeaderFrame d.file.prefixBytes outer arguments), none⟩
        (some d.tail.returned)

def LocalFunction.endFirst (d : LocalFunction) : Nat :=
  skipAt d.file.prefixBytes (fixedAfter d.file.prefixBytes
    (fixedAfter d.file.prefixBytes d.tail.returned.after ";" false) "end" true)

def LocalFunction.endAfter (d : LocalFunction) : Nat := nameAfter d.file.prefixBytes d.endFirst

def LocalFunction.following (d : LocalFunction) : Nat := fixedAfter d.file.prefixBytes d.endAfter ";" false

def LocalFunction.installed (d : LocalFunction) (outer : ParserState) (arguments : Bool)
    (after : ApplicationScan) : ParserState :=
  let header := functionHeaderFrame d.file.prefixBytes outer arguments
  {outer with
    position := d.following
    functions := FunctionBindings.append header.functions
      ⟨functionNameFirst d.file.prefixBytes outer, functionNameAfter d.file.prefixBytes outer,
        header.firstParameter, header.functions.parameters.length - header.firstParameter + 1,
        d.resultType.kind, d.resultType.bounds⟩
    «hiding» := hideName d.file.prefixBytes outer.hiding
      (functionNameFirst d.file.prefixBytes outer) (functionNameAfter d.file.prefixBytes outer)
    assignedInFunctions := outer.assignedInFunctions || after.scan.assigned
    subtypeNames := {outer.subtypeNames with hiddenCalls := (outer.subtypeNames.hiddenCalls.add d.file.prefixBytes
      (functionNameFirst d.file.prefixBytes outer) (functionNameAfter d.file.prefixBytes outer))}}

/-- Successful native admission installs the body that was read, including its
terminal expression and own closing name. It preserves all other outer fields. -/
theorem FunctionObservations.installed {d calls outer arguments prior lengths after}
    (observed : FunctionObservations d calls outer arguments after)
    (source : LocalAt d outer arguments prior
      (functionHeaderFrame d.file.prefixBytes outer arguments) lengths after)
    (accepted : (FunctionBodyNative.declaration calls d.file.prefixBytes outer arguments).position ≠ 0) :
    d.locals.control.position ≠ 0 ∧ d.bound.position ≠ 0 ∧
      after.scan.position ≠ 0 ∧ d.tail.returned.after ≠ 0 ∧ d.endFirst ≠ 0 ∧
      d.endFirst < d.endAfter ∧
      Named.equalName d.file.prefixBytes (functionNameFirst d.file.prefixBytes outer)
        (functionNameAfter d.file.prefixBytes outer) d.endFirst d.endAfter = true ∧
      outer.position < d.following ∧
      FunctionBodyNative.declaration calls d.file.prefixBytes outer arguments = d.installed outer arguments after := by
  obtain ⟨_, _, _, _, declaration⟩ := FunctionBodyNative.declaration_stages accepted
  have success := declaration ▸ accepted
  have stages := FunctionBodyNative.ordinary_installed observed.ordinary success
  dsimp only at stages
  simp only [FunctionBodyNative.Frame.initial, observed.ordinary, ne_eq, not_true_eq_false,
    decide_false, Bool.false_eq_true, ↓reduceIte, observed.locals, observed.bound] at stages
  have result : FunctionBodyNative.ordinaryResult calls
      { text := d.file.prefixBytes, outer := outer,
        frame := functionHeaderFrame d.file.prefixBytes outer arguments,
        first := functionNameFirst d.file.prefixBytes outer,
        after := functionNameAfter d.file.prefixBytes outer,
        resultType := functionHeaderResult d.file.prefixBytes outer arguments,
        arguments := arguments, catalog := localCatalog (functionHeaderFrame d.file.prefixBytes outer arguments),
        expressionForm := false, locals := d.locals.control, bound := d.bound,
        context := d.context } =
      ⟨after.scan, NativeInput.parsedResult
        ⟨d.context, localCatalog (functionHeaderFrame d.file.prefixBytes outer arguments), none⟩ d.tail.returned,
        d.endFirst, d.endAfter⟩ := by
    dsimp only [FunctionBodyNative.ordinaryResult]
    change (let scan := calls.body _ d.context d.start.scan .returnOnly _ {}
      let value := calls.returned _ d.context scan _ _
      let first := skipAt _ (fixedAfter _ (fixedAfter _ value.after ";" false) "end" true)
      FunctionBodyNative.OrdinaryResult.mk scan value first (nameAfter _ first)) = _
    rw [observed.body]
    dsimp only
    rw [← source.resultRead, observed.returned]
    rfl
  change d.locals.control.position ≠ 0 ∧ d.bound.position ≠ 0 ∧ _ at stages
  simp only [LocalFunction.context, procedurePrefixContext] at result
  rw [result] at stages
  obtain ⟨locals, bound, allowed, progress, installed⟩ := stages
  simp only [FunctionBodyNative.OrdinaryResult.rejected, NativeInput.parsedResult,
    Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false'] at allowed
  exact ⟨locals, bound, allowed.1.1.1.1, of_decide_eq_false allowed.1.1.1.2, allowed.1.1.2,
    Nat.lt_of_not_ge allowed.1.2, allowed.2, progress, by
      rw [declaration, installed]
      simp only [FunctionBodyNative.Frame.install, LocalFunction.installed, source.resultRead]
      rfl⟩

end Silver.ScalarFunctions.Occurrence.Mixed.Ordinary
