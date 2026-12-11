module

public import Silver.ScalarControlPackageResultRows

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Compose Predicate Packages PackageBindings ApplicationPackages ApplicationPackageFrameLayout ApplicationPackageBodies
open ApplicationPackageRoutineResults ExpressionFunctions ExpressionFunctions.PackageNative Initializers ControlBlocks

/-- A procedure collects its final writable formals in signature order. A
function evaluates its original return operand against the reached runtime. -/
def resultValues (file : OriginalFile) (h : PackageHeader) (s : InitializationFrame) (p : Prefix)
    (state : Statements.Runtime) : Option (ParsedInput ReadExpression) → Option (List ScalarFunctions.Value)
  | none => some ((outputCells (h.item.formals h.signature.info)).map (readCell state.shared.locals))
  | some v => do
    let value ← v.value.term.evaluate (evaluateAt (expressionActualOps (callerAt (bodyContext h s))) v.value.nested
      (p.bodies state.shared.globals)) (state.state (layout file.prefixBytes.length h.signature.info (bodyContext h s)))
    return [value]

inductive TerminalAt (file : OriginalFile) (h : PackageHeader) (s : InitializationFrame) (static : Bodies)
    (env : Statements.Environment) (scan : ApplicationScan) (code : Block) (arm : ArmResult) :
    Option (ParsedInput ReadExpression) → Prop
  | function {v} (kind : h.item.kind = .function) (returned : ResultAt file h s static env scan code arm v) :
      TerminalAt file h s static env scan code arm (some v)
  | procedure (kind : h.item.kind = .procedure) {actuals}
      (rows : ProcedureResultsAt (context s) (h.item.formals h.signature.info) actuals)
      (locals : ∀ f ∈ h.item.formals h.signature.info, ApplicationPackageNames.outerDeclaration h.signature.info f.bodyName = false) :
      TerminalAt file h s static env scan code arm none

theorem TerminalAt.executed {file h s env scan code arm value} {ref : ScalarFunctions.Frame} {schema : StateSchema}
    (source : TerminalAt file h s (env.functions.bodies ref) env scan code arm value)
    (block : BlockAt file h s (env.functions.bodies ref) env scan code)
    (prefixValid : env.functions.Valid schema) (empty : s.frame.arrayNames.names = []) {state : Statements.Runtime}
    (fit : state.Fits (bodyContext h s) (layout file.prefixBytes.length h.signature.info (bodyContext h s)) schema ((bodyContext h s).flow scan.scan.facts)) :
    ∃ values, resultValues file h s env.functions state value = some values ∧
      ArgumentsFit (h.item.signature h.signature.info).outputTypes values := by
  cases source with
  | procedure kind rows locals =>
    refine ⟨_, rfl, ?_⟩
    simp only [Routine.signature, kind, RoutineSignature.outputTypes]
    exact procedure_outputs_fit rows locals empty state.world state.shared fit.declared
  | @function originalValue kind returned =>
    obtain ⟨_, _, original, checked, _⟩ := RoutineReturn.source_checks (input := originalValue) (resultType := mark h) block.readers.readers block.started block.bounded
      block.compatible block.path block.arrays block.readers.body returned.original.returned
    have allowed : (callerAt (bodyContext h s)).Allows ((bodyContext h s).flow scan.scan.facts)
        (state.state (layout file.prefixBytes.length h.signature.info (bodyContext h s))) :=
      ⟨trivial, fit.strings, state.effects.contains .reject, fit.allowed⟩
    obtain ⟨v, ran, fits⟩ := NativeInput.checked_execution original checked
      (env.functions.bodies_declarations ref state.shared.globals)
      (fun _ _ found _ => (Prefix.ready prefixValid).sound fit.globals found _) allowed
    refine ⟨[v], ?_, ?_⟩
    · simp only [resultValues, ran]
      rfl
    · simp only [Routine.signature, kind, RoutineSignature.outputTypes, ArgumentsFit]
      exact ⟨fits, trivial⟩

/-- Original body and, where present, return obligations are discharged at
admission, including for ordinary routines which no invocation reaches. -/
theorem TerminalAt.checked {file h s static env scan code arm value}
    (source : TerminalAt file h s static env scan code arm value)
    (block : BlockAt file h s static env scan code) :
    match value with
    | none => ∃ checks, code.check (bodyContext h s) (layout file.prefixBytes.length h.signature.info (bodyContext h s)) static
        ((bodyContext h s).flow (input h s).scan.facts) = some ⟨(bodyContext h s).flow scan.scan.facts, checks⟩ ∧ discharged checks = true
    | some v => ∃ checks, (Mixed.Ordinary.Tail.mk code v).check (bodyContext h s)
        (layout file.prefixBytes.length h.signature.info (bodyContext h s)) static ((bodyContext h s).flow (input h s).scan.facts)
        (RoutineReturn.domain (mark h)) = some checks ∧ discharged checks = true := by
  cases source with
  | procedure => exact block.source.checked block.readers
  | function _ returned => exact returned.original.checked block.readers block.arrays

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
