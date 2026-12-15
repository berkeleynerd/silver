module

public import Silver.ProtectedEnvironmentOutputs
public import Silver.ProtectedOrdinaryLibrary

@[expose] public section

namespace Silver.Packages.ProtectedObjects.EnvironmentTrace
open Compose Predicate PackageBindings ApplicationPackageBodies ApplicationPackageInitializers
open ApplicationPackageFrameLayout ApplicationPackageFormalStorage ApplicationPackageDeclarations
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open Initializers

/-- Full execution of the very installation selected at this ordinal. An
ordinary wrapper starts with its own local frame, executes each getter
initializer before the body and returns the actual outputs and effects. -/
def WrapperOrder (i : OrdinaryRuntime.Installation) (file : OriginalFile) (decl : OrdinaryCalls)
    (h : PackageHeader) (seeds : List ConstantSeed) (env : Statements.Environment)
    (schema : StateSchema) (graph : Metadata) (id : Nat) (world : ScalarProcedures.World)
    (before : ScalarFunctions.Frame) (args : List Value) (observed : Observation) (events : List Visit) : Prop :=
  let s := begun decl file.prefixBytes i.locals
  let first := invocationFrame before (routineInputs h.signature.info h.item) args (seeds.map ConstantSeed.initializer)
  let ctx := bodyContext h i.ready
  ∃ stores start finish rows evaluated front back,
    executeDeclarations (packageInputs before) (freshStores first.locals) i.code.init.declarations = some stores ∧
    i.code.init.outputs = rows.map OrdinaryOutputs.Row.original ∧
    OrdinaryOutputs.OutputsAt file h.signature.info h.catalog (env.functions.bodies (initialState schema))
      (formalIndices h.item) s rows evaluated ∧
    OutputOrder file s.frame env.functions (layout file.prefixBytes.length h.signature.info (context s))
      before rows (PackagePhysical.runtime before stores) start front ∧
    Order file h.catalog env (layout file.prefixBytes.length h.signature.info ctx) schema graph (.routine id)
      i.code.statements ctx (invocationState h world start) finish back ∧
    resultValues file h i.ready env.functions finish i.code.result = some observed.returned.outputs ∧
    observed.store = finish.shared.globals ∧ observed.returned.events = finish.effects ∧ events = front ++ back

/-- Invert the adapter's successful call and re-use the source proof of
entry. Interpreter determinism identifies both the start and the result,
so the ordered occurrences cannot come from a second invocation. -/
theorem wrapper_order {i workers file calls decl globals info specText specResult seeds env out}
    (original : OrdinaryRuntime.Installation.Original i workers file calls decl globals info specText specResult seeds env out)
    (typed : (packageHeader file.prefixBytes globals info).signature.info.Typed)
    (valid : info.stateSchema.Valid) (prior : PrefixFacts info env.functions env.library)
    (callable : ProcedureCall.Callable env info.stateSchema)
    {graph : Metadata} {world : ScalarProcedures.World} {before args} {observed : Observation}
    (permitted : world.Fits) (fits : info.stateSchema.Fits before)
    (inputs : ArgumentsFit (i.body file decl (packageHeader file.prefixBytes globals info) seeds env out).signature.inputTypes args)
    (ran : (i.body file decl (packageHeader file.prefixBytes globals info) seeds env out).run world before args =
      some (observed.store, observed.returned))
    (edges : (∀ output ∈ i.code.init.outputs, Locking.ExpressionEdges graph (.routine out.info.completed) output.input.value) ∧
      Locking.BlockEdges graph (.routine out.info.completed) i.code.statements) :
    let h := packageHeader file.prefixBytes globals info
    ∃ events, WrapperOrder i file decl h seeds env info.stateSchema graph out.info.completed world before args observed events ∧
      ∀ visit ∈ events, Reached env.functions env.library info.stateSchema h.signature.info.protectedRoutineCount
        graph (.routine out.info.completed) visit := by
  let h := packageHeader file.prefixBytes globals info
  let s := begun decl file.prefixBytes i.locals
  have source := original.source
  dsimp only at source
  obtain ⟨start, entered, startFits⟩ := source.start before fits args inputs
  have bodyFits := OrdinarySource.invocationState_fits (h := h) startFits source.names permitted
  obtain ⟨finish, back, body, _⟩ := traversal source.original.source source.original.readers prior.valid callable
    source.original.calls valid source.layoutValid bodyFits source.original.binders edges.2
  obtain ⟨_, _, values, entry, executed, result, store, returned⟩ :=
    OrdinarySource.run_source (code := i.code) (file := file) (h := h) (s := s) (ready := i.ready)
      (seeds := seeds) (env := env) (scan := i.returned)
      (effects := (out.info.routineAt out.info.completed).effects out.info) ran
  cases Option.some.inj (entry.symm.trans entered)
  cases Option.some.inj (executed.symm.trans body.execution)
  obtain ⟨rows, evaluated, outputs, active, _, _⟩ := original.prelude.outputs
  obtain ⟨stores, declarations, assignments⟩ := Option.bind_eq_some_iff.mp entered
  have static := edges.1
  rw [outputs] at assignments static
  obtain ⟨front, written, getters⟩ := output_order (lib := env.library) active typed fits static assignments
  refine ⟨front ++ back, ⟨stores, _, _, rows, evaluated, front, back, declarations, outputs, active,
    written, body, ?_, store, ?_, rfl⟩, ?_⟩
  · rw [returned]
    exact result
  · rw [returned]
  · intro visit member
    exact (List.mem_append.mp member).elim (getters visit) (body.reached visit)

end Silver.Packages.ProtectedObjects.EnvironmentTrace
