module

public import Silver.ScalarInitializerMainDispatch
public import Silver.ScalarWorkerDispatchSource
public import Silver.ScalarWorkerSingleAdapterSource
public import Silver.ScalarWorkerOrdinaryLoopSource
public import Silver.ScalarWorkerOrdinaryTailSource
public import Silver.ScalarWorkerApplicationStatementSource
public import Silver.ScalarWorkerApplicationTailSource

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerSource
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative.Reached
open ApplicationPackages ApplicationPackageBodies ApplicationNative WorkerScanner ControlNative

/-- Source gates for the trees used by the concrete ordinary and packed
scanners. The accompanying interpretation below uses the identical workers,
contexts, catalogues, state records and rejecting branches. -/
structure Sources (tokens : List String) : Prop where
  dispatch : MainDispatch.Checked tokens
  assignments : AssignmentSources tokens
  basic : Basic.Checked tokens
  ordinary : Ordinary.Checked tokens
  loopBody : Ordinary.LoopSource.Checked tokens
  ordinaryTail : OrdinaryTailSource.Checked tokens
  applicationStatement : ControlNative.Application.StatementSource.Checked tokens
  applicationTail : ApplicationTail.Checked tokens
  singleAdapter : Single.Checked tokens

/-- Constructed correspondence for the exact worker family selected at the
public endpoints. Native legality is used only at the reached tail invocations;
acceptance of the whole program is not a premise of a scanner equality. -/
structure Interpreted (tokens : List String) (lib : PhysicalLibrary) : Prop where
  sources : Sources tokens
  assignments : AssignmentInterpretation tokens lib.toPhysicalWorkers
  basic : BasicInterpretation tokens lib.toPhysicalWorkers
  ordinary : OrdinaryInterpretation tokens lib.toPhysicalWorkers
  singleAdapter : SingleAdapterInterpretation tokens lib.toPhysicalWorkers
  applicationBasic :
    Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "application_basic" tokens =
      some Basic.applicationBodyTokens ∧
    ∀ {file} (p : Ordinary.OriginalBody file) scope input,
      (ControlNative.Application.StatementSource.physical lib.toPhysicalWorkers p).basic scope input =
        Basic.ApplicationAction.basic.run
          (fun text ctx scan catalog procedures allow =>
            basicRead lib.toPhysicalWorkers
              (p.site ⟨text, ctx, catalog, procedures⟩ {scan with allowProcedureCalls := allow}))
          scope.text scope.ctx input scope.catalog scope.procedures
  loopBody : ∀ {file} (p : Ordinary.OriginalBody file) run scope before,
    OrdinaryScan.transition lib.toPhysicalWorkers p run .loopBody scope before =
      Loop.Program.body.execute .ordinary (p.loopSite scope before)
        (Loop.Program.boundWorker lib.toPhysicalWorkers (p.native scope) (p.loopSite scope before))
        (Ordinary.loopChildren run scope)
  ordinaryTail : ∀ {file} (p : Ordinary.OriginalBody file)
    (_lengths : Ordinary.PhysicalLengths p) scope before stop
    (_entry : Ordinary.PhysicalEntry lib.toPhysicalWorkers p scope before) saved,
    OrdinaryTailSource.read lib.toPhysicalWorkers p scope before stop saved =
      some (OrdinaryScan.read lib.toPhysicalWorkers p ⟨.tail stop, scope, before⟩)
  applicationStatement : ∀ {file} (p : Ordinary.OriginalBody file) sub scope before,
    ApplicationScanReader.transition lib.toPhysicalWorkers p sub ⟨.statement, scope, before⟩ =
      ControlNative.Application.StatementSource.execute
        ControlNative.Application.StatementSource.dispatch
        (ControlNative.Application.StatementSource.physical lib.toPhysicalWorkers p)
        p (ControlNative.Application.tailOf sub) scope before
  applicationTail : ∀ {file} (p : Ordinary.OriginalBody file)
    (_lengths : Ordinary.PhysicalLengths p) scope before stop required
    (_entry : ControlNative.Application.PhysicalEntry lib.toPhysicalWorkers p scope before)
    (procedures : Statements.Procedures) (locals : Locals),
    let frame := ControlNative.Application.tailFrame scope
    ApplicationTail.body.eval
        (ApplicationTail.functions scope.catalog
          (ControlNative.Application.StatementSource.tailStatement lib.toPhysicalWorkers p scope before stop required)
          ControlNative.Application.validBody)
        procedures (frame.fuel before) (frame.enter locals before stop required) =
      some (ApplicationScanReader.read lib.toPhysicalWorkers p ⟨.tail stop required, scope, before⟩)

/-- Every equation is proved from the checked canonical source tree and the
existing native library contracts. No whole-scanner agreement is assumed. -/
theorem Sources.interpreted {tokens} (sources : Sources tokens) (lib : PhysicalLibrary) :
    Interpreted tokens lib where
  sources := sources
  assignments := sources.assignments.interpreted lib.toPhysicalWorkers
  basic := basic_interpreted sources.basic lib.toPhysicalWorkers
  ordinary := ordinary_interpreted sources.ordinary lib.toPhysicalWorkers
  singleAdapter := single_adapter_interpreted sources.singleAdapter lib.toPhysicalWorkers
  applicationBasic := ⟨sources.basic.application_body, fun _ _ _ => rfl⟩
  loopBody := fun p run scope before =>
    Ordinary.LoopSource.worker_transition lib.toPhysicalWorkers p run scope before
  ordinaryTail := fun p lengths scope before stop entry saved =>
    OrdinaryTailSource.read_equal lib p lengths scope before stop entry saved
  applicationStatement := fun p sub scope before =>
    ControlNative.Application.StatementSource.worker_transition lib.toPhysicalWorkers p sub scope before
  applicationTail := fun p lengths scope before stop required entry procedures locals =>
    ControlNative.Application.StatementSource.tail_execution lib p lengths scope before stop required entry procedures locals

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerSource

end
