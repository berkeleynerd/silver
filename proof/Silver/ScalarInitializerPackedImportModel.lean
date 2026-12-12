module

public import Silver.ScalarInitializerPackedContext
public import Silver.ComposeModel

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Predicate Occurrence Occurrence.Mixed ExpressionFunctions
open ApplicationPackageDeclarations ApplicationPackageBodies

namespace PackedModel

/-- Native auxiliary calls used when assembling the package completion. The
completion selects its own object, formal-input, ranked statement and result
readers. The declaration prefix selects the signature and routine frame. -/
def completion (static : BooleanElaboration.Native.Reader) : CompletionCalls where
  validState := ApplicationPackageFrames.stateValid
  takeToken := tokenAfter
  skipAt := Compose.skipAt
  nameAfter := Compose.nameAfter
  validName text := PackageBindings.validName (ApplicationPackageNames.metadataText text)
  sameName text := PackageBindings.sameName (ApplicationPackageNames.metadataText text)
  signatureAt := readSignature
  routineFrame := ApplicationPackageRoutineFrame.routineFrame ApplicationPackageBodies.routineFrameReaders
  objectAt := fun text frame info localObject => objectStep (modelObjectCalls static) text frame info localObject
  contextFor := Predicate.contextFor
  bodyFor := Predicate.bodyFor
  initialFlow := fun c => ActiveFlow.initial c.scalarNames (Predicate.initialFacts (c.hasArguments || c.procedureEffects))
  stateReads := ApplicationPackageEffects.stateReads ApplicationPackageEffects.modelCalls
  actualAfter := Predicate.actualAfter
  appendFormal := ApplicationPackageDeclarations.appendFormal
  applicationTail := fun text ctx input _ stop required catalog procedures =>
    {input with scan := if required then Predicate.readBody text ctx input.scan stop catalog procedures
      else Predicate.bodyTail text ctx input.scan stop catalog procedures}
  functionReturnAfter := Compose.functionReturnAfter

def ordinary (static : BooleanElaboration.Native.Reader) : PackageNative.OrdinaryCalls where
  primitives := completion static
  object := fun _ _ _ _ _ => ⟨invalidObject, PackageBindings.emptyStateSet, Nat.zero_le _⟩
  input := fun _ _ _ _ _ _ _ _ => NativeInput.invalid
  tail := fun _ _ before _ _ _ _ => before
  returned := fun _ _ _ _ _ => NativeInput.invalid

def main : ApplicationPackageMain.Calls where
  importedPackage := ApplicationPackageMain.IdentityLibraries.modelImported
  samePackageSpelling := ApplicationPackageMain.IdentityLibraries.modelSpelling
  readContext text first packageFirst packageAfter := Names.readContext text first packageFirst packageAfter
  takeToken := tokenAfter
  sparkPragmaAfter := ApplicationPackageNames.sparkPragmaAfter
  importedFrame := ApplicationPackageFrames.importedFrame
  argumentAt := Compose.argumentAt
  readDeclarations := Compose.declarationsAt
  contextOf := Predicate.contextOf
  bodyOf := Predicate.bodyOf
  applicationTail := fun text ctx input _ stop required catalog procedures =>
    {input with scan := if required then Predicate.readBody text ctx input.scan stop catalog procedures
      else Predicate.bodyTail text ctx input.scan stop catalog procedures}
  skipAt := Compose.skipAt
  completed := Predicate.completed

def outer : OuterReaders where
  chargeCalls := Compose.Expressions.modelCalls
  chargeDomain := .basic
  chargeEquations := (Compose.Expressions.model_definitions Compose.Expressions.model_ranges).toHelperEquations.toRawHelperEquations
  outputCalls := Output.Expressions.modelCalls
  output := Output.Expressions.modelPrimitives
  outputSource := Output.Expressions.model_interpreted.primitive

def base (static : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage) : Imports :=
  ⟨cells, ordinary static, main, outer.output.allowed, ApplicationAdmission.chargeUnit⟩

/-- All four callbacks in an ordinary package completion are the current
original readers specialized to this file. The prelude and statement reader
share precisely the declared catalogues and initializer storage. -/
theorem ordinary_readers (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (static : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage) :
    let calls := ControlNative.PackageBody.ordinaryCalls file length static cells (ordinary static)
    calls.object = (fun _ => PackagePhysical.nativeObject file length static cells) ∧
    calls.input = ControlNative.PackageBody.outputInput file ∧
    calls.tail = ControlNative.PackageBody.tail file ∧
    calls.returned = ClosedPhysical.returned file := ⟨rfl, rfl, rfl, rfl⟩

end PackedModel

/-- The package-unit and Main operate on one compiler library. Every outer
callee, including the indexed source, uses its own original implementation. -/
structure SourceLibraries where
  readers : PackedReaders
  outer : OuterReaders
  units : ApplicationUnits.Native.Calls
  unitSource : ApplicationUnits.InterpretedSource units
  cells : ArrayBindings.InitializerCells.Storage

namespace SourceLibraries

noncomputable def base (lib : SourceLibraries) : Imports := PackedModel.base lib.readers.static.condition lib.cells

noncomputable def context (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : ApplicationPackageSourceBridge.WrapperStorage) : CurrentTools.Context :=
  lib.readers.context lib.outer lib.base ambient storage

def model (r : PackedReaders) (cells : ArrayBindings.InitializerCells.Storage) : SourceLibraries :=
  ⟨r, PackedModel.outer, ApplicationUnits.modelCalls, ApplicationUnits.model_interpreted, cells⟩

theorem tool_model (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : ApplicationPackageSourceBridge.WrapperStorage) :
    CurrentTools.ToolContract (lib.context ambient storage) (CurrentTools.modelTools (lib.context ambient storage)) :=
  CurrentTools.model_tool_contract _

end SourceLibraries
end Silver.ScalarFunctions.Initializers.MainPhysical.Application

end
