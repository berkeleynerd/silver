module

public import Silver.ScalarCallPhysicalSource
public import Silver.ScalarInitializerPackedImportModel

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached
open BooleanElaboration.Native.SourceImports
open ScalarExpression.Native.OutputReader

/-- Supply the source-checked physical workers on the extra static default
frame used by the original specification. This frame keeps explicit scalar
names independent from the empty execution context. -/
def PackedReaders.ofSource {tokens : List String} {workers : PhysicalWorkers} (source : PhysicalSource.Sources tokens)
    (exec : PhysicalSource.Execution tokens workers) (contracts : PhysicalSource.NativeContracts tokens workers) :
    PackedReaders where
  physical := PhysicalSource.library source exec contracts
  defaults text valid names named := by
    have arrays := ArrayBindings.ValidTable.emptyItems (ArrayBindings.valid_empty_types text)
    have cells : ArrayBindings.ValidInitials [] := by simp [ArrayBindings.ValidInitials]
    have frame := FlatReader.default_frame_contracts valid named (first := 0) (after := 0)
      (Or.inl ⟨rfl, rfl⟩) arrays cells true
    exact ⟨fun mode => exec.integer_bodies source (mode := mode) frame,
      fun mode => (contracts.integer source.integerContracts _ _ _ mode frame).returns
        (contracts.loops source.integerLoops _ _ _ mode frame),
      fun mode => contracts.loops source.integerLoops _ _ _ mode frame⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
