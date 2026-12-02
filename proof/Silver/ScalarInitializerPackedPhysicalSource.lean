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

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
