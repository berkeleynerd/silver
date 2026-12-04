module

public import Silver.ScalarInitializerArrayWorkers

@[expose] public section

namespace Silver.Compose.BooleanArraySource
open SourceBridge ScalarFunctions.Initializers

structure Checked (tokens : List String) : Prop where
  initializer : NativeArrayReads.Checked tokens
  body : expressionDeclaration "boolean_array_values_model" tokens =
    some (NativeArrayModels.Kind.boolean.bodyTokens, [])
  modelSpec : functionHeader "boolean_array_values_model" ";" tokens = some NativeArrayModels.Kind.boolean.modelContract
  modelImpl : functionHeader "boolean_array_values_model" "is" tokens = some NativeArrayModels.Kind.boolean.signature
  executableSpec : functionHeader "boolean_array_values_at" ";" tokens = some NativeArrayModels.Kind.boolean.executableContract
  executableImpl : functionHeader "boolean_array_values_at" "is" tokens = some NativeArrayModels.Kind.boolean.signature

end Silver.Compose.BooleanArraySource
