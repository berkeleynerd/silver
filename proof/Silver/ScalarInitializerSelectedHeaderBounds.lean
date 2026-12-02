module

public import Silver.ScalarInitializerMainHeaderSites
public import Silver.ScalarInitializerSingleSelectedExecution
public import Silver.ScalarInitializerPackedSelectedExecution

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Occurrence Packages

/-- Original-source header bounds for the fixed single-file reading selected
by Compile, including every subsequent process invocation. -/
theorem Single.Reading.headerBounds {text : Source} {form : Predicate.Form} (main : Single.Reading text form) :
    HeaderBoundsAt (.single text) [] .empty {} (MainWalk.singleStart (singleHeader text form.hasArguments) 1)
      main.option main.final main.rows :=
  main.declarations.headerSiteBounds True.intro ⟨List.Pairwise.nil, fun _ absent => by cases absent⟩ (main.initialFit []) rfl

/-- Packed Main starts with the imported scalar stores. Its text slots are
unallocated before the header, including when the package has public objects. -/
theorem PackedReading.headerBounds {other sources exports info prior library}
    (main : PackedReading other sources exports info prior library)
    (valid : sources.Valid) (schema : info.stateSchema.Valid) :
    HeaderBoundsAt (.packed sources .mainBody) info.stateSchema .empty {} (packedHeaderCursor other sources exports info prior)
      main.option main.final main.rows :=
  main.declarations.headerSiteBounds valid schema (main.initialFit []) rfl

end Silver.ScalarFunctions.Initializers.MainPhysical
