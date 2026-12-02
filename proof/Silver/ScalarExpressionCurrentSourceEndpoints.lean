module

public import Silver.ScalarExpressionSourceEndpoints
public import Silver.ScalarCallPhysicalSourceChecks

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.CurrentSource
open Occurrence.Mixed.ConditionNative.Reached

/-- Specialize the shared single/package endpoint to the authoritative
compiler source. Source-independent assembly is checked separately so a
routine composition change need not rebuild the source selectors. -/
abbrev readers := SourceEndpoints.readers PhysicalSource.actualSources
abbrev physical := SourceEndpoints.physical PhysicalSource.actualSources
abbrev selected := SourceEndpoints.selected PhysicalSource.actualSources
abbrev single := SourceEndpoints.single PhysicalSource.actualSources
abbrev libraries := SourceEndpoints.libraries PhysicalSource.actualSources
abbrev packed := SourceEndpoints.packed PhysicalSource.actualSources

end Silver.ScalarFunctions.Initializers.CurrentSource

end
