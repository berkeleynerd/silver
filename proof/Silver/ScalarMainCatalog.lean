module

public import Silver.ScalarCallableVisibility

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence

/-- The full Main_Catalog record. The original default library is empty;
its role and formal-name vector are retained alongside local declarations. -/
def mainCatalog (frame : Compose.ParserState) (info : PackageBindings.Metadata) : Visibility.Catalog :=
  ⟨.main, frame.functions, info, frame.subtypeNames, [], true⟩

end Silver.ScalarFunctions.Occurrence
