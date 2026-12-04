module

public import Silver.ProcedureDeclarationHighSourceParts.BodySpec
public import Silver.ProcedureDeclarationHighSourceParts.BodyImpl
public import Silver.ProcedureDeclarationHighSourceParts.OuterSpec
public import Silver.ProcedureDeclarationHighSourceParts.OuterImpl
public import Silver.ProcedureDeclarationHighSourceParts.Body
public import Silver.ProcedureDeclarationHighSourceParts.Outer

@[expose] public section

namespace Silver.ProcedureDeclarationHighSourceCandidate
open Silver.Compose.ProcedureDeclarationNative

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Each independently checked fragment uses the same reviewed native tokens.
The authoritative adapter joins this candidate to the source certificate. -/
theorem checked : HighSourceChecks.CurrentChecked Output.SourceShape.outputImplementation where
  body := ⟨Parts.header_0, Parts.header_1, Parts.ordinary_0⟩
  declaration := ⟨Parts.header_2, Parts.header_3, Parts.ordinary_1⟩
  declarationScoped := HighSourceChecks.checked_trees.2.2.1
  declarationWellFormed := HighSourceChecks.checked_trees.2.2.2
  metadataAppend := Parts.metadata_append_header

end Silver.ProcedureDeclarationHighSourceCandidate
