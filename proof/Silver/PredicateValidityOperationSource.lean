module

public import Silver.ComposeParserStateSourcePart
public import Silver.NamesOperationSourceChecks
public import Silver.ProcedureContextOperationsCandidate

@[expose] public section

namespace Silver.Predicate.OperationLookup

open Compose.SourceBridge.ContextSourceParts

/-- The validity branch selects the original Names operation with both masks
and the caller's package context. Its spelling comes from the same library. -/
structure ValiditySource (tokens : List String) : Prop where
  namesPackage : tokens.take namesRenamingPrefix.length = namesRenamingPrefix
  resolver : Checked tokens
  names : Names.OperationSourceChecks.CheckedOperation
  spelling : ∀ (calls : Names.Calls), Names.InterpretedSource calls →
    calls.operationName .validity = "input_is_valid"
  resolved : ∀ (calls : Names.Calls), Names.InterpretedSource calls →
    ∀ (text : Source), Names.ValidText text → ∀ (ctx : ParseContext) (position : Nat)
      (mask : PackageBindings.NameSpan), position ≤ text.length + 1 →
      Names.ValidContext text ctx.contextFirst ctx.packageFirst ctx.packageAfter →
      let hidden := localHides ctx text position mask
      calls.operationAfter text position .validity (hidden || ctx.subtypeHiding.get .validity)
        ctx.contextFirst ctx.packageFirst ctx.packageAfter (hidden || ctx.argumentsHidden) =
        ctx.callAfter text position .validity mask

theorem reviewed_validity : ValiditySource Output.SourceShape.outputImplementation where
  namesPackage := subtype_visibility.namesPackage
  resolver := checked_candidate
  names := Names.OperationSourceChecks.checked_operation
  spelling calls source := Names.interpreted_name calls source .validity
  resolved calls source text valid ctx position mask bound contextValid :=
    Names.interpreted_operation calls source text valid position .validity
      (localHides ctx text position mask || ctx.subtypeHiding.get .validity)
      ctx.contextFirst ctx.packageFirst ctx.packageAfter bound contextValid
      (localHides ctx text position mask || ctx.argumentsHidden)

end Silver.Predicate.OperationLookup
