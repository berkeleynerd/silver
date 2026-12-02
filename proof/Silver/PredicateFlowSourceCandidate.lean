module

public import Silver.BooleanBindingsSourceCandidate
public import Silver.PredicateXorSourceBridge
public import Silver.PredicateCountedBoundSource
public import Silver.PredicateCountedBoundSourcePart
public import Silver.PredicateFlowReaders
public import Silver.ScalarFlowWrapperSourceParts
public import Silver.PredicateCharacterSourceCandidate
public import Silver.PredicateFlowExpectedTokens
meta import Silver.CertificateWitness
import all Init.Data.Repr

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Silver.Predicate.SourceChecks.FlowSourceCandidate
open Silver.SourceBridge Native

/-! Exact Boolean binding, xor, counted-bound and flow source checks.
The final source bridge transports the reviewed shape to authoritative tokens. -/

/-- The source requirements assigned to this independent proof leaf. -/
structure Checked : Prop where
  booleanBindings : BooleanBindings.SourceChecks.Checked SourceShape.bodyTokens
  xorScanner : XorSourceBridge.Checked SourceShape.bodyTokens
  counted_bound : ScalarFunctions.Occurrence.Mixed.ControlNative.Counted.Checked SourceShape.bodyTokens
  counted_noInline : CountedBoundNative.noInline SourceShape.bodyTokens = true
  flow : FlowSourceBridge.Checked SourceShape.bodyTokens
  readers : ScalarFunctions.Occurrence.Mixed.ConditionNative.FlowWrappers.Checked SourceShape.bodyTokens

private theorem boolean_bindings_checked : BooleanBindings.SourceChecks.Checked SourceShape.bodyTokens := by
  exact BooleanBindings.SourceCandidate.checked

private theorem xor_scanner_checked : XorSourceBridge.Checked SourceShape.bodyTokens := by
  constructor
  · exact CharacterSourceCandidate.xor_body
  all_goals decide +kernel

/-- The current wrapper is the direct catalogue/watch-aware mutable-element
reader. The older gated-wrapper interpretation remains a conditional model. -/
private theorem counted_bound_checked :
    ScalarFunctions.Occurrence.Mixed.ControlNative.Counted.Checked SourceShape.bodyTokens where
  declaration := Eq.trans (by decide +kernel) counted_bound_part.declaration
  implementation := Eq.trans (by decide +kernel) counted_bound_part.implementation
  body := Eq.trans (by decide +kernel) counted_bound_part.body

private theorem native_flow_checked : FlowSourceBridge.Checked SourceShape.bodyTokens := by
  constructor
  · decide +kernel
  · unfold FlowSourceBridge.joinedHeader
    rw [FlowExpectedTokens.joinedSuffix]
    kernel_exact (Eq.refl (some (Silver.SourceBridge.expectedTokens "(Left, Right : Scalar_Flow) return Scalar_Flow with Ghost => Static, Global => null, Pre => Left.Count = Right.Count, Post => Joined'Result.Count =" ++   FlowSourceBridge.joinedCount.render ++ Silver.SourceBridge.expectedTokens "and then Joined'Result.Path =" ++ FlowSourceBridge.joinedPath.render ++   Silver.SourceBridge.expectedTokens "and then (for all Index in Joined'Result.Values'Range => Joined'Result.Values (Index) =" ++   FlowSourceBridge.joinedValue.render ++   ["and", "then", "(", "if", "scalars", ".", "is_empty", "(", "left", ".", "values", "(", "index", ")", ")", "then", "(", "if", "scalars", ".", "is_empty", "(", "right", ".", "values", "(", "index", ")", ")", "then", "scalars", ".", "is_empty", "(", "joined", "'", "result", ".", "values", "(", "index", ")", ")", "else", "joined", "'", "result", ".", "values", "(", "index", ")", "=", "right", ".", "values", "(", "index", ")", ")", "elsif", "scalars", ".", "is_empty", "(", "right", ".", "values", "(", "index", ")", ")", "then", "joined", "'", "result", ".", "values", "(", "index", ")", "=", "left", ".", "values", "(", "index", ")", "else", "not", "scalars", ".", "is_empty", "(", "joined", "'", "result", ".", "values", "(", "index", ")", ")", "and", "then", "joined", "'", "result", ".", "values", "(", "index", ")", ".", "lower", "=", "scalars", ".", "value", "'", "min", "(", "left", ".", "values", "(", "index", ")", ".", "lower", ",", "right", ".", "values", "(", "index", ")", ".", "lower", ")", "and", "then", "joined", "'", "result", ".", "values", "(", "index", ")", ".", "upper", "=", "scalars", ".", "value", "'", "max", "(", "left", ".", "values", "(", "index", ")", ".", "upper", ",", "right", ".", "values", "(", "index", ")", ".", "upper", ")", ")", "and", "then", "(", "if", "not", "scalars", ".", "is_empty", "(", "left", ".", "values", "(", "index", ")", ")", "and", "then", "left", ".", "values", "(", "index", ")", "=", "right", ".", "values", "(", "index", ")", "then", "joined", "'", "result", ".", "values", "(", "index", ")", "=", "left", ".", "values", "(", "index", ")", ")"] ++ [")"])))
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem reader_integer_type_word :
    Source.declaration "integer_type_word" SourceShape.bodyTokens =
      some (FlowReaders.expectedTokens "constant String := \"integer\"") := by
  decide +kernel

private theorem native_readers_checked :
    ScalarFunctions.Occurrence.Mixed.ConditionNative.FlowWrappers.Checked SourceShape.bodyTokens where
  integerTypeWord := reader_integer_type_word
  scalarDeclaration := Eq.trans (by decide +kernel)
    ScalarFunctions.Occurrence.Mixed.ConditionNative.FlowWrappers.part_checked.scalarDeclaration
  scalarImplementation := Eq.trans (by decide +kernel)
    ScalarFunctions.Occurrence.Mixed.ConditionNative.FlowWrappers.part_checked.scalarImplementation
  scalarBody := Eq.trans (by decide +kernel)
    ScalarFunctions.Occurrence.Mixed.ConditionNative.FlowWrappers.part_checked.scalarBody
  stringDeclaration := Eq.trans (by decide +kernel)
    ScalarFunctions.Occurrence.Mixed.ConditionNative.FlowWrappers.part_checked.stringDeclaration
  stringImplementation := Eq.trans (by decide +kernel)
    ScalarFunctions.Occurrence.Mixed.ConditionNative.FlowWrappers.part_checked.stringImplementation
  stringBody := Eq.trans (by decide +kernel)
    ScalarFunctions.Occurrence.Mixed.ConditionNative.FlowWrappers.part_checked.stringBody

/-- Assemble the independently checked private source proofs. -/
theorem checked : Checked where
  booleanBindings := boolean_bindings_checked
  xorScanner := xor_scanner_checked
  counted_bound := counted_bound_checked
  counted_noInline := by decide +kernel
  flow := native_flow_checked
  readers := native_readers_checked

end Silver.Predicate.SourceChecks.FlowSourceCandidate
