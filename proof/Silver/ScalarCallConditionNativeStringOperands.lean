module

public import Silver.ScalarCallConditionNativeTextReading
public import Silver.ScalarOutputNativeReading
public import Silver.ScalarInitializerStringScan

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Compose Initializers Predicate NativeText ScalarReadEffects
open OutputStatement (LeafFields TextTree)

private def named (pieces : List Piece) := pieces.any (fun item => item.value.nonliteralSeen)
private def operands (pieces : List Piece) := (pieces.map (fun item => item.value.operands)).sum

private theorem tree_fields {text : Source} {ctx : ParseContext} {g : Grammar text IntegerOperand}
    {kind p v pieces} (source : TextTree ctx g LeafFields kind p v pieces) :
    named pieces = v.value.term.term.nonliteral ∧ operands pieces = textOperandCount v.value.term.term := by
  induction source with
  | atom piece _ _ _ _ leaf =>
    simpa [named, operands] using And.intro leaf.named leaf.operands
  | group _ _ _ ih | first _ ih => exact ih
  | append _ _ _ first last =>
    change named (_ ++ _) = (_ || _) ∧ operands (_ ++ _) = _ + _
    simp only [named, operands] at first last
    simp only [named, operands, List.any_append, List.map_append, List.sum_append, first.1, first.2, last.1, last.2, and_self]

private theorem scan_fields {e before pieces after} (walk : StringReader.Steps e before pieces after)
    (limit : before.operands ≤ maxExpressionOperands) :
    after.named = (before.named || named pieces) ∧ after.operands = before.operands + operands pieces ∧
      after.operands ≤ maxExpressionOperands := by
  induction walk with
  | nil => simpa [named, operands] using limit
  | @cons before piece rest out allowed _ ih =>
    have room : piece.value.operands ≤ maxExpressionOperands - before.operands :=
      Nat.le_of_not_gt (fun h => allowed (Or.inr (Or.inl h)))
    have within : (before.append e piece.value.toValueResult).operands ≤ maxExpressionOperands := by
      change before.operands + piece.value.operands ≤ _
      omega
    obtain ⟨flag, count, bound⟩ := ih within
    change out.named = ((before.named || piece.value.nonliteralSeen) || named rest) at flag
    change out.operands = (before.operands + piece.value.operands) + operands rest at count
    exact ⟨flag.trans (Bool.or_assoc ..), count.trans (Nat.add_assoc ..), bound⟩

/-- A positive Expression_At scan recovers the original source operand,
its cumulative native budget, nonliteral flag, four length fields and full
read effects, including the current watch and nested call arguments. -/
theorem positive_string_fields {file : OriginalFile} (origin : ReadEffects.Context) (g : Grammar file.prefixBytes IntegerOperand)
    (bodies : Bodies) (flow : Flow) {p : Nat} (names : NamesBoundsValid origin.names.names)
    (source : g.Original (callerAt origin.names) ExpressionActual.integer) (start : file.first ≤ p)
    (bound : p ≤ file.prefixBytes.length + 1) :
    let read := fun i => ValueAtom.read file.prefixBytes origin.names i (fun q => integerResult origin bodies flow (g.read q))
    let native := expression file.prefixBytes origin.names.elaborating read p
    native.after ≠ 0 → ∃ v, TextOperandAt origin.names g .string bodies flow p v (summaryOf native.toExpressionResult) ∧
      native.after = v.after ∧ native.namedSeen = v.value.term.term.nonliteral ∧ native.reads = OutputStatement.textReads origin v := by
  intro read native positive
  obtain ⟨v, pieces, trace, parts, observed, cursor, stop⟩ :=
    OutputStatement.native_parts_with_fields origin g bodies flow p names source start bound positive
  obtain ⟨value, inferred, accumulated⟩ := parts.accumulated ⟨{}, noReads⟩
  have result := trace.accumulated.trans accumulated
  have summary := congrArg Accumulated.summary result
  have mask := congrArg Accumulated.reads result
  change summaryOf native.toExpressionResult = ({} : LengthSummary).add value at summary
  rw [LengthSummary.zero_add] at summary
  change native.reads = unionReads noReads (OutputStatement.textReads origin v) at mask
  have canonical : (OutputStatement.textReads origin v).Canonical := unionReads_canonical _ _
  rw [unionReads_empty_left _ canonical] at mask
  obtain ⟨out, steps, ends⟩ := StringReader.trace_fields trace
  obtain ⟨flag, count, limit⟩ := scan_fields steps (Nat.zero_le _)
  have sourceFields := tree_fields observed
  change out.operands = 0 + operands pieces at count
  change out.named = (false || named pieces) at flag
  have room : textOperandCount v.value.term.term ≤ maxExpressionOperands := by
    rw [← sourceFields.2, ← Nat.zero_add (operands pieces), ← count]
    exact limit
  have sameName : out.named = native.namedSeen := congrArg ExpressionResult.namedSeen ends
  exact ⟨v, ⟨parts.original bound stop, room, summary ▸ inferred⟩, cursor, sameName.symm.trans (flag.trans sourceFields.1), mask⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
