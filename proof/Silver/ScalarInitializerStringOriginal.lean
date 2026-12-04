module

public import Silver.ScalarInitializerStringTree
public import Silver.ScalarInitializerSourceTextBounds

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.StringReader
open Occurrence Occurrence.Mixed NativeText Compose Predicate OutputStatement ScalarReadEffects

/-- The original elaborating Expression_At uses the reached Integer reader
for each source occurrence inside Image or a slice. -/
def read {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) (p : Nat) : Result :=
  expression text true (fun i => ValueAtom.read text origin.names i (integer origin g bodies flow)) p

theorem Geometry.fields_result (shape : Geometry) (n after : Nat) (named : Bool) :
    (shape.fields n named).result after = shape.estimate.stringResult after named := by
  cases shape <;> rfl

/-- Successful native String declaration checks recover its original typed
term, all expression fields consumed by Add_Binding, and its complete read
mask. This includes null slices with inverted endpoints and dynamic aliases.
The flat scanner supplies the operand budget and the original grouping. -/
theorem original {file : OriginalFile} (origin : ReadEffects.Context) (g : Grammar file.prefixBytes IntegerOperand)
    (bodies : Bodies) (flow : Flow) (p : Nat) (elaborating : origin.names.elaborating = true)
    (metadata : NamesBoundsValid origin.names.names) (count : origin.names.names.length ≤ maxBindings)
    (originals : g.Original (callerAt origin.names) ExpressionActual.integer)
    (start : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1)
    (fits : Compose.fits (read origin g bodies flow p).toExpressionResult maxSourceLength = true)
    (nonempty : (read origin g bodies flow p).emptyValue = false)
    (size : (read origin g bodies flow p).minimumLength = (read origin g bodies flow p).staticLength) :
    ∃ (v : Mixed.Parsed TextReading) (estimate : TextEstimate),
      (textGrammar origin.names g .string).read p = some v ∧
      v.value.term.term.check (TextNames.ofBindings origin.names.names) (callerAt origin.names)
        (checkAt (expressionActualOps (callerAt origin.names)) v.value.entries bodies) flow = some estimate ∧
      (read origin g bodies flow p).toExpressionResult = estimate.stringResult v.after v.value.term.term.nonliteral ∧
      (read origin g bodies flow p).reads = textReads origin v := by
  let native := read origin g bodies flow p
  let atom := fun i => ValueAtom.read file.prefixBytes origin.names i (integer origin g bodies flow)
  have accepted := of_decide_eq_true fits
  have positive : native.after ≠ 0 := accepted.1
  have room : native.staticLength + native.dynamicCount * maxSourceLength ≤ maxSourceLength :=
    accepted.2.resolve_left (Bool.eq_false_iff.mp nonempty)
  have physical := native_parts (file := file) origin g bodies flow p metadata originals start bounded
  rw [elaborating] at physical
  obtain ⟨v, pieces, trace, tree, ending, stop⟩ := physical positive
  change NativeText.Trace file.prefixBytes true atom ⟨{position := p}, noReads⟩ pieces native at trace
  change native.after = v.after at ending
  have source := tree.original bounded stop
  have coverage := component_checks bodies flow originals start bounded source
  obtain ⟨out, scanned, finished⟩ := trace_fields trace
  let empty : Geometry := .null (.singleton 1) (.singleton 0)
  change Steps true (empty.fields 0 false) pieces out at scanned
  have lengthsEqual : lengths pieces = summaryOf native.toExpressionResult := by
    have sums := scanned.lengths
    change out.length = ({} : LengthSummary).add (lengths pieces) at sums
    rw [LengthSummary.zero_add] at sums
    exact sums.symm.trans (congrArg summaryOf finished)
  have complete : Exact (lengths pieces) := lengthsEqual ▸ And.intro size nonempty
  have boundSize : capacity (lengths pieces) ≤ maxSourceLength := lengthsEqual ▸ room
  obtain ⟨shape, _, _, checked, endFields, _⟩ := tree_checked origin g bodies flow (callerAt origin.names) _ tree
    metadata count bounded coverage trace.selected (exact_leaves complete (parts_ordered tree))
    empty (by change (Integer.Interval.singleton 1).Bounded ∧ (Integer.Interval.singleton 0).Bounded; decide) 0 false (fun _ => rfl) (by simpa [empty, Geometry.capacity] using boundSize) scanned
  change out = shape.fields out.operands (false || v.value.term.term.nonliteral) at endFields
  rw [Bool.false_or] at endFields
  obtain ⟨_, _, accumulated⟩ := tree.accumulated ⟨{}, noReads⟩
  have mask := congrArg NativeText.Accumulated.reads (trace.accumulated.trans accumulated)
  change native.reads = unionReads noReads (textReads origin v) at mask
  have canonical : (textReads origin v).Canonical := unionReads_canonical _ _
  rw [unionReads_empty_left _ canonical] at mask
  refine ⟨v, shape.estimate, ((textGrammar _ _ _).recognizes bounded).mpr source, checked, ?_, mask⟩
  change native.toExpressionResult = _
  calc
    native.toExpressionResult = out.result native.after := finished.symm
    _ = (shape.fields out.operands v.value.term.term.nonliteral).result native.after := congrArg (fun f : Fields => f.result native.after) endFields
    _ = shape.estimate.stringResult v.after v.value.term.term.nonliteral := by rw [Geometry.fields_result, ending]

end Silver.ScalarFunctions.Initializers.StringReader
