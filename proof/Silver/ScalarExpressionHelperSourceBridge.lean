module

public import Silver.ScalarArrayAttributeEquations
public import Silver.ScalarExpressionPackageSource

@[expose] public section

/-! The retained scalar package's lexical/name helpers have their own checked
source bundle. This bundle makes no claim about the relocated expression
reader; consumers of that reader require its separate physical-source bridge. -/
namespace Silver.ScalarExpression.HelperSourceBridge

abbrev CheckedSource : Prop :=
  PackageSource.Checked Source.scalarExpressionSpecTokens Source.scalarExpressionBodyTokens

theorem checked_source : CheckedSource := PackageSource.actual_checked

structure InterpretedSource (calls : Native.Calls) : Prop where
  primitives : Native.Primitives calls
  definitions : Native.HelperEquations calls

theorem interpreted_lookup (calls : Native.Calls) (source : InterpretedSource calls)
    (text : Source) (valid : Native.ValidText text) (names : Environment)
    (environment : ValidEnvironment text names) (first after : Nat)
    (firstBound : first ≤ text.length + 1) (afterBound : after ≤ text.length + 1) :
    calls.lookup text names first after = lookup text names first after :=
  Native.interpreted_lookup calls source.primitives source.definitions
    text valid names environment first after firstBound afterBound

theorem interpreted_lookup_qualified (calls : Native.Calls) (source : InterpretedSource calls)
    (text : Source) (valid : Native.ValidText text) (names : Environment)
    (environment : ValidEnvironment text names) (first after : Nat)
    (firstBound : first ≤ text.length + 1) (afterBound : after ≤ text.length + 1)
    (qualifierFirst qualifierAfter : Nat) (query : QualifiedNames.ValidSpan text qualifierFirst qualifierAfter) :
    calls.lookup text names first after qualifierFirst qualifierAfter =
      lookup text names first after qualifierFirst qualifierAfter :=
  Native.interpreted_lookup_qualified calls source.primitives source.definitions
    text valid names environment first after firstBound afterBound qualifierFirst qualifierAfter query

theorem interpreted_readReference (calls : Native.Calls) (source : InterpretedSource calls)
    (text : Source) (valid : Native.ValidText text) (position : Nat) (bound : position ≤ text.length + 1) :
    calls.readReference text position = readReference text position :=
  Native.interpreted_readReference calls source.primitives source.definitions text valid position bound

theorem model_interpreted : InterpretedSource Native.modelCalls :=
  ⟨Native.model_primitives, Native.model_helper_equations⟩

theorem actual_lookup_correspondence : CheckedSource ∧
    ∀ calls, InterpretedSource calls → ∀ text, Native.ValidText text → ∀ names,
      ValidEnvironment text names → ∀ first after, first ≤ text.length + 1 → after ≤ text.length + 1 →
        calls.lookup text names first after = lookup text names first after :=
  ⟨checked_source, interpreted_lookup⟩

/-- The physical shape-query helper returns all five fields. It is separate
from the retained value-only callback used by older model consumers. -/
abbrev AttributeReader := Source → Nat → Environment → ArrayBindings.Table → Nat → Nat → Bool → Native.FullResult

structure InterpretedAttribute (calls : Native.Calls) (readAttribute : AttributeReader) : Prop where
  helpers : InterpretedSource calls
  body : ∀ text, Native.ValidText text → ∀ position names arrays maskFirst maskAfter rangeQuery,
    position ≤ text.length + 1 → ValidEnvironment text names → ValidMask text maskFirst maskAfter →
    ArrayBindings.ValidTable text arrays →
    readAttribute text position names arrays maskFirst maskAfter rangeQuery =
      Native.fullArrayAttributeBody.eval calls
        ({text, position, names, arrays, maskFirst, maskAfter, rangeQuery} : Native.Context).locals

/-- Attribute reads retain the model bounds and incur no value-read effects,
on rejected inputs as well as successful shapes, over the full native domain. -/
theorem interpreted_attribute (calls : Native.Calls) (readAttribute : AttributeReader)
    (source : InterpretedAttribute calls readAttribute)
    (text : Source) (valid : Native.ValidText text) (position : Nat) (names : Environment)
    (arrays : ArrayBindings.Table) (maskFirst maskAfter : Nat) (rangeQuery : Bool)
    (bound : position ≤ text.length + 1) (environment : ValidEnvironment text names)
    (mask : ValidMask text maskFirst maskAfter) (metadata : ArrayBindings.ValidTable text arrays) :
    readAttribute text position names arrays maskFirst maskAfter rangeQuery =
      ⟨ArrayAttributes.read text position names arrays maskFirst maskAfter rangeQuery, ScalarReadEffects.noReads⟩ := by
  rw [source.body text valid position names arrays maskFirst maskAfter rangeQuery bound environment mask metadata,
    Native.fullArrayAttribute_denotation]
  unfold Native.fullArrayAttributeEquation
  rw [Native.arrayAttribute_equation calls source.helpers.primitives source.helpers.definitions
    text valid position names arrays maskFirst maskAfter rangeQuery bound environment mask metadata]

def modelAttribute : AttributeReader := fun text position names arrays maskFirst maskAfter rangeQuery =>
  ⟨ArrayAttributes.read text position names arrays maskFirst maskAfter rangeQuery, ScalarReadEffects.noReads⟩

theorem model_attribute_interpreted : InterpretedAttribute Native.modelCalls modelAttribute := by
  refine ⟨model_interpreted, ?_⟩
  intro text _ position names arrays maskFirst maskAfter rangeQuery _ _ _ _
  rw [Native.fullArrayAttribute_denotation]
  simp only [Native.fullArrayAttributeEquation, Native.arrayAttribute_model_equation, modelAttribute]

end Silver.ScalarExpression.HelperSourceBridge
