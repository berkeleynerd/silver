module

public import Silver.ScalarCallArrayWritePayload

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ArrayWrite
open Predicate

/-- The native mutable target is a stored object, never a read-only formal
view. Its declared component ranges and mutability follow from the original
array table; no extra runtime storage premise is imposed. -/
theorem Payload.sourceStorage {p : Payload} {ctx : ParseContext} {text facts}
    (arrays : ctx.ArraysReady text) (member : p.item ∈ ctx.arrayNames)
    (mutable : p.item.mutable = true) (body : ctx.elaborating = false) :
    p.storageReady (callerAt ctx) (ctx.flow facts) = true ∧
      p.item.componentBounds.isEmpty = false := by
  have binding := (arrays.member_valid member).2.1.1
  have nonempty : p.item.componentBounds.isEmpty = false := by
    simp only [Integer.Interval.isEmpty, decide_eq_false_iff_not]
    exact Int.not_lt.mpr binding.2.2.2.2.2.2
  refine ⟨?_, nonempty⟩
  by_cases flag : p.item.isBoolean = true
  · have stored : p.item.viewSlot = 0 := by
      apply Classical.byContradiction
      intro formal
      have immutable := ((arrays.member_valid member).2.1.2.2.2.2 formal).2.2.1
      rw [mutable] at immutable
      contradiction
    have allStored := arrays.stored_of_member member stored
    simp only [ParseContext.arrayTable] at allStored
    have ordered := arrays.viewNames_ordered
    simp only [ParseContext.arrayTable] at ordered
    rw [ArrayBindings.viewNames_stored allStored] at ordered
    have writable := ArrayBindings.booleanAnalysis_writable
      (fun item found => (arrays.member_valid found).2.1.1) ordered member flag mutable
      (BooleanBindings.analysis ctx.booleanNames)
    simpa only [Payload.storageReady, flag, ↓reduceIte, callerAt, ParseContext.arrayTable] using writable
  · have kind := Bool.eq_false_iff.mpr flag
    have fullFlow : p.item.viewDescriptor.componentRanges (ctx.flow facts).scalars = true := by
      apply (Integer.ArrayDescriptor.componentRanges_iff _ _).mpr
      simpa only [ParseContext.flow, body, ParseContext.arrayTable] using arrays.view_componentRanges member kind facts.model.scalars
    have fullDeclared : p.item.viewDescriptor.componentRanges ctx.analysis.declared = true := by
      apply (Integer.ArrayDescriptor.componentRanges_iff _ _).mpr
      exact arrays.view_componentRanges member kind (ScalarMetadata.analysis ctx.scalarNames ctx.declarationCount).declared
    have writable : p.item.viewDescriptor.allCells ctx.analysis.mutable = true := by
      apply (Integer.ArrayDescriptor.allCells_iff _ _).mpr
      intro cell inside
      exact (arrays.view_mutability member kind inside
        (ScalarMetadata.analysis ctx.scalarNames ctx.declarationCount).mutable).trans mutable
    simp only [Payload.storageReady, kind, Bool.false_eq_true, ↓reduceIte, callerAt,
      fullDeclared, writable, fullFlow, Bool.and_self]

end Silver.ScalarFunctions.Occurrence.Mixed.ArrayWrite
