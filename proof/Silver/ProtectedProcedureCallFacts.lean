module

public import Silver.ScalarProcedureCallNativeTrace

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Compose Predicate PackageBindings Packages ApplicationPackages

attribute [local irreducible] run ReadEffects.complete originalArgument

/-- An original input row is the complete native projection of its semantic
operand. This retains validity, watch and direct-callee fields as well as reads. -/
theorem SlotAt.expression_row {file} {s : Sources file} {c f row first a}
    (source : SlotAt s c f row) (input : slotInput s c f row = some (.expression first a)) :
    row = Actual.ofInput row.first (NativeInput.parsedResult ⟨c.ctx, c.catalog, none⟩ a) := by
  obtain ⟨mode, _, parsed, _, _⟩ := source.expression input
  obtain ⟨b, other, _, _, result⟩ := original_input s source.bounded mode (source.physical ▸ source.present)
  rw [parsed] at other
  cases Option.some.inj other
  exact source.physical.trans result

/-- The native formal traversal bounds each original expression cursor,
independently of the enclosing basic-statement selector. -/
theorem CallTrace.argumentBounded {file} {s : Sources file} {c out first arg}
    (trace : CallTrace s c out) (context : Context s c.site)
    (member : ProcedureCall.Argument.expression first arg ∈ (c.payload s trace.parsed.rows).inputs) :
    first ≤ file.prefixBytes.length + 1 := by
  obtain ⟨i, active, parsed⟩ := List.mem_filterMap.mp member
  have slot := trace.call.original_slots s context trace.headStart trace.headBound i active
  exact (slot.expression parsed).2.1 ▸ slot.bounded

/-- The complete native mask equations survive the common semicolon. No
ordinary fallback-selection premise is used for an acquiring call. -/
theorem CallTrace.effects {file} {s : Sources file} {c out} (trace : CallTrace s c out) :
    out.reads = stateUnion (trace.entries.foldl (fun prior r => stateUnion prior r.actual.reads) c.site.before.reads)
        (c.id.hiddenReads c.site.catalog.library) ∧
      out.writes = stateUnion c.site.before.writes trace.parsed.writes :=
  ⟨(congrArg ApplicationScan.reads trace.semicolon).trans trace.call.mask_equations.1,
    (congrArg ApplicationScan.writes trace.semicolon).trans trace.call.mask_equations.2⟩

/-- Direct callees contain every written actual's mask followed by the
resolved outer identity, including the original inactive bits. -/
theorem CallTrace.callees {file} {s : Sources file} {c out} (trace : CallTrace s c out) :
    let actuals := trace.entries.foldl (fun prior r => unionCallees prior r.actual.directCallees) c.site.before.directCallees
    out.directCallees = match c.id with
      | .localProcedure _ => actuals
      | .libraryProcedure i => actuals.set (i - 1) true :=
  (congrArg ApplicationScan.directCallees trace.semicolon).trans trace.call.callee_equation

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
