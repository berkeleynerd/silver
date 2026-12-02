module

public import Silver.ScalarControlApplicationFootprint
public import Silver.ScalarInitializerPackageReaderShapes

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose Packages PackageBindings ApplicationPackages ControlBlocks
open ExpressionFunctions Initializers ProcedureCallNative

/-- A positive read uses the original empty package array table at every
nested occurrence, independently of the input's formal mode and bounds. -/
theorem package_input_shape {file : OriginalFile} {ctx catalog policy facts model bodies lengths formal p operand}
    (empty : ctx.arrayNames = []) (lengthShape : PackageReaderShapes.ConditionShape lengths)
    (bounded : p ≤ file.prefixBytes.length + 1)
    (read : NativeInput.readAt file ctx catalog policy facts model bodies lengths formal p = some operand) :
    PackageShape.Input operand.value := by
  let source := reachedSource file ctx catalog policy.mask model bodies lengths
  let g := reachedInputs file ctx policy.mask facts model bodies (source.integer policy.mode facts) (source.condition policy.mode)
  have observed := (g.recognizes formal p operand bounded).mp read
  have readers : PackageReaderShapes.ReadersShape source := PackageReaderShapes.source empty lengthShape
  exact PackageReaderShapes.inputs empty (readers.integer _ _) (readers.condition _) observed

private theorem basic_package_shape {file ctx catalog bodies lengths before item after}
    (closed : ClosedFunctionContext ctx) (lengthShape : PackageReaderShapes.ConditionShape lengths)
    (source : Statements.StepAt file ctx catalog bodies lengths before item after) : item.PackageShape := by
  cases source with
  | null => trivial
  | reject head => exact False.elim (Bool.false_ne_true (closed.noArguments.symm.trans head.arguments))
  | arrayAssignment _ _ original _ _ _ =>
    have named := original.present
    simp [arrayTarget, closed.noArrays, ArrayBindings.lookup, ArrayBindings.lookupFrom] at named
  | textAssignment original _ =>
    obtain ⟨_, checked, _⟩ := original.checked
    obtain ⟨_, _, _, _, impure, _⟩ := TextAssignment.Payload.checked checked
    exact False.elim (Bool.false_ne_true (impure.symm.trans closed.pure))
  | output original _ _ _ => exact False.elim (Bool.false_ne_true (original.impure.symm.trans closed.pure))
  | assignment _ _ original _ _ _ _ _ _ =>
    cases original with
    | integer _ parsed _ => exact (PackageReaderShapes.source closed.noArrays lengthShape).integer _ _ parsed
    | boolean _ _ _ parsed => exact (PackageReaderShapes.source closed.noArrays lengthShape).condition _ parsed

private theorem argument_package_shape {file} {s : Sources file} {site f row arg}
    (closed : ClosedFunctionContext site.ctx) (lengthShape : PackageReaderShapes.ConditionShape (s.lengths [] site.ctx))
    (original : SlotAt s site f row) (read : slotInput s site f row = some arg) : arg.PackageShape := by
  cases arg with
  | expression pos operand =>
    exact package_input_shape closed.noArrays lengthShape original.bounded (original.expression read).2.2.1
  | inputOutput target =>
    cases target with
    | integer => exact ⟨rfl, PackageShape.entries_nil⟩
    | boolean => exact ⟨trivial, PackageShape.entries_nil⟩

private theorem procedure_package_shape {file} {s : Sources file} {site id payload after}
    (closed : ClosedFunctionContext site.ctx) (lengthShape : PackageReaderShapes.ConditionShape (s.lengths [] site.ctx))
    (context : Context s site) (source : ProcedureCall.Original s site id payload after) :
    (ProcedureCall.originalStatement site payload id).PackageShape := by
  change (ProcedureCall.originalStatement site payload id).payload.PackageShape
  rw [ProcedureCall.originalStatement_payload]
  cases source with
  | statement trace =>
    intro arg member
    obtain ⟨i, active, parsed⟩ := List.mem_filterMap.mp member
    exact argument_package_shape closed lengthShape (trace.call.original_slots s context trace.headStart trace.headBound i active) parsed

private theorem loop_package_shape {file} {s : Loop.Site file} {header r}
    (closed : ClosedFunctionContext s.ctx) (lengthShape : PackageReaderShapes.ConditionShape s.lengths)
    (selected : Loop.Selected s header r) : header.PackageShape := by
  cases selected with
  | array | range => trivial
  | counted _ _ operands =>
    exact ⟨(PackageReaderShapes.source closed.noArrays lengthShape).integer _ _ operands.low.parsed,
      (PackageReaderShapes.source closed.noArrays lengthShape).integer _ _ operands.high.parsed⟩

/-- Every original control step retains its concrete reader family, including
the copied loop context. Thus both arms and all nested actuals have the
operand shapes needed by two-run expression and statement locality. -/
theorem MaskTrace.package_shape {file ctx catalog bodies lengths initial block final}
    (trace : MaskTrace file ctx catalog bodies lengths initial block final) (closed : ClosedFunctionContext ctx)
    (lengthShapes : ∀ c, PackageReaderShapes.ConditionShape (lengths c)) : block.PackageShape := by
  induction trace with
  | empty => trivial
  | basic source _ _ ih => exact ⟨basic_package_shape closed (lengthShapes _) source, ih closed lengthShapes⟩
  | procedure source context _ ih =>
    exact ⟨procedure_package_shape closed (lengthShapes _) context source, ih closed lengthShapes⟩
  | conditional guard _ _ _ left right tail =>
    obtain ⟨_, _, original⟩ := guard
    exact ⟨(PackageReaderShapes.source closed.noArrays (lengthShapes _)).condition _ original, left closed lengthShapes,
      right closed lengthShapes, tail closed lengthShapes⟩
  | iteration _ selected atSite _ _ _ inside tail =>
    exact ⟨loop_package_shape closed (atSite.symm ▸ lengthShapes _) selected,
      inside ⟨closed.pure, closed.noArguments, closed.noNames, closed.arrayViews⟩ lengthShapes, tail closed lengthShapes⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
