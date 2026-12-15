module

public import Silver.ProtectedControlMaskTrace
public import Silver.ScalarControlPackageBlockShape

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ApplicationBasic
open Compose Predicate PackageBindings ApplicationPackages ScalarFunctions
open ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ExpressionFunctions Initializers ProcedureCallNative ControlNative

theorem GetterReading.packageShape {file site call}
    (read : GetterReading (file := file) site call) (closed : ClosedFunctionContext site.ctx.model)
    (lengthShape : PackageReaderShapes.ConditionShape (site.sources.lengths [] site.ctx.model)) :
    (getterStatement site call).PackageShape := by
  change PackageShape.Input (getterRhs site call).expression
  rw [getterRhs, Getter.assignmentRhs_expression]
  have arguments (arg) (member : arg ∈ call.args.written) : PackageShape.Input arg.input.value := by
    have bound : arg.selection.payloadFirst ≤ file.prefixBytes.length + 1 := by
      have geometry := (read.source.associations (rhs_bounded site)).2.2
      have item := geometry.2 arg member
      omega
    have chosen := ((inputs site).recognizes _ _ _ bound).mpr (read.source.payloads arg member)
    exact Application.package_input_shape closed.noArrays lengthShape bound chosen
  refine ⟨?_, ?_⟩
  · cases (frame site).kind <;> trivial
  · intro e member
    rcases List.mem_cons.mp member with rfl | nested
    · intro arg included
      obtain ⟨written, found, rfl⟩ := List.mem_map.mp included
      exact (arguments written found).1
    · obtain ⟨written, listed, found⟩ := List.mem_flatMap.mp nested
      exact (arguments written listed).2 e found

theorem ProcedureReading.packageShape {file site layout id after trace}
    (read : ProcedureReading (file := file) site layout id after trace)
    (closed : ClosedFunctionContext site.ctx.model)
    (lengthShape : PackageReaderShapes.ConditionShape (site.sources.lengths [] site.ctx.model)) :
    (procedureStatement site id after trace).PackageShape := by
  change (procedureStatement site id after trace).payload.PackageShape
  unfold procedureStatement
  rw [ProcedureCall.originalStatement_payload]
  intro arg member
  obtain ⟨i, active, parsed⟩ := List.mem_filterMap.mp member
  have slot := trace.call.original_slots site.sources read.context trace.headStart trace.headBound i active
  cases arg with
  | expression pos operand =>
    exact Application.package_input_shape closed.noArrays lengthShape slot.bounded (slot.expression parsed).2.2.1
  | inputOutput target =>
    cases target with
    | integer => exact ⟨rfl, PackageShape.entries_nil⟩
    | boolean => exact ⟨trivial, PackageShape.entries_nil⟩

end Silver.Packages.ProtectedObjects.ApplicationBasic

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages PackageBindings ApplicationPackages ControlBlocks
open ExpressionFunctions Initializers ProcedureCallNative

/-- Original package frames exclude array objects at every ordinary and
protected actual, including all flattened nested occurrences. -/
theorem FullMaskTrace.package_shape {file ctx catalog bodies lengths initial block final}
    (trace : FullMaskTrace file ctx catalog bodies lengths initial block final)
    (closed : ClosedFunctionContext ctx)
    (lengthShapes : ∀ c, PackageReaderShapes.ConditionShape (lengths c)) : block.PackageShape := by
  induction trace with
  | empty => trivial
  | basic source readers _ ih =>
    exact ⟨(MaskTrace.package_shape (.basic source readers .empty) closed lengthShapes).1, ih closed lengthShapes⟩
  | procedure source context _ ih =>
    exact ⟨(MaskTrace.package_shape (.procedure source context .empty) closed lengthShapes).1, ih closed lengthShapes⟩
  | getter source _ ih => exact ⟨source.packageShape closed (lengthShapes _), ih closed lengthShapes⟩
  | acquiring source _ ih => exact ⟨source.packageShape closed (lengthShapes _), ih closed lengthShapes⟩
  | conditional guard _ _ _ left right tail =>
    obtain ⟨_, _, original⟩ := guard
    exact ⟨(PackageReaderShapes.source closed.noArrays (lengthShapes _)).condition _ original,
      left closed lengthShapes, right closed lengthShapes, tail closed lengthShapes⟩
  | iteration checks selected atSite earlier _ _ inside tail =>
    have shape := MaskTrace.package_shape (.iteration checks selected atSite earlier .empty .empty) closed lengthShapes
    exact ⟨shape.1, inside ⟨closed.pure, closed.noArguments, closed.noNames, closed.arrayViews⟩ lengthShapes,
      tail closed lengthShapes⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
