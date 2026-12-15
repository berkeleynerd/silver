module

public import Silver.ProtectedControlMaskTrace
public import Silver.ScalarControlPackageMaskWidth

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages PackageBindings ApplicationPackages ControlBlocks

set_option maxRecDepth 4096

private theorem length_union (a b : StateSet) : (stateUnion a b).length = maxStates := by
  simp only [stateUnion, List.length_map, List.length_range]

private theorem callees_union (a b : RoutineSet) : (unionCallees a b).length = maxRoutines := by
  simp only [unionCallees, List.length_map, List.length_range]

theorem FullMaskTrace.width {file ctx catalog bodies lengths initial code final}
    (source : FullMaskTrace file ctx catalog bodies lengths initial code final) (closed : ClosedFunctionContext ctx)
    (before : initial.Width) : final.Width := by
  induction source with
  | empty => exact before
  | basic step readers _ ih => exact ih closed (MaskTrace.width (.basic step readers .empty) closed before)
  | procedure original context _ ih => exact ih closed (MaskTrace.width (.procedure original context .empty) closed before)
  | getter read _ ih =>
    apply ih closed
    have reads := congrArg ScalarReadEffects.ReadEffect.stateReads read.readEffect
    change (ProtectedObjects.ApplicationBasic.getterResult _).reads = _ at reads
    change (ProtectedObjects.ApplicationBasic.getterResult _).reads.length = maxStates ∧
      (ProtectedObjects.ApplicationBasic.getterResult _).writes.length = maxStates
    rw [reads, read.writes]
    exact ⟨length_union .., length_union ..⟩
  | acquiring read _ ih =>
    apply ih closed
    change (ProtectedObjects.ApplicationBasic.procedureResult _ _ _).reads.length = maxStates ∧
      (ProtectedObjects.ApplicationBasic.procedureResult _ _ _).writes.length = maxStates
    rw [read.effects.1, read.effects.2]
    exact ⟨length_union .., length_union ..⟩
  | conditional _ _ _ _ yes no tail =>
    exact tail closed (no closed (yes closed ⟨length_union .., before.2⟩))
  | iteration checks selected atSite earlier _ _ inside tail =>
    have ready := MaskTrace.width (.iteration checks selected atSite earlier .empty .empty) closed before
    exact tail closed (inside ⟨closed.pure, closed.noArguments, closed.noNames, closed.arrayViews⟩ ready)

theorem FullMaskTrace.callee_width {file ctx catalog bodies lengths initial code final}
    (source : FullMaskTrace file ctx catalog bodies lengths initial code final) (closed : ClosedFunctionContext ctx)
    (before : initial.directCallees.length = maxRoutines) : final.directCallees.length = maxRoutines := by
  induction source with
  | empty => exact before
  | basic step readers _ ih => exact ih closed (MaskTrace.callee_width (.basic step readers .empty) closed before)
  | procedure original context _ ih => exact ih closed (MaskTrace.callee_width (.procedure original context .empty) closed before)
  | getter read _ ih =>
    apply ih closed
    have callees := congrArg ScalarReadEffects.ReadEffect.directCallees read.readEffect
    change (ProtectedObjects.ApplicationBasic.getterResult _).directCallees = _ at callees
    change (ProtectedObjects.ApplicationBasic.getterResult _).directCallees.length = maxRoutines
    rw [callees]
    exact callees_union ..
  | @acquiring site layout id after trace _ _ read _ ih =>
    apply ih closed
    exact (congrArg (fun scan : ApplicationScan => scan.directCallees.length) trace.semicolon).trans
      (trace.call.callee_width before)
  | conditional _ _ _ _ yes no tail =>
    exact tail closed (no closed (yes closed (callees_union ..)))
  | iteration checks selected atSite earlier _ _ inside tail =>
    have ready := MaskTrace.callee_width (.iteration checks selected atSite earlier .empty .empty) closed before
    exact tail closed (inside ⟨closed.pure, closed.noArguments, closed.noNames, closed.arrayViews⟩ ready)

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
