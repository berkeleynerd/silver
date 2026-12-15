module

public import Silver.ScalarControlPackageEnding
public import Silver.ScalarInitializerPackageLocalSource
public import Silver.ApplicationPackageRecursiveMasks

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages PackageBindings ApplicationPackages ApplicationPackageFrameLayout ControlBlocks

def Masks.Width (m : Masks) := m.reads.length = maxStates ∧ m.writes.length = maxStates

private theorem length_union (a b : StateSet) : (stateUnion a b).length = maxStates := by
  simp only [stateUnion, List.length_map, List.length_range]

attribute [local irreducible] stateUnion

private theorem basic_width {file ctx catalog bodies lengths before item after}
    (closed : ClosedFunctionContext ctx) (source : Statements.StepAt file ctx catalog bodies lengths before item after)
    (prior : (masks before).Width) : (masks after).Width := by
  cases source with
  | null => exact prior
  | reject source =>
    change after.reads.length = maxStates ∧ after.writes.length = maxStates
    rw [source.stateMasks.1, source.stateMasks.2]
    exact prior
  | arrayAssignment _ _ original _ _ _ =>
    have named := original.present
    simp [arrayTarget, closed.noArrays, ArrayBindings.lookup, ArrayBindings.lookupFrom] at named
  | textAssignment original _ =>
    obtain ⟨_, checked, _⟩ := original.checked
    obtain ⟨_, _, _, _, impure, _⟩ := TextAssignment.Payload.checked checked
    exact False.elim (Bool.false_ne_true (impure.symm.trans closed.pure))
  | output original _ _ _ =>
    change after.reads.length = maxStates ∧ after.writes.length = maxStates
    rw [original.checked.2.2.1, original.checked.2.2.2.1]
    exact ⟨length_union .., prior.2⟩
  | @assignment rhs _ _ _ _ _ _ _ accepted progress =>
    let text := file.prefixBytes
    let raw := rhs.finish text ctx catalog before
    have scan : raw.scan = rhs.scan text ctx before.scan := by
      unfold raw Assignments.Rhs.finish
      rw [ite_eq_right accepted]
    have forward : before.scan.position < (bodyToken text raw.scan (.symbol ";")).position := by rwa [scan]
    rw [show Basic.finish text before raw = {raw with scan := bodyToken text raw.scan (.symbol ";")} from ite_eq_right (Nat.not_le_of_gt forward)]
    change (masks raw).Width
    unfold raw Assignments.Rhs.finish
    rw [ite_eq_right accepted]
    exact ⟨length_union .., length_union ..⟩

private theorem procedure_width {file} {s : ProcedureCallNative.Sources file} {site id payload out}
    (source : ProcedureCall.Original s site id payload out) : (masks out).Width := by
  cases source with
  | statement trace =>
    change out.reads.length = maxStates ∧ out.writes.length = maxStates
    rw [trace.effects.1, trace.effects.2]
    exact ⟨length_union .., length_union ..⟩

theorem MaskTrace.width {file ctx catalog bodies lengths initial code final}
    (source : MaskTrace file ctx catalog bodies lengths initial code final) (closed : ClosedFunctionContext ctx)
    (before : initial.Width) : final.Width := by
  induction source with
  | empty => exact before
  | basic step _ _ ih => exact ih closed (basic_width closed step before)
  | procedure original _ _ ih => exact ih closed (procedure_width original)
  | conditional _ _ _ _ yes no tail =>
    exact tail closed (no closed (yes closed ⟨length_union .., before.2⟩))
  | @iteration site r header _ _ _ _ _ checks _ _ _ _ _ inside tail =>
    have next : masks (site.enter r) =
        ⟨Loop.reads site header, site.before.writes, (Loop.readEffect site header).directCallees⟩ := congrArg masks checks.input
    have ready : (masks (site.enter r)).Width := by
      rw [next]
      cases header with
      | counted => exact ⟨length_union .., before.2⟩
      | range | array => exact before
    exact tail closed (inside ⟨closed.pure, closed.noArguments, closed.noNames, closed.arrayViews⟩ ready)

private theorem callee_union_length (a b : RoutineSet) : (unionCallees a b).length = maxRoutines := by
  simp only [unionCallees, List.length_map, List.length_range]

attribute [local irreducible] unionCallees

private theorem basic_callee_width {file ctx catalog bodies lengths before item after}
    (closed : ClosedFunctionContext ctx) (source : Statements.StepAt file ctx catalog bodies lengths before item after)
    (prior : before.directCallees.length = maxRoutines) : after.directCallees.length = maxRoutines := by
  cases source with
  | null => exact prior
  | reject source => rw [source.callees]; exact prior
  | arrayAssignment _ _ original _ _ _ =>
    have named := original.present
    simp [arrayTarget, closed.noArrays, ArrayBindings.lookup, ArrayBindings.lookupFrom] at named
  | textAssignment original _ =>
    obtain ⟨_, checked, _⟩ := original.checked
    obtain ⟨_, _, _, _, impure, _⟩ := TextAssignment.Payload.checked checked
    exact False.elim (Bool.false_ne_true (impure.symm.trans closed.pure))
  | output original _ _ _ => rw [original.callees]; exact callee_union_length ..
  | @assignment rhs _ _ _ _ _ _ _ accepted progress =>
    let text := file.prefixBytes
    let raw := rhs.finish text ctx catalog before
    have scan : raw.scan = rhs.scan text ctx before.scan := by
      unfold raw Assignments.Rhs.finish
      rw [ite_eq_right accepted]
    have forward : before.scan.position < (bodyToken text raw.scan (.symbol ";")).position := by rwa [scan]
    rw [show Basic.finish text before raw = {raw with scan := bodyToken text raw.scan (.symbol ";")} from ite_eq_right (Nat.not_le_of_gt forward)]
    change raw.directCallees.length = maxRoutines
    unfold raw Assignments.Rhs.finish
    rw [ite_eq_right accepted]
    exact callee_union_length ..

private theorem procedure_callee_width {file} {s : ProcedureCallNative.Sources file} {site id payload out}
    (source : ProcedureCall.Original s site id payload out) (prior : site.before.directCallees.length = maxRoutines) :
    out.directCallees.length = maxRoutines := by
  cases source with
  | statement trace => exact trace.callee_width prior

/-- The physical traversal retains callee rows through both conditional arms
and every syntactically present loop body, including empty iterations. -/
theorem MaskTrace.callee_width {file ctx catalog bodies lengths initial code final}
    (source : MaskTrace file ctx catalog bodies lengths initial code final) (closed : ClosedFunctionContext ctx)
    (before : initial.directCallees.length = maxRoutines) : final.directCallees.length = maxRoutines := by
  induction source with
  | empty => exact before
  | basic step _ _ ih => exact ih closed (basic_callee_width closed step before)
  | procedure original _ _ ih => exact ih closed (procedure_callee_width original before)
  | conditional _ _ _ _ yes no tail =>
    exact tail closed (no closed (yes closed (callee_union_length ..)))
  | @iteration site r header _ _ _ _ _ checks _ _ _ _ _ inside tail =>
    have next : (site.enter r).directCallees = (Loop.readEffect site header).directCallees :=
      congrArg ApplicationScan.directCallees checks.input
    have ready : (site.enter r).directCallees.length = maxRoutines := by
      rw [next]
      cases header with
      | counted => exact callee_union_length ..
      | range | array => exact before
    exact tail closed (inside ⟨closed.pure, closed.noArguments, closed.noNames, closed.arrayViews⟩ ready)

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Compose Predicate Packages PackageBindings ApplicationPackages ApplicationPackageBodies
open ExpressionFunctions ExpressionFunctions.PackageNative Initializers

theorem scanned_width {file : OriginalFile} {h : PackageHeader} {s : InitializationFrame}
    (valid : file.Valid) (frame : Frame file h s) (width : s.reads.length = maxStates)
    (accepted : (scanned file h s).scan.position ≠ 0) : (scanned file h s).MaskWidth := by
  let c := bodyContext h s
  let sc := scope file h s
  let static := fun cat => CatalogDeclarations.lookup cat c.arrayTypes
  let p := machine file c h.catalog static
  let stop : BodyStop := if h.item.kind = .function then .returnOnly else .endOnly
  let required := decide (h.item.kind = .procedure) && !s.initialized
  have atSite : scanned file h s = Application.body p sc (input h s) stop required := by
    unfold scanned tail
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
    rfl
  have present := atSite ▸ accepted
  obtain ⟨result, _, _⟩ := Application.body_reading p (frame.family static) (frame.entry valid static) frame.prior present
  obtain ⟨_, _, _, trace⟩ := result.trace.decoded
  rw [atSite]
  exact trace.width frame.closed_body_context ⟨width, List.length_replicate⟩

theorem scanned_callee_width {file : OriginalFile} {h : PackageHeader} {s : InitializationFrame}
    (valid : file.Valid) (frame : Frame file h s)
    (accepted : (scanned file h s).scan.position ≠ 0) : (scanned file h s).directCallees.length = maxRoutines := by
  let c := bodyContext h s
  let sc := scope file h s
  let static := fun cat => CatalogDeclarations.lookup cat c.arrayTypes
  let p := machine file c h.catalog static
  let stop : BodyStop := if h.item.kind = .function then .returnOnly else .endOnly
  let required := decide (h.item.kind = .procedure) && !s.initialized
  have atSite : scanned file h s = Application.body p sc (input h s) stop required := by
    unfold scanned tail
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
    rfl
  obtain ⟨result, _, _⟩ := Application.body_reading p (frame.family static) (frame.entry valid static) frame.prior (atSite ▸ accepted)
  obtain ⟨_, _, _, trace⟩ := result.trace.decoded
  rw [atSite]
  apply trace.callee_width frame.closed_body_context
  simp only [Application.masks, input, unionCallees, List.length_map, List.length_range]

private theorem union_length (a b : StateSet) : (stateUnion a b).length = maxStates := by
  simp only [stateUnion, List.length_map, List.length_range]

attribute [local irreducible] stateUnion maxStates

theorem locals_width {c text h catalog s out} (source : LocalsAt c text h catalog s out)
    (prior : s.reads.length = maxStates) : out.reads.length = maxStates := by
  induction source with
  | done => exact prior
  | step _ _ _ _ _ _ ih => exact ih (union_length ..)

private theorem output_width {c text cat f s out} (read : outputState c text cat f s = some out)
    (prior : s.reads.length = maxStates) : out.reads.length = maxStates := by
  dsimp only [outputState] at read
  split at read
  · cases read; exact prior
  · split at read
    · contradiction
    · split at read
      · contradiction
      · split at read
        · contradiction
        · cases read; exact union_length ..

theorem installed_width {c text h catalog s out} (parsed : installOutputs c text h catalog s = some out)
    (prior : s.reads.length = maxStates) : out.reads.length = maxStates := by
  have fold (indices : List Nat) (start final : InitializationFrame)
      (read : indices.foldlM (fun state i => outputState c text catalog (h.signature.info.parameterAt i) state) start = some final)
      (width : start.reads.length = maxStates) : final.reads.length = maxStates := by
    induction indices generalizing start with
    | nil => cases read; exact width
    | cons _ _ ih =>
      obtain ⟨next, first, tail⟩ := Option.bind_eq_some_iff.mp read
      exact ih next tail (output_width first width)
  dsimp only [installOutputs] at parsed
  split at parsed
  · cases parsed; exact prior
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at parsed
    obtain ⟨rhs, read, frame, _, eq⟩ := parsed
    cases eq
    exact fold _ s rhs read prior

theorem return_width {c text h catalog ctx scan out} (parsed : checkedReturn c text catalog h ctx scan = some out)
    (prior : scan.MaskWidth) : out.MaskWidth := by
  dsimp only [checkedReturn] at parsed
  split at parsed
  · contradiction
  · split at parsed
    · split at parsed
      · contradiction
      · cases parsed; exact ⟨union_length .., prior.2⟩
    · cases parsed; exact prior

theorem return_callee_width {c text h catalog ctx scan out} (parsed : checkedReturn c text catalog h ctx scan = some out)
    (prior : scan.directCallees.length = maxRoutines) : out.directCallees.length = maxRoutines := by
  dsimp only [checkedReturn] at parsed
  split at parsed
  · contradiction
  · split at parsed
    · split at parsed
      · contradiction
      · cases parsed; simp only [unionCallees, List.length_map, List.length_range]
    · cases parsed; exact prior

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
