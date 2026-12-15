module

public import Silver.ScalarControlApplicationGuardEntry

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages ApplicationPackages ApplicationPackageFrameLayout ApplicationPackageObjectRows
open Ordinary (OriginalBody Scope)

theorem Family.inner {file p scope} (family : Family (file := file) p scope) (before : ApplicationScan)
    (r : Loop.Result) (frame : FrameLayout) : Family (p.withLayout frame) (p.innerScope scope before r) :=
  ⟨family.mainStates, family.bounds, family.flow, family.lengths, family.lengthSource⟩

structure LoopFrame {file} (p : OriginalBody file) (scope : Scope) (before : ApplicationScan)
    (r : Loop.Result) (h : Loops.Header) (frame : FrameLayout) : Prop where
  selected : Loop.Selected (p.loopSite scope before) h r
  fresh : (scope.catalog.role = .packageRoutine ∨ scope.catalog.role = .protectedAction) → ∀ state ∈ scope.catalog.library.states,
    (p.loopSite scope before).binder.first ≠ state.name.first
  checked : Loop.Checks (p.loopSite scope before) h r
  advanced : before.scan.position < ((p.loopSite scope before).enter r).scan.position
  space : scope.ctx.scalarNames.length + 1 ≤ ArrayBindings.scalarLimit
  entered : (p.withLayout frame).Entry (p.innerScope scope before r) ((p.loopSite scope before).enter r)
  agrees : frame.GlobalAgreement p.layout
  binder : ∃ identity, p.layout.integers (scope.ctx.scalarNames.length + 1) = .local identity

/-- A package scanner copies its physical global rows and a fresh local
binder. Separate lexical frames can assign different local addresses to that
binder while agreeing about every global identity. -/
theorem loop_frame {file p scope before r} (family : Family (file := file) p scope)
    (entry : p.Entry scope before) (prior : PriorStates scope before)
    (opened : Loop.read .application (p.loopSite scope before) = some r) :
    ∃ h frame, LoopFrame p scope before r h frame := by
  let s := p.loopSite scope before
  let inner := p.innerScope scope before r
  obtain ⟨h, selected, checked, allowed, advanced, space, next⟩ := entry.loopEntryFrame opened (family.flow _) (family.lengths _)
  by_cases role : (scope.catalog.role = .packageRoutine ∨ scope.catalog.role = .protectedAction)
  · obtain ⟨bound, same, declarations, fields, _⟩ := package_frame (caller_at entry) role
    let frame := layout bound scope.catalog.library (s.inner r)
    have fresh := s.packageFresh (prior role) allowed entry.bounded
    have copied : ProcedureCallNative.CallerFrame (p.site inner (s.enter r)).procedure frame := by
      change ProcedureCallNative.CallerFrame
        ⟨file.text, (p.native inner).model, scope.catalog, scope.procedures, s.enter r⟩ frame
      rw [show (p.native inner).model = s.inner r from p.loop_model entry.model _]
      have insideFields := s.packageFields r fields fresh
      have hidden : Hidden file.prefixBytes (s.inner r) frame ((s.inner r).flow (s.enter r).scan.facts) := by
        intro _ _ global _
        exact checked.packageRange fresh fields entry.mode (entry.mode ▸ entry.ready.scalars).toBaseReady entry.compatible.count space global
      rcases role with ordinary | action
      · exact .packageBody bound ordinary declarations insideFields hidden
      · exact .protectedAction bound action declarations insideFields hidden
    refine ⟨h, frame, selected, fun _ => fresh, checked, advanced, space, next frame copied, ?_, ?_⟩
    · rw [same]
      exact s.packageAgreement r bound fresh
    · rw [same]
      exact s.packageBinder bound
  · have localRole := not_or.mp role
    have copied := entry.loopCaller (r := r) localRole family.mainStates (s.binder_after allowed entry.bounded)
    refine ⟨h, p.layout, selected, fun packageRole => False.elim (role packageRole), checked, advanced, space, next p.layout copied, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
    generalize frameEq : p.layout = frame
    have caller : ProcedureCallNative.CallerFrame (SiteAt file scope before) frame := frameEq ▸ caller_at entry
    cases caller with
    | main | closed => exact ⟨_, rfl⟩
    | packageBody _ packageRole _ _ _ => exact False.elim (localRole.1 packageRole)
    | protectedAction _ actionRole _ _ _ => exact False.elim (localRole.2 actionRole)

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
