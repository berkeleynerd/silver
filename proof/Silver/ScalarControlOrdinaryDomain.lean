module

public import Silver.ScalarControlOriginalLoop
public import Silver.ScalarControlProcedureDomain

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Predicate Compose ApplicationPackages ControlBlocks Packages

theorem OriginalBody.Entry.basicReturned {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    (role : scope.catalog.role ≠ .packageRoutine) (accepted : (p.site scope before).read.scan.position ≠ 0) :
    p.Entry scope (p.site scope before).read := by
  let s := p.site scope before
  have ctx : s.ctx.model = scope.ctx := entry.model
  obtain ⟨actual, environment⟩ := entry.basicSource accepted
  have advance := actual.fields.2
  have good : s.read.scan.position ≤ file.prefixBytes.length + 1 ∧ ReaderDomain s.ctx.model s.read.scan.facts := by
    cases actual with
    | basic step => exact basic_domain step ⟨environment.compatible, environment.within⟩
    | procedure call => exact procedure_domain call environment entry.caller
  rw [ctx] at good
  exact entry.withScan role _ (Nat.le_trans entry.started (Nat.le_of_lt advance)) good.1 good.2.cells good.2.path

def OriginalBody.Traits {file} (p : OriginalBody file) (scope : Scope) (permission : Bool) (code : Block) : Prop :=
  code.LoopScopes scope.ctx ∧ code.LocalBinders p.layout ∧
    ((permission = false ∨ (scope.catalog.role = .closedLocal ∧ scope.procedures.items = [])) → code.NoProcedures)

theorem OriginalBody.empty_traits {file} (p : OriginalBody file) (scope : Scope) (permission : Bool) :
    p.Traits scope permission .empty := ⟨trivial, trivial, fun _ => trivial⟩

theorem OriginalBody.append_traits {file p scope flag a b}
    (one : OriginalBody.Traits (file := file) p scope flag a) (two : p.Traits scope flag b) :
    p.Traits scope flag (a.append b) :=
  ⟨one.1.append two.1, one.2.1.append two.2.1, fun h => (one.2.2 h).append (two.2.2 h)⟩

theorem OriginalBody.choice_traits {file p scope flag yes no} (guard : Control.Arm)
    (a : OriginalBody.Traits (file := file) p scope flag yes) (b : p.Traits scope flag no) :
    p.Traits scope flag (.conditional guard yes no .empty) :=
  ⟨⟨a.1, b.1, trivial⟩, ⟨a.2.1, b.2.1, trivial⟩, fun h => ⟨a.2.2 h, b.2.2 h, trivial⟩⟩

/-- Local and Main roots retain their actual catalogue throughout the
ordinary scanner. The two reader families are instantiated at the copied
scalar names of each nested loop. -/
structure OriginalBody.Local {file} (p : OriginalBody file) (scope : Scope) : Prop where
  role : scope.catalog.role ≠ .packageRoutine
  states : scope.catalog.role = .main → ∀ state ∈ scope.catalog.library.states, state.name.first < file.first
  flow : ∀ names, let c := {scope.ctx with scalarNames := names}; p.sources.model [] c = c.flow
  lengths : ∀ names, let c := {scope.ctx with scalarNames := names}
    (p.sources.lengths [] c).Valid c c.flow (p.sources.bodies scope.catalog)

theorem OriginalBody.Local.inner {file p scope} (localFrame : OriginalBody.Local (file := file) p scope)
    (before : ApplicationScan) (r : Loop.Result) : p.Local (p.innerScope scope before r) :=
  ⟨localFrame.role, localFrame.states, localFrame.flow, localFrame.lengths⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
