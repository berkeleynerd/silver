module

public import Silver.ScalarInitializerMainBodyEntry
public import Silver.PredicateAdapter

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Occurrence Occurrence.Mixed MainWalk ApplicationPackages ApplicationPackageMain
open ControlNative.Ordinary (OriginalBody)

/-- The native body retains both original offsets of the optional process
argument. Nested statement readers replace only the active scalar bindings. -/
noncomputable def statementMachine (file : OriginalFile) (root : Predicate.Native.Context)
    (tables : Visibility.Catalog → Bodies) : OriginalBody file :=
  ⟨root, ⟨tables, fun initials c facts => c.flow facts initials, fun _ c => initializerLengths file.prefixBytes c⟩, localLayout⟩

def statementScope (file : OriginalFile) (start : ScanResult) (info : PackageBindings.Metadata) : ControlNative.Ordinary.Scope :=
  ⟨file.prefixBytes, contextOf start, mainCatalog start.state info, start.state.procedures⟩

structure StatementFrame (file : OriginalFile) (start : ScanResult) (info : PackageBindings.Metadata) : Prop where
  valid : OuterReadiness.ValidState file.prefixBytes start.state
  sizes : ∀ name ∈ start.state.names, name.staticLength ≤ maxSourceLength
  first : file.first ≤ start.state.position
  origins : ScalarsFrom file.first start.state.scalarNames
  earlier : ∀ state ∈ info.states, state.name.first < file.first
  typed : info.Typed

theorem AtBegin.statementFrame {p args initial stores read final rows checks inherited}
    (source : AtBegin p args initial stores read final rows checks inherited)
    (typed : p.library.Typed) (earlier : ∀ state ∈ p.library.states, state.name.first < p.file.first)
    (assigned output : Bool) : StatementFrame p.file (bodyEntry p.file read assigned output) p.library := by
  cases source.physical
  let after := fixedAfter p.file.prefixBytes final.parser.position "begin" true
  have bounded : after ≤ p.file.prefixBytes.length + 1 := fixedAfter_result_bound p.file.prefixBytes _ "begin" true (by decide)
  have forward : final.parser.position < after := Expressions.model_fixed_advances p.file.prefixBytes _ "begin" true
    source.frame.valid.1 (by decide) source.objects.beginToken
  exact ⟨⟨Expressions.model_state_position_valid _ _ source.frame.valid after bounded,
    source.ready.objects.reader.scalars, source.ready.objects.texts.metadata⟩, source.ready.objects.reader.sizes,
    Nat.le_trans source.frame.first (Nat.le_of_lt forward), source.frame.origins, earlier, typed⟩

theorem StatementFrame.entry {file start info} (frame : StatementFrame file start info) (valid : file.Valid)
    (tables : Visibility.Catalog → Bodies) :
    (statementMachine file (Adapter.contextOf start) tables).Entry (statementScope file start info)
      (applicationOf (bodyOf start)) := by
  let c := contextOf start
  have ready : ScalarMetadata.ContextReady c.scalarNames c.declarationCount c.elaborating :=
    (frame.valid.ready.baseReady frame.valid.base.2.2.2.2.2.1.1).toContextReady
  have readers : ReachedContext (file := file) c c.flow (tables (mainCatalog start.state info)) (initializerLengths file.prefixBytes c) :=
    ⟨valid, frame.valid.bounds, ready, fun a b => c.flow_join a b, modelsRefinement_flow c [] ready.size,
      fun _ => rfl, fun _ _ => rfl, ordinaryLengths (file := file) frame.sizes⟩
  refine ⟨rfl, rfl, rfl, readers, rfl, frame.valid.base.arrays.1, frame.first, frame.valid.base.1,
    ScalarMetadata.initial_compatible .., Adapter.initialFacts_bounded _, frame.valid.base.booleans.1,
    frame.valid.base.procedures, frame.typed, ?_⟩
  exact .main file.first rfl frame.origins.bodyEnvironment frame.earlier

theorem StatementFrame.local {file start info} (frame : StatementFrame file start info) (tables : Visibility.Catalog → Bodies) :
    (statementMachine file (Adapter.contextOf start) tables).Local (statementScope file start info) := by
  refine ⟨by change Visibility.Role.main ≠ .packageRoutine ∧ Visibility.Role.main ≠ .protectedAction; decide, fun _ => frame.earlier, fun _ => rfl, ?_⟩
  intro names
  exact ordinaryLengths (file := file) frame.sizes

end Silver.ScalarFunctions.Initializers.MainPhysical
