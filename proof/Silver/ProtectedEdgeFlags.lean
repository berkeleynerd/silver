module

public import Silver.ProtectedEdgeFallback
public import Silver.ProtectedEdgeOrdinary

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Locking
open Compose Predicate PackageBindings ApplicationPackages ApplicationPackageBodies ApplicationPackageDeclarations
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody

/-- The selected outer getter at the original output cursor. This test
uses the original expression readers, separately from the acquisition bit. -/
def OutputGetter (file : OriginalFile) (catalog : Visibility.Catalog) (static : Bodies)
    (outputs : List OutputPrefix.Row) (id : Nat) : Prop :=
  ∃ row ∈ outputs,
    let ctx := procedurePrefixContext row.frame 0
    let inputs := OrdinaryOutputs.inputs file ctx catalog static (OrdinaryOutputs.initial ctx)
    ∃ call, Getter.read file ctx catalog NativeInput.ordinary.mask inputs
        (OutputPrefix.inputStart file.prefixBytes row.frame) row.formal.kind = some call ∧
      call.header.callee = .packageFunction id

private theorem selected_getter {file ctx catalog static facts p formal value acquired call}
    (source : OrdinaryOutputs.ValueAt file ctx catalog static facts p formal value acquired)
    (selected : Getter.read file ctx catalog NativeInput.ordinary.mask (OrdinaryOutputs.inputs file ctx catalog static facts)
      p formal.kind = some call) : acquired = true := by
  cases source with
  | scalar missing _ => cases missing.symm.trans selected
  | getter => rfl

private theorem prefix_keeps (rows : List OrdinaryOutputs.Row) :
    OrdinaryOutputs.prefixAcquires true rows = true := by
  induction rows with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Walk the actual output sequence. A scalar row cannot be the chosen
getter row, and every remaining row retains an earlier acquisition. -/
theorem output_getter_flag {file info catalog static indices s rows out id}
    (source : OrdinaryOutputs.OutputsAt file info catalog static indices s rows out) (incoming : Bool)
    (site : OutputGetter file catalog static (rows.map OrdinaryOutputs.Row.original) id) :
    OrdinaryOutputs.prefixAcquires incoming rows = true := by
  induction source generalizing incoming with
  | nil =>
    obtain ⟨_, absent, _⟩ := site
    exact False.elim (List.not_mem_nil absent)
  | skip _ _ ih => exact ih incoming site
  | @add index rest s next rows out v acquired step _ ih =>
    obtain ⟨row, member, written⟩ := site
    rw [List.map_cons] at member
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨call, parsed, _⟩ := written
      have selected := selected_getter step.valueSource parsed
      change OrdinaryOutputs.prefixAcquires (incoming || acquired) rows = true
      rw [selected, Bool.or_true]
      exact prefix_keeps _
    · exact ih (incoming || acquired) ⟨row, later, written⟩

/-- All ordinary and protected procedure sites are selected structurally.
Getter sites are the individual protected heads from the source traversal. -/
def BlockSite (file : OriginalFile) (catalog : Visibility.Catalog) (before : Bool)
    (code : ControlBlocks.Block) (after : Bool) (id : Nat) : Prop :=
  CallsProcedure id code ∨ ∃ getters, SiteTrace file catalog before code after getters ∧ id ∈ getters

def MainSite {w file start info env after code}
    (_block : Initializers.MainPhysical.FullBlockAt w file start info env after code) (id : Nat) : Prop :=
  BlockSite file (mainCatalog start.state info) (applicationOf (bodyOf start)).acquiresProtected
    code after.acquiresProtected id

def OrdinarySite {i workers file calls decl globals info text spec seeds env out}
    (_source : OrdinaryRuntime.Installation.Original i workers file calls decl globals info text spec seeds env out)
    (id : Nat) : Prop :=
  let h := packageHeader file.prefixBytes globals info
  OutputGetter file h.catalog (env.functions.bodies (initialState info.stateSchema)) i.code.init.outputs id ∨
    BlockSite file h.catalog i.ready.prefixAcquires i.code.statements (OrdinarySource.scanned file h i.ready).acquiresProtected id

private theorem return_flag {calls text h ctx scan result}
    (read : Completion.checkedReturn calls text h ctx scan = some result) :
    result.acquiresProtected = scan.acquiresProtected := by
  dsimp only [Completion.checkedReturn] at read
  split at read
  · contradiction
  · split at read
    · split at read
      · contradiction
      · cases read; rfl
    · cases read; rfl

/-- A retained metadata prefix suffices for the procedure test. Function
bodies have no procedure statements, even inside unexecuted branches. -/
theorem installation_flag {file : OriginalFile} {length reader cells base}
    {i : OrdinaryRuntime.Installation} {workers globals prior specText specResult seeds env out id}
    (source : i.Original workers file (PackageReaders.completionCalls file length reader cells base)
      (ControlNative.PackageBody.ordinaryCalls file length reader cells base)
      globals prior specText specResult seeds env out)
    (outside : (packageHeader file.prefixBytes globals prior).inAction = false)
    (room : prior.completed < prior.routines.length)
    (site : OrdinarySite source id)
    (acquires : let h := packageHeader file.prefixBytes globals prior
      h.item.kind = .procedure → AcquiringAt h.catalog id) :
    (out.info.routineAt out.info.completed).acquiresProtected = true := by
  let h := packageHeader file.prefixBytes globals prior
  have slot : h.index - 1 < h.signature.info.routines.length := by
    change prior.completed + 1 - 1 < (readSignature file.prefixBytes globals prior true).info.routines.length
    rw [Nat.add_one_sub_one, (readSignature_tables file.prefixBytes globals prior).lengths.2]
    exact room
  have returned := return_flag source.returned
  rw [OrdinarySource.current_scan outside] at returned
  rw [(source.metadata outside slot).2.1, returned]
  obtain ⟨_, trace⟩ := source.source.original.sites
  rcases site with output | called | ⟨_, other, member⟩
  · apply trace.keeps
    change i.ready.prefixAcquires = true
    obtain ⟨rows, _, outputs, sequence, _, seen⟩ := source.prelude.outputs
    rw [seen]
    rw [outputs] at output
    exact output_getter_flag sequence false output
  · cases chosen : h.item.kind with
    | function => exact False.elim (called.present (source.source.original.noProcedures chosen))
    | procedure => exact trace.procedure_flag called (acquires chosen)
  · exact other.getter_flag member

end Silver.Packages.ProtectedObjects.Locking
