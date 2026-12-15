module

public import Silver.ProtectedActionBodies
public import Silver.ProtectedActionInitializers
public import Silver.ProtectedActionOutputSource
public import Silver.ProtectedActionLibrary
public import Silver.ScalarControlPackageReachedFrame

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionRuntime
open Compose Compose.Expressions Predicate ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageRoutineClosedFrames
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Initializers

/-- The initializer uses the frame *after* hiding the new declaration's
name. Hiding preserves the closed scalar context and the protected role. -/
theorem local_nonblocking {file : OriginalFile} {reader cells bound info ctx before catalog prior state following row}
    (locked : catalog.role = .protectedAction) (closed : Closed state)
    (parsed : PackagePhysical.readLocalDeclaration file reader cells bound info ctx before catalog prior state following = some row) :
    (row.scope.entries.isEmpty && actionInitializer row.target row.rhs) = true := by
  unfold PackagePhysical.readLocalDeclaration at parsed
  obtain ⟨named, name, rest⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨typed, kind, finish⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at finish
  have hidden := PackageObjectNative.name_local_frame rfl name
  have frame := (PackageObjectNative.type_frame kind).trans hidden.2.2.1
  have live := hidden.2.2.2
  rw [hidden.2.2.1] at live
  have retained : Closed typed.result.object.frame := frame ▸ (hideOuter_retains live).closed closed
  have context : ClosedFunctionContext (initializationContext typed.result.object.frame typed.first typed.last) := by
    apply ClosedFunctionContext.ofEmpty retained.pure _ retained.names retained.arrayNames
    change decide (typed.result.object.frame.dynamicFirst ≠ 0) = false
    simp [retained.dynamicFirst]
  have bounded := (PackageObjectNative.local_window reader rfl name kind).2.2.2
  cases mark : typed.result.object.mark.kind with
  | integer =>
    rw [mark] at finish
    obtain ⟨value, read, rfl⟩ := Option.map_eq_some_iff.mp finish
    apply ActionInitializers.integer_row
    exact ActionInitializers.integer_operand (file := file) (state := typed) locked context bounded read
  | boolean =>
    rw [mark] at finish
    obtain ⟨value, read, rfl⟩ := Option.map_eq_some_iff.mp finish
    apply ActionInitializers.boolean_row
    exact ActionInitializers.boolean_operand (file := file) (state := typed) locked context bounded read

theorem locals_nonblocking {file : OriginalFile} {length reader cells base h catalog start final before rows bound prior ctx}
    (size : ValidText file.prefixBytes) (locked : catalog.role = .protectedAction)
    (walk : LocalsAt (ordinaryCalls file length reader cells base) file.prefixBytes h catalog start final)
    (declarations : PackagePhysical.LocalDeclarations file bound (ordinaryCalls file length reader cells base)
      h catalog prior ctx start before rows final)
    (fields : ObjectFields file.prefixBytes h.signature.info start.frame)
    (earlier : ∀ state ∈ h.signature.info.states, state.name.first < start.frame.position) :
    rows.all (fun d => d.scope.entries.isEmpty && actionInitializer d.target d.rhs) = true := by
  induction walk generalizing before rows with
  | done s opened =>
    cases declarations with
    | done => rfl
    | step unopened _ _ _ => exact False.elim (opened unopened)
  | step s final opening _ advance _ ih =>
    cases declarations with
    | done opened => exact False.elim (opened opening)
    | step _ parsed _ rest =>
      obtain ⟨_, _, original⟩ := parsed
      have live := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advance)
      have next := local_object_domain size fields earlier live
      exact Bool.and_eq_true_iff.mpr ⟨local_nonblocking locked fields.closed original,
        ih rest next (fun state member => Nat.lt_trans (earlier state member) advance)⟩

/-- Every expression of the installed action is scalar and call-free.
The block excludes loops, procedure calls, I/O and rejection throughout,
including the untaken arms of conditionals. -/
theorem Installation.Original.nonblocking {file : OriginalFile} {length reader cells base row env}
    {specText specResult seeds i constants}
    (source : Installation.Original i file (PackageReaders.completionCalls file length reader cells base)
      (ordinaryCalls file length reader cells base) row specText specResult seeds env)
    (size : ValidText file.prefixBytes)
    (history : ActionSource.RoutineSources specText constants file.prefixBytes row.before row.info)
    (header : ActionSource.HeaderSource file.prefixBytes row.before row.info)
    (started : file.first ≤ row.before.position) : actionCode i.code = true := by
  let h := packageHeader file.prefixBytes row.before row.info
  have framed := packageHeader_frame size history.reader history.typed
  have locals := ActionSource.header_local_frames size header framed started source.localsRead
  have metadata := readSignature_completion_typed size row.before history.reader row.info history.typed
  have locked := source.source.block.locked
  have role := ActionSource.locked_role locked
  have declarations := locals_nonblocking size role (enteredLocals_source (ActionSource.current_locals.mp source.localsRead))
    source.prelude.declarations ⟨framed, header.closed, header.frame.source.scalarFields⟩ header.frame.source.statesBefore
  have entry := locals.output_entry (length := length) (reader := reader) (cells := cells) (base := base)
    metadata (header.states ▸ history.declarations) (header.states ▸ history.bounds)
  obtain ⟨_, outputRows, _⟩ := source.prelude.outputs
  have outputs := ActionOutputs.expressions role outputRows entry.closed_context
  have reached := locals.reached size metadata (header.states ▸ history.declarations)
    (header.states ▸ history.bounds) locked source.outputsRead source.valid
  simp only [actionCode, Bool.and_eq_true]
  refine ⟨⟨⟨declarations, outputs⟩, source.source.block.allowed⟩, ?_⟩
  have terminal := source.source.terminal
  generalize eq : i.code.result = result at terminal ⊢
  cases terminal with
  | procedure => rfl
  | function kind returned =>
    have disabled : (bodyContext h i.ready).procedureEffects = false := by
      rw [bodyContext_function i.ready kind]
      rfl
    exact ActionReturns.read role reached.closed_body_context disabled
      (ActionExpressions.lengths reached.closed_body_context.noNames) returned.original.returned

end Silver.Packages.ProtectedObjects.ActionRuntime
