module

public import Silver.ScalarExecutableCalleeLocals
public import Silver.ScalarControlPackageReachedFrame
public import Silver.ScalarInitializerPackageLocalSequence

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Executable
open Compose Compose.Expressions Predicate Packages Initializers ExpressionFunctions
open ExpressionFunctions.PackageNative ControlNative.PackageBody ApplicationPackageBodies
open ApplicationPackageRoutineClosedFrames

private theorem hiddenContextClosed {file : OriginalFile} {reader cells info catalog}
    {state : ParserState} {named typed : PackageObjectNative.Frame} (closed : Closed state)
    (name : PackageObjectNative.nameStep (PackagePhysical.calls file reader cells)
      (PackageObjectNative.initial (PackagePhysical.calls file reader cells) file.prefixBytes state info true catalog) = some named)
    (kind : PackageObjectNative.typeStep (PackagePhysical.calls file reader cells) named = some typed) :
    ClosedTextContext (initializationContext typed.result.object.frame typed.first typed.last) := by
  have hidden := PackageObjectNative.name_local_frame rfl name
  have frame := (PackageObjectNative.type_frame kind).trans hidden.2.2.1
  have live := hidden.2.2.2
  rw [hidden.2.2.1] at live
  have retained : Closed typed.result.object.frame := frame ▸ (hideOuter_retains live).closed closed
  refine ⟨retained.pure, ?_, retained.names⟩
  change decide (typed.result.object.frame.dynamicFirst ≠ 0) = false
  simp [retained.dynamicFirst]

/-- A package routine's local object reader fixes the masked frame and the
initializer cursor before choosing its Integer or Boolean branch. -/
theorem packageLocalClosed {file : OriginalFile} {reader cells bound info ctx before catalog prior state following row}
    (closed : Closed state)
    (parsed : PackagePhysical.readLocalDeclaration file reader cells bound info ctx before catalog prior state following = some row) :
    ClosedDeclaration row := by
  unfold PackagePhysical.readLocalDeclaration at parsed
  obtain ⟨named, name, rest⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨typed, kind, finish⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at finish
  have frame := hiddenContextClosed closed name kind
  have bounded := (PackageObjectNative.local_window reader rfl name kind).2.2.2
  cases mark : typed.result.object.mark.kind with
  | integer =>
    rw [mark] at finish
    obtain ⟨value, read, rfl⟩ := Option.map_eq_some_iff.mp finish
    have raw := checkedIntegerRead (file := file) read
    exact (integerSites .allElements (file := file) bounded ((Grammar.recognizes _ bounded).mp raw)).closed frame
  | boolean =>
    rw [mark] at finish
    obtain ⟨value, read, rfl⟩ := Option.map_eq_some_iff.mp finish
    obtain ⟨condition, original, same⟩ := (Grammar.recognizes _ bounded).mp (checkedBooleanRead read)
    have result := (conditionSites .allElements bounded original).closed frame
    rw [same] at result
    exact result

/-- The positive native declaration walk and its semantic rows share the
same states. Each successful object advances the cursor and preserves the
closed package frame used to check the next declaration. -/
theorem packageLocalsClosed {file : OriginalFile} {length reader cells base h catalog start final before rows bound prior ctx}
    (size : ValidText file.prefixBytes)
    (walk : LocalsAt (ordinaryCalls file length reader cells base) file.prefixBytes h catalog start final)
    (declarations : PackagePhysical.LocalDeclarations file bound (ordinaryCalls file length reader cells base)
      h catalog prior ctx start before rows final)
    (fields : ObjectFields file.prefixBytes h.signature.info start.frame)
    (earlier : ∀ state ∈ h.signature.info.states, state.name.first < start.frame.position) :
    ∀ d ∈ rows, ClosedDeclaration d := by
  induction walk generalizing before rows with
  | done s opened =>
    cases declarations with
    | done => simp
    | step unopened _ _ _ => exact False.elim (opened unopened)
  | step s final opening _ advance _ ih =>
    cases declarations with
    | done opened => exact False.elim (opened opening)
    | step _ parsed _ rest =>
      obtain ⟨r, backing, original⟩ := parsed
      have live := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advance)
      have next := local_object_domain size fields earlier live
      exact List.forall_mem_cons.mpr ⟨packageLocalClosed fields.closed original,
        ih rest next (fun state member => Nat.lt_trans (earlier state member) advance)⟩

end Silver.ScalarFunctions.Occurrence.Mixed.Executable
