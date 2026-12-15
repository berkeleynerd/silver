module

public import Silver.ScalarControlPackageMaskWidth
public import Silver.ScalarControlPackageOutputSource
public import Silver.ScalarControlPackageInstalled

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Compose Compose.Expressions Predicate Packages PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageFrames ApplicationPackageDeclarations ApplicationPackageRoutineSources ApplicationPackageObjectRows
open ApplicationPackageFrameLayout ApplicationPackageInitializers ApplicationPackageExportRows
open ExpressionFunctions ExpressionFunctions.PackageNative Initializers

/-- The footer seen by Package_Completion_At writes the physical cursor
and fixed-width masks into the matched declaration. -/
theorem ordinary_installed_domain {file : OriginalFile} {length reader cells base globals info locals s returned arm}
    (valid : file.Valid) (size : ValidText file.prefixBytes) (framed : ReaderFrame file.prefixBytes globals)
    (room : info.completed < info.routines.length) (frame : Frame file (packageHeader file.prefixBytes globals info) s)
    (localRead : let c := ordinaryCalls file length reader cells base; let h := packageHeader file.prefixBytes globals info
      enteredLocals c file.prefixBytes h h.catalog {frame := h.frame} = some locals)
    (outputRead : let c := ordinaryCalls file length reader cells base; let h := packageHeader file.prefixBytes globals info
      installOutputs c file.prefixBytes h h.catalog (begun c file.prefixBytes locals) = some s)
    (ret : let c := ordinaryCalls file length reader cells base; let h := packageHeader file.prefixBytes globals info
      checkedReturn c file.prefixBytes h.catalog h (completionContextOf c.primitives s (decide (h.item.kind = .procedure))) (bodyScan c file.prefixBytes h h.catalog s) = some returned)
    (endRead : checkedEnding (ordinaryCalls file length reader cells base) file.prefixBytes globals
      (packageHeader file.prefixBytes globals info) returned = some arm) :
    let out := arm.install (packageHeader file.prefixBytes globals info) globals
    out.info.Typed ∧ globals.position < arm.following ∧ arm.following ≤ file.prefixBytes.length + 1 := by
  let h := packageHeader file.prefixBytes globals info
  let c := ordinaryCalls file length reader cells base
  have returnedRead : checkedReturn c file.prefixBytes h.catalog h (bodyContext h s) (scanned file h s) = some returned := ret
  have localWidth := locals_width (enteredLocals_source localRead) List.length_replicate
  have outputWidth := installed_width outputRead (show (begun c file.prefixBytes locals).reads.length = maxStates from localWidth)
  have present := (ending_includes frame.typed.2.2.2.2.1 returnedRead endRead).1
  have mask := return_width returnedRead (scanned_width valid frame outputWidth present)
  have returnedCallees := return_callee_width returnedRead (scanned_callee_width valid frame present)
  obtain ⟨forward, named, stored⟩ := checkedEnding_source endRead
  let last := c.primitives.nameAfter file.prefixBytes (c.primitives.skipAt file.prefixBytes
    (c.primitives.takeToken file.prefixBytes returned.scan.position (.word "end")))
  let pos := fixedAfter file.prefixBytes last ";" false
  have position : arm.following = pos := congrArg ArmResult.following stored
  have bounded : arm.following ≤ file.prefixBytes.length + 1 := position ▸ fixedAfter_result_bound _ last ";" false (by decide)
  have signed := readSignature_tables file.prefixBytes globals info
  have index : h.index ≤ maxRoutines := by
    have total : (readSignature file.prefixBytes globals info true).info.routines.length ≤ maxRoutines :=
      frame.typed.2.2.2.2.2.1
    rw [signed.lengths.2] at total
    exact Nat.le_trans (Nat.succ_le_of_lt room) total
  have reads : arm.reads.length = returned.reads.length := congrArg (fun a : ArmResult => a.reads.length) stored
  have writes : arm.writes.length = returned.writes.length := congrArg (fun a : ArmResult => a.writes.length) stored
  have callees : arm.directCallees.length = returned.directCallees.length :=
    congrArg (fun a : ArmResult => a.directCallees.length) stored
  have domain := arm.installed_domain h globals size framed frame.typed (MetadataTypes.routine_at frame.typed h.index)
    index bounded (reads.trans mask.1) (writes.trans mask.2) (callees.trans returnedCallees)
  exact ⟨domain.2, position ▸ forward, bounded⟩

/-- An ordinary completion preserves the previously established declaration
history. Its successor type and cursor bounds come from the native row,
including the routine's optional return and the closing semicolon. -/
theorem ordinary_history {file : OriginalFile} {specText constants globals info expression length reader cells base}
    (valid : file.Valid) (size : ValidText file.prefixBytes)
    (history : RoutineFrameFacts specText constants file.prefixBytes globals info)
    (ordinary : ¬PackageNative.selected file.prefixBytes (packageHeader file.prefixBytes globals info))
    (success : (run expression (ordinaryCalls file length reader cells base) file.prefixBytes globals info).globals.position ≠ 0)
    (frames : let h := packageHeader file.prefixBytes globals info; let c := ordinaryCalls file length reader cells base
      ∀ locals s, enteredLocals c file.prefixBytes h h.catalog {frame := h.frame} = some locals →
        installOutputs c file.prefixBytes h h.catalog (begun c file.prefixBytes locals) = some s →
        c.primitives.validState file.prefixBytes s.frame = true → Frame file h s) :
    let out := run expression (ordinaryCalls file length reader cells base) file.prefixBytes globals info
    RoutineFrameFacts specText constants file.prefixBytes out.globals out.info := by
  let h := packageHeader file.prefixBytes globals info
  let c := ordinaryCalls file length reader cells base
  obtain ⟨arm, localState, s, returned, declarations, outputs, checked, ret, ending, installed⟩ := ordinary_completion ordinary success
  obtain ⟨_, _, sameStates, tables, _⟩ := accepted_tables success
  have room := (accepted_arm success).1
  obtain ⟨typed, forward, bounded⟩ := ordinary_installed_domain valid size history.framed room (frames localState s declarations outputs checked)
    declarations outputs ret ending
  let out := arm.install h globals
  rw [installed] at tables sameStates ⊢
  have retained := congrArg Metadata.exports (readSignature_exec file.prefixBytes globals info true).retains_fields
  have sameExports : out.info.exports = info.exports := retained
  refine ⟨history.framed.at_position bounded, typed,
    ⟨history.tables.dynamicFirst, history.tables.names, history.tables.arrayNames⟩, ?_, ?_,
    Nat.lt_trans history.separated forward, ?_, ?_, ?_, history.declared.of_declarations tables.declared tables.routineDeclarations,
    history.interfaces.of_declarations tables.declared tables.routineDeclarations, ?_⟩
  · rw [sameStates]
    exact ⟨reframe history.initial.order rfl rfl (Nat.le_of_lt forward),
      fun state member => Nat.lt_trans (history.initial.statesBefore state member) forward, history.initial.scalarFields⟩
  · change GlobalScalarOrigins _ out.info.states globals.scalarNames
    rw [sameStates]
    exact history.origin
  · rw [sameStates]
    exact history.declarations
  · rw [sameStates]
    exact history.clear
  · rw [sameStates]
    exact history.bounds
  · change ∀ item ∈ out.info.exports, item.name.first < out.globals.position
    rw [sameExports]
    exact fun item member => Nat.lt_trans (history.exports item member) forward

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
