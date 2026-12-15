module

public import Silver.ScalarProcedureCallNativeSuccessor
public import Silver.ScalarCallReadEffectWatch

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Compose Predicate PackageBindings Packages ApplicationPackages ScalarReadEffects ProcedureCall

def cellWatch (ctx : ParseContext) : Cell → WatchedObject
  | .integer i =>
    let binding := ScalarExpression.binding ctx.scalarNames i
    some (⟨binding.first, binding.after⟩, .integer)
  | .boolean i =>
    let binding := BooleanBindings.binding ctx.booleanNames i
    some (⟨binding.first, binding.after⟩, .boolean)

theorem WritableAt.identity {s : Site} {f row} (source : WritableAt s f row) :
    row.object = cellWatch s.ctx (ScalarProcedures.targetCell (procedureTargetIdentity s.ctx row.target)) := by
  rw [source.object]
  have present := source.object ▸ source.present
  by_cases scalar : row.target.scalar = 0
  · by_cases flag : row.target.flag = 0
    · simp [watched, source.accepted, scalar, flag] at present
    · simp [watched, source.accepted, scalar, flag, procedureTargetIdentity, ScalarProcedures.targetCell, cellWatch]
  · simp [watched, source.accepted, scalar, procedureTargetIdentity, ScalarProcedures.targetCell, cellWatch]

theorem SlotAt.output {file} {s : Sources file} {c f row target} (source : SlotAt s c f row)
    (output : slotOutput c f row = some target) :
    WritableAt c f row ∧ target = procedureTargetIdentity c.ctx row.target := by
  unfold slotOutput at output
  split at output
  · contradiction
  · rename_i writable
    obtain ⟨positive, object, physical⟩ := writable_row writable (source.physical ▸ source.present)
    have result : WritableAt c f row := by
      rw [source.physical.trans physical]
      exact ⟨object, rfl, rfl, rfl, positive⟩
    exact ⟨result, (Option.some.inj output).symm⟩

theorem SlotAt.copy {file} {s : Sources file} {c f row t} (input : slotInput s c f row = some (.inputOutput t)) :
    f.mode = .inputOutput ∧ slotOutput c f row = some t := by
  cases mode : f.mode with
  | input =>
    simp only [slotInput, mode] at input
    obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp input
    contradiction
  | output => simp [slotInput, mode] at input
  | inputOutput => simpa [slotInput, slotOutput, mode] using input

attribute [local irreducible] ReadEffects.complete originalArgument

theorem SlotAt.expression {file} {s : Sources file} {c f row first a} (source : SlotAt s c f row)
    (input : slotInput s c f row = some (.expression first a)) :
    f.mode = .input ∧ row.first = first ∧ originalArgument s c row.first f = some a ∧ row.object = none ∧
      row.reads = (ReadEffects.complete ⟨c.ctx, c.catalog, none⟩ a.value.term a.value.nested).stateReads := by
  cases mode : f.mode with
  | output | inputOutput => simp [slotInput, mode] at input
  | input =>
    simp only [slotInput, mode] at input
    obtain ⟨a', parsed, same⟩ := Option.map_eq_some_iff.mp input
    cases same
    obtain ⟨b, other, _, _, result⟩ := original_input s source.bounded mode (source.physical ▸ source.present)
    rw [parsed] at other
    cases Option.some.inj other
    have physical := source.physical.trans result
    exact ⟨rfl, rfl, parsed, congrArg Actual.object physical, congrArg Actual.reads physical⟩

theorem SlotAt.replay {file} {s : Sources file} {c f row a} (source : SlotAt s c f row)
    (parsed : originalArgument s c row.first f = some a) (watch : WatchedObject) :
    c.input (originalRead s) row.first f {NativeInput.ordinary with watch} =
      NativeInput.parsedResult ⟨c.ctx, c.catalog, watch⟩ a := by
  unfold originalArgument at parsed
  have proj : c.input (originalRead s) row.first f {NativeInput.ordinary with watch} =
    NativeInput.projected ⟨c.ctx, c.catalog, watch⟩
      (NativeInput.readAt file c.ctx c.catalog NativeInput.ordinary c.before.scan.facts
        (s.model [] c.ctx) (s.bodies c.catalog) (s.lengths [] c.ctx) (procedureInputFormal f) row.first) :=
    NativeInput.reached_projection (policy := {NativeInput.ordinary with watch}) source.bounded
  rw [parsed] at proj
  exact proj

theorem sibling_targets {file} {s : Sources file} {c : Invocation} {rows : Nat → Actual} {i j t u}
    (different : i ≠ j) (member : j ∈ c.slots) (guards : SlotGuards c.site (originalRead s) c.id c.after c.slots rows i)
    (left : SlotAt s c.site (c.parameter i) (rows i)) (right : SlotAt s c.site (c.parameter j) (rows j))
    (target : slotOutput c.site (c.parameter i) (rows i) = some t)
    (other : slotOutput c.site (c.parameter j) (rows j) = some u) :
    ScalarProcedures.targetCell t ≠ ScalarProcedures.targetCell u := by
  obtain ⟨l, rfl⟩ := left.output target
  obtain ⟨r, rfl⟩ := right.output other
  have excluded := (sibling_guards ..).mp ((guards.writable l.present).2 j member different)
  rw [ite_eq_left r.present, l.identity, r.identity] at excluded
  exact fun same => excluded (congrArg (cellWatch c.site.ctx) same)

/-- The positive alias tests exclude the writable declaration from the exact
mixed expression, including the written inputs of nested calls and their
transitive private-state summaries. A local uses the replay of the same term. -/
theorem sibling_expression {file} {s : Sources file} {c : Invocation} {rows : Nat → Actual} {i j t first a}
    (different : i ≠ j) (member : j ∈ c.slots) (guards : SlotGuards c.site (originalRead s) c.id c.after c.slots rows i)
    (left : SlotAt s c.site (c.parameter i) (rows i)) (right : SlotAt s c.site (c.parameter j) (rows j))
    (typed : c.site.catalog.library.Typed)
    (target : slotOutput c.site (c.parameter i) (rows i) = some t)
    (input : slotInput s c.site (c.parameter j) (rows j) = some (.expression first a)) :
    (ReadEffects.complete ⟨c.site.ctx, c.site.catalog, cellWatch c.site.ctx (ScalarProcedures.targetCell t)⟩
      a.value.term a.value.nested).watchedObject = false := by
  obtain ⟨l, rfl⟩ := left.output target
  obtain ⟨_, _, parsed, missing, mask⟩ := right.expression input
  have excluded := (sibling_guards ..).mp ((guards.writable l.present).2 j member different)
  simp only [missing, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at excluded
  rw [← l.identity]
  by_cases privateSlot : (rows i).state = 0
  · rw [ite_eq_right (not_not_intro privateSlot)] at excluded
    have replay := right.replay parsed (rows i).object
    exact (congrArg (fun v : NativeInput.Result => v.reads.watchedObject) replay).symm.trans excluded.2.2
  · rw [ite_eq_left privateSlot] at excluded
    have state := l.state
    unfold Site.privateId at state
    split at state
    · rename_i enabled
      have active := state ▸ privateSlot
      rcases typed with ⟨_, _, _, _, capacity, _⟩
      have watched := ReadEffects.complete_watched_eq_unwatched ⟨c.site.ctx, c.site.catalog, none⟩
        (rows i).object capacity active
        (enabled.elim Or.inl (fun routine => Or.inr (Or.inl routine))) a.value.term a.value.nested
      rw [← state, ← mask] at watched
      exact watched.trans excluded
    · exact False.elim (privateSlot state)

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
