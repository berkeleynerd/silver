module

public import Silver.ProtectedActionInventory
public import Silver.ProtectedActionNonblocking
public import Silver.ProtectedOrdinaryInventory

@[expose] public section

namespace Silver.Packages.ProtectedObjects
open ApplicationPackageInitializers
open ScalarFunctions ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence hiding Body
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Occurrence.Mixed.PackageBody (Body)

/-- The two dispatch interfaces actually used by getters and procedures. -/
structure KeepsActions (old next : RoutineLibrary) : Prop where
  count : old.environment.signatures.length ≤ next.environment.signatures.length
  summaries : old.effects <+: next.effects
  getters : ∀ id, id ≤ old.environment.signatures.length →
    next.environment.functions id = old.environment.functions id
  procedures : ∀ id, id ≤ old.environment.signatures.length →
    next.procedureAt id = old.procedureAt id

namespace KeepsActions

theorem refl (lib : RoutineLibrary) : KeepsActions lib lib :=
  ⟨Nat.le_refl _, List.prefix_refl _, fun _ _ => rfl, fun _ _ => rfl⟩

theorem trans {a b c} (ab : KeepsActions a b) (bc : KeepsActions b c) : KeepsActions a c :=
  ⟨Nat.le_trans ab.count bc.count, ab.summaries.trans bc.summaries,
    fun id bound => (bc.getters id (Nat.le_trans bound ab.count)).trans (ab.getters id bound),
    fun id bound => (bc.procedures id (Nat.le_trans bound ab.count)).trans (ab.procedures id bound)⟩

theorem block (lib : RoutineLibrary) (schema : StateSchema) (body : Body) :
    KeepsActions lib (body.extend schema lib) := by
  refine ⟨?_, ⟨[⟨body.signature, body.effects⟩], rfl⟩, fun _ old => (body.extend_previous schema lib old).1,
    fun _ old => body.extend_keeps_entry schema lib old⟩
  simp [Body.extend]

theorem expression (lib : RoutineLibrary) (schema : StateSchema) (f : PackageFunction) :
    KeepsActions lib (f.extend schema lib) := by
  refine ⟨?_, ⟨[⟨.function f.signature, f.effects⟩], rfl⟩, ?_, ?_⟩
  · simp [PackageFunction.extend]
  · intro id old
    funext globals args
    exact (f.extend_previous schema lib old .static globals args).1
  · intro id old
    have apart : id ≠ lib.environment.signatures.length + 1 := by omega
    simp only [PackageFunction.extend, RoutineLibrary.nextProcedure, apart, ↓reduceIte]

end KeepsActions

/-- Both kinds of ordinary completion preserve every protected dispatch
slot. This includes expression functions that extend the shared ordinal table. -/
theorem OrdinaryRuntime.LibraryRow.keepsActions {workers file calls decl text spec seeds row p lib nextP next}
    (source : OrdinaryRuntime.LibraryRow workers file calls decl text spec seeds row p lib nextP next) : KeepsActions lib next := by
  have selected := source.source
  dsimp only at selected
  split at selected
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, installed, _⟩ := selected
    rw [installed]
    exact KeepsActions.expression ..
  · obtain ⟨_, _, _, installed, _⟩ := selected
    rw [installed]
    exact KeepsActions.block ..

theorem OrdinaryRuntime.Inventory.keepsActions {workers file calls decl text spec seeds p lib rows finalP final checks}
    (inventory : OrdinaryRuntime.Inventory workers file calls decl text spec seeds p lib rows finalP final checks) :
    KeepsActions lib final := by
  induction inventory with
  | nil => exact .refl _
  | cons head _ rest => exact head.toLibraryRow.keepsActions.trans rest

namespace ActionRuntime

def summary (body : Body) : RoutineEffects := ⟨body.signature, body.effects⟩

/-- A slot refers to the actual adapter installed by the completion,
including its original component schema, even after adding ordinary state. -/
structure Slot (lib : RoutineLibrary) (components : StateSchema) (id : Nat) (body : Body) : Prop where
  active : id ≤ lib.environment.signatures.length
  procedure : lib.procedureAt id = body.procedureEntry components
  getter : ∀ signature, body.signature = .function signature → ∀ frame args,
    lib.environment.functions id frame args = (body.total components .static frame args).2.outputs.headD (.integer 0)

theorem Slot.install (lib : RoutineLibrary) (components : StateSchema) (body : Body) :
    Slot (body.extend components lib) components (lib.environment.signatures.length + 1) body := by
  refine ⟨?_, body.extend_entry components lib, ?_⟩
  · simp [Body.extend]
  · intro signature kind frame args
    simp only [Body.extend, ↓reduceIte, kind]

theorem Slot.keep {lib next components id body} (slot : Slot lib components id body)
    (retained : KeepsActions lib next) : Slot next components id body :=
  ⟨Nat.le_trans slot.active retained.count, (retained.procedures id slot.active).trans slot.procedure,
    fun sig kind frame args => by rw [retained.getters id slot.active, slot.getter sig kind]⟩

/-- The very same physical row and installation give the operation code,
its check list, and the body called at this slot. -/
structure FromRow (file : OriginalFile) (calls : Completion.Calls) (decl : OrdinaryCalls)
    (text : Silver.Source) (spec : ApplicationAdmission.SpecificationResult) (seeds : List ConstantSeed)
    (row : BodyFrame.OperationRow) (body : Body) (checks : List Predicate.Check) : Prop where
  original : ∃ (i : Installation) (env : Statements.Environment),
    i.Original file calls decl row text spec seeds env ∧ actionCode i.code = true ∧
    i.checks file calls row text spec seeds env = some checks ∧
    body = i.body file calls (packageHeader file.prefixBytes row.before row.info) seeds env row.result

/-- Traverse the exact retained inventory once. Offsets start at the incoming
prefix length. The same one-based slots survive all subsequent installations. -/
theorem Inventory.associate {file calls decl text spec seeds p lib rows finalP final checks}
    (inventory : Inventory file calls decl text spec seeds p lib rows finalP final checks)
    {components : StateSchema}
    (same : ∀ row ∈ rows, row.info.stateSchema = components)
    (closed : ∀ row ∈ rows, ∀ (i : Installation) env,
      i.Original file calls decl row text spec seeds env → actionCode i.code = true) :
    KeepsActions lib final ∧ ∃ (operations : List Body) (groups : List (List Predicate.Check)),
      operations.length = rows.length ∧ groups.length = rows.length ∧ groups.flatten = checks ∧
      final.effects = lib.effects ++ operations.map summary ∧
      ∀ k body, operations[k]? = some body →
        CheckedAction components body ∧ Slot final components (lib.environment.signatures.length + k + 1) body ∧
        ∃ row group, rows[k]? = some row ∧ groups[k]? = some group ∧
          FromRow file calls decl text spec seeds row body group := by
  induction inventory with
  | nil => exact ⟨.refl _, [], [], rfl, rfl, rfl, by simp, by simp⟩
  | @cons p lib row rows finalP final checks rest i source checked recorded _ ih =>
    let b := i.body file calls (packageHeader file.prefixBytes row.before row.info) seeds
      ⟨p, ScalarProcedures.LocalTable.empty, lib⟩ row.result
    let next := i.nextLibrary file calls row seeds p lib
    obtain ⟨kept, tail, groups, count, groupCount, collected, effects, slots⟩ := ih (fun r member => same r (List.mem_cons_of_mem _ member))
      (fun r member => closed r (List.mem_cons_of_mem _ member))
    have schema := same row List.mem_cons_self
    have start : Slot next components (lib.environment.signatures.length + 1) b :=
      by rw [← schema]; exact Slot.install lib row.info.stateSchema b
    refine ⟨(KeepsActions.block lib row.info.stateSchema b).trans kept, b :: tail, checks :: groups,
      congrArg Nat.succ count, congrArg Nat.succ groupCount, by rw [List.flatten_cons, collected], ?_, ?_⟩
    · change final.effects = lib.effects ++ summary b :: tail.map summary
      change final.effects = (lib.effects ++ [summary b]) ++ tail.map summary at effects
      rw [effects, List.append_assoc]
      rfl
    intro k body found
    cases k with
    | zero =>
      cases Option.some.inj found
      exact ⟨schema ▸ checked, start.keep kept, row, checks, rfl, rfl,
        ⟨⟨i, _, source, closed row List.mem_cons_self i _ source, recorded, rfl⟩⟩⟩
    | succ k =>
      obtain ⟨safe, installed, r, group, read, groupAt, origin⟩ := slots k body found
      have countNext : next.environment.signatures.length = lib.environment.signatures.length + 1 := by
        change (lib.environment.signatures ++ [b.signature]).length = _
        simp
      change Slot final components (next.environment.signatures.length + k + 1) body at installed
      rw [countNext, Nat.add_right_comm _ 1 k, Nat.add_assoc] at installed
      exact ⟨safe, installed, r, group, read, groupAt, origin⟩

end ActionRuntime
end Silver.Packages.ProtectedObjects
