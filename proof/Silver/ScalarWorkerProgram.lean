module

public import Silver.ScalarWorkerActions
public import Silver.ScalarWorkerSafety

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission.Prefix
open Compose Compose.Expressions PackageBindings ApplicationUnits ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageNames ApplicationPackageRoutineSources
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open MainPhysical.Application

variable {ctx : CurrentTools.Context} {sources : Bundle}
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- Only body spans and effects may change as we install the protected
actions. All four signatures still denote the original formal slices. -/
theorem declared_routine (r : Prefix ctx sources) (index : Nat) :
    routineDeclaration (r.protectedBody.info.routineAt index) =
      routineDeclaration (r.signature.info.routineAt index) := by
  have project (rows : List Routine) : routineDeclaration (rows.getD (index - 1) {}) =
      (rows.map routineDeclaration).getD (index - 1) (routineDeclaration {}) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases rows[index - 1]? <;> rfl
  simp only [Metadata.routineAt, project, r.declarationTables.routines]

theorem preserved (r : Prefix ctx sources) (index : Nat) :
    (r.protectedBody.info.routineAt index).signature r.protectedBody.info =
      (r.signature.info.routineAt index).signature r.signature.info := by
  rw [signature_of_declarations r.declarationTables.parameters, ← declaration_signature,
    r.declared_routine, declaration_signature]

structure Interfaces (info : Metadata) : Prop where
  procedures : ∀ id, 0 < id → id ≤ 3 → (info.routineAt id).kind = .procedure
  feed : (info.routineAt 1).signature info = .procedure feedSignature
  take : (info.routineAt 2).signature info = .procedure takeSignature
  publish : (info.routineAt 3).signature info = .procedure publishSignature
  function : (info.routineAt 4).signature info = .function computeSignature

private theorem specified {text info} (read : signatures text info = true) : Interfaces info := by
  simp only [signatures, Bool.and_eq_true, decide_eq_true_eq, List.all_cons,
    List.all_nil, and_true] at read
  obtain ⟨⟨⟨⟨⟨⟨_, empty⟩, f, g, h⟩, kind⟩, output⟩, _⟩, result⟩ := read
  simp only [slot, Bool.and_eq_true, decide_eq_true_eq] at f g h
  obtain ⟨⟨⟨⟨⟨⟨⟨feed, _⟩, first⟩, one⟩, mode⟩, arg⟩, _⟩, full⟩ := f
  obtain ⟨⟨⟨⟨⟨⟨⟨take, _⟩, second⟩, single⟩, input⟩, param⟩, _⟩, domain⟩ := g
  obtain ⟨⟨⟨⟨⟨⟨⟨publish, _⟩, third⟩, count⟩, _⟩, ty⟩, _⟩, bounds⟩ := h
  refine ⟨?_, ?_, ?_, ?_, FunctionSource.signature kind third count ty bounds output result⟩
  · intro id pos limit
    rcases show id = 1 ∨ id = 2 ∨ id = 3 by omega with rfl | rfl | rfl
    · exact feed
    · exact take
    · exact publish
  · simp [Routine.signature, feed, Routine.formals, empty, feedSignature]
  · simp [Routine.signature, take, Routine.formals, one, first, Formal.semantic, mode,
      Formal.domain, arg, full, takeSignature, integer]
  · simp [Routine.signature, publish, Routine.formals, single, second, Formal.semantic,
      input, Formal.domain, param, domain, publishSignature, integer]

theorem interfaces (r : Prefix ctx sources) : Interfaces r.protectedBody.info := by
  have spec := specified r.roles
  refine ⟨?_, (r.preserved 1).trans spec.feed, (r.preserved 2).trans spec.take,
    (r.preserved 3).trans spec.publish, (r.preserved 4).trans spec.function⟩
  intro id positive bounded
  have kept := congrArg Routine.kind (r.declared_routine id)
  change (r.protectedBody.info.routineAt id).kind = (r.signature.info.routineAt id).kind at kept
  exact kept.trans (spec.procedures id positive bounded)

def guard (r : Prefix ctx sources) := cell (sources.prefix .packageBody) r.completed.info

theorem binding (r : Prefix ctx sources) :
    let text := sources.prefix .packageBody
    let info := r.completed.info
    sameName (metadataText text) (info.stateAt r.guard).name (barrier text info) = true ∧
    sameName (metadataText text) (barrier text info) (info.parameterAt 1).bodyName = false ∧
    1 ≤ r.guard ∧ r.guard ≤ info.protectedStateCount ∧
    ⟨.boolean r.guard, .boolean, .boolean (info.stateAt r.guard).booleanInitial⟩ ∈ r.spec.info.stateSchema := by
  have checked := r.checked
  simp only [actions, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at checked
  obtain ⟨⟨⟨_, positive, bound⟩, kind⟩, visible⟩ := checked
  have positive : 1 ≤ r.guard := positive
  have bounded : r.guard ≤ r.completed.info.states.length := lookupFrom_bound _ _ _ _
  refine ⟨lookupFrom_found (Nat.ne_of_gt positive), visible, positive, bound, ?_⟩
  rw [← state_schema_equal (r.tables.1.trans r.states)]
  refine List.mem_map.mpr ⟨r.guard - 1, List.mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel positive]
  change (r.completed.info.stateAt r.guard).kind = .boolean at kind
  simp only [StateDeclaration.semantic, kind]

variable {r : Prefix ctx sources}

/-- This instance retains the interpreter and checks of the ordinary
completion following the protected footer, with no ambient callable. -/
structure Function (t : r.Table) where
  compute : Computation
  signature : compute.signature = computeSignature
  checked : compute.Checked
  original : FunctionSource.Original ctx.physical.toPhysicalWorkers (.packed sources .packageBody)
    r.calls r.locals (sources.prefix .packageSpecification) r.spec [] r.protectedBody.globals
    r.protectedBody.info t.functions t.library r.completed compute

theorem Table.function (t : r.Table) : Nonempty (Function t) := by
  have checked := r.checked
  simp only [actions, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, block⟩, _⟩, closed⟩, _⟩, reads⟩, writes⟩, calls⟩, lock⟩, _⟩, _⟩, _⟩, _⟩ := checked
  have ordinary := FunctionSource.not_selected r.completed_three r.ordinary r.done block closed
  have schema : r.protectedBody.info.stateSchema.Valid := by rw [state_schema_equal r.states]; exact r.schema
  obtain ⟨f, signature, valid, original⟩ := FunctionSource.read
    (.direct r.first r.entered r.declared) r.present
    (specification_prefix_valid sources r.valid .packageSpecification)
    (specification_seed_typed sources r.valid.1) ctx.physical
    (file := .packed sources .packageBody) r.valid
    (specification_prefix_valid sources r.valid .packageBody)
    r.outer_sources.2 schema t.ready t.noLocals r.outer_sources.1 r.completed_three r.count
    r.interfaces.procedures r.interfaces.function ordinary r.ordinary r.done reads writes calls lock
  exact ⟨f, signature, valid, original⟩

theorem Table.slot (t : r.Table) (id : Nat) (positive : 0 < id) (bound : id ≤ 3) :
    ∃ body, lookupRoutine t.operations id = some body ∧
      body.signature = (r.protectedBody.info.routineAt id).signature r.protectedBody.info := by
  have length := t.count.trans r.count
  have inside : id - 1 < t.operations.length := by omega
  have found : lookupRoutine t.operations id = some t.operations[id - 1] := by
    simp only [lookupRoutine, Nat.ne_of_gt positive, ↓reduceIte, List.getElem?_eq_getElem inside]
  exact ⟨_, found, (t.signature_effects found).1⟩

variable {t : r.Table}

def Function.program (f : Function t) (first : Bool) : Program :=
  ⟨r.spec.info.stateSchema, t.operations, r.guard, f.compute, first⟩

theorem Function.safe (f : Function t) (first : Bool) : Safety (f.program first) := by
  apply Program.Checked.safety
  obtain ⟨a, one, feed⟩ := t.slot 1 (by decide) (by decide)
  obtain ⟨b, two, take⟩ := t.slot 2 (by decide) (by decide)
  obtain ⟨c, three, publish⟩ := t.slot 3 (by decide) (by decide)
  exact ⟨r.schema, t.checked, ⟨_, r.binding.2.2.2.2⟩, ⟨a, one, feed.trans r.interfaces.feed⟩,
    ⟨b, two, take.trans r.interfaces.take⟩, ⟨c, three, publish.trans r.interfaces.publish⟩,
    f.signature, f.checked⟩

end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission.Prefix
