module

public import Silver.StaticTaskReader
public import Silver.StaticTaskSourceSafety

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks
open Compose PackageBindings ApplicationUnits ApplicationPackageNames ApplicationPackageDeclarations
open ApplicationAdmission ApplicationPackageBodies ScalarFunctions ScalarFunctions.Occurrence
open ScalarFunctions.Initializers MainPhysical.Application
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

/-- The sole visible context item is the task-bearing package. A null statement
is the entire Main body. As with the native helper, zero is a sticky failure. -/
def taskMain (text : Source) (start : Nat) (unitName : NameSpan) : NameSpan :=
  let first := skipAt text (tokenAfter text start (.word "with"))
  let last := nameAfter text first
  if !sameName (metadataText text) ⟨first, last⟩ unitName then {} else
  let p := tokenAfter text last (.symbol ";")
  let entry := skipAt text (tokenAfter text p (.word "procedure"))
  let after := tokenAfter text entry (.word "main")
  let p := sparkPragmaAfter text (tokenAfter text after (.word "is"))
  let p := tokenAfter text (tokenAfter text (tokenAfter text p (.word "begin"))
    (.word "null")) (.symbol ";")
  let p := tokenAfter text (tokenAfter text (tokenAfter text p (.word "end"))
    (.word "main")) (.symbol ";")
  if skipAt text p = text.length + 1 then ⟨entry, after⟩ else {}

def targeted (workers : List Reader.Worker) (count : Nat) : Bool :=
  (List.range count).all fun index => workers.any fun w => w.target == index + 1

theorem targeted_all {workers count} (found : targeted workers count = true)
    (id : Nat) (positive : 0 < id) (bounded : id ≤ count) :
    ∃ i : Fin workers.length, (workers.get i).target = id := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  have occurs := List.all_eq_true.mp found j (List.mem_range.mpr bounded)
  obtain ⟨w, member, eq⟩ := List.any_eq_true.mp occurs
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp member
  exact ⟨i, beq_iff_eq.mp eq⟩

variable {ctx : CurrentTools.Context} {sources : Bundle}

def OriginalPrefix.names (r : OriginalPrefix ctx sources) :=
  Reader.declarations (sources.prefix .packageSpecification) r.spec.exports.position r.spec.info

def OriginalPrefix.workers (r : OriginalPrefix ctx sources) :=
  Reader.completions (sources.prefix .packageBody) r.completed.globals.position r.completed.info r.names

def OriginalPrefix.mainName (r : OriginalPrefix ctx sources) :=
  taskMain (sources.pool.take sources.used) (sources.units .mainBody).first
    ⟨r.completed.info.nameFirst, r.completed.info.nameAfter⟩

def OriginalPrefix.finalInfo (r : OriginalPrefix ctx sources) : Metadata :=
  {r.completed.info with mainName := r.mainName}

/-- The result preserves the exact cursor and metadata at each suffix.
No successful reading of a fictitious task-free package is involved. -/
structure Inventory (ctx : CurrentTools.Context) (sources : Bundle) where
  original : OriginalPrefix ctx sources
  declared : original.names ≠ []
  present : original.workers ≠ []
  called : targeted original.workers original.completed.info.protectedRoutineCount = true
  layout : original.finalInfo.units = sources.units
  main : hasMainDeclaration ⟨1, sources.pool.take sources.used⟩ original.finalInfo = true
  final : completeMetadata ⟨1, sources.pool.take sources.used⟩ original.finalInfo = true

def finalize (r : OriginalPrefix ctx sources) (declared : r.names ≠ []) :
    Option (Inventory ctx sources) :=
  let text := metadataText (sources.pool.take sources.used)
  if present : r.workers = [] then none else
  if called : targeted r.workers r.completed.info.protectedRoutineCount then
    if layout : unitsEqual r.finalInfo.units sources.units then
      if main : hasMainDeclaration text r.finalInfo then
        if final : completeMetadata text r.finalInfo then
          some ⟨r, declared, present, called, (unitsEqual_iff ..).mp layout, main, final⟩
        else none
      else none
    else none
  else none

/-- All branches are computations over the input. The retained equations
supply the original execution to the universal safety theorem. -/
def inspect (ctx : CurrentTools.Context) (sources : Bundle) (bounded : sources.Representable) :
    Option (Inventory ctx sources) := do
  if layout : sources.Layout then
    let input := sources.pool.take sources.used
    unless ctx.imports.allowedSource input do return ← none
    let _ ← chargeUnits (ctx.callbacks sources bounded) sources originalKinds maxConcatenations
    let specText := sources.prefix .packageSpecification
    let impl := sources.prefix .packageBody
    let start := (sources.units .packageBody).first
    let reader := ctx.booleans.condition
    match entered : specificationStart (modelSpecificationCalls reader) specText
        {units := sources.units} with
    | .returned _ => none
    | .loop first =>
      if !ApplicationPackageFrames.stateValid specText first.exports then none else
      let spec := Specification.read reader specText first.exports first.info
      if present : spec.exports.position = 0 then none else
      let ds := Reader.declarations specText spec.exports.position spec.info
      if declared : ds = [] then none else
      if bodyState : ApplicationPackageFrames.stateValid impl spec.exports then
        if (Names.readContext impl start).after != start then none else
        let calls := PackageReaders.unitCalls (.packed sources .packageBody) (bodyLength bounded)
          reader ctx.imports.cells ctx.imports.ordinary
        match started : startUnit calls impl spec.exports spec.info with
        | .returned _ => none
        | .continued outer =>
          if !ApplicationPackageFrames.stateValid impl outer.globals then none else
          let completed := BodyFrame.readBody
            (Completion.step (MainPhysical.expression (.packed sources .packageBody))
              (PackageReaders.completionCalls (.packed sources .packageBody) (bodyLength bounded)
                reader ctx.imports.cells ctx.imports.ordinary))
            impl outer.globals outer.info
          if closed : completed.globals.position = 0 then none else
          if complete : completeMetadata ⟨1, input⟩ completed.info then
            finalize ⟨⟨bounded, layout⟩, first, spec, outer, completed, entered, rfl, present,
              (Reader.declarations_shape declared).1, bodyState, started, rfl, closed, complete⟩ declared
          else none
      else none
  else none

namespace Inventory
variable (a : Inventory ctx sources)

def worker := a.original.workers.get

theorem order : a.original.workers.map Reader.Worker.declaration = a.original.names :=
  (Reader.completions_sound a.present).1

theorem count : a.original.workers.length = 1 ∨ a.original.workers.length = 2 := by
  have same := congrArg List.length a.order
  rw [List.length_map] at same
  rw [same]
  exact (Reader.declarations_shape a.declared).2.2.1

theorem named (i : Fin a.original.workers.length) :
    validName ⟨1, sources.prefix .packageSpecification⟩ (a.worker i).declaration = true := by
  have member : (a.worker i).declaration ∈ a.original.names := by
    rw [← a.order]
    exact List.mem_map.mpr ⟨_, List.get_mem _ i, rfl⟩
  have allowed := (Reader.declarations_shape a.declared).2.2.2.1 _ member
  simp only [Reader.allowed, Bool.and_eq_true] at allowed
  exact allowed.1.1.1.1

theorem resolved (i : Fin a.original.workers.length) :
    Resolved ⟨1, sources.prefix .packageBody⟩ a.original.completed.info
      (a.worker i).objectName (a.worker i).operationName (a.worker i).target := by
  obtain ⟨lo, hi, kind, arity, op, owner⟩ :=
    (Reader.completions_sound a.present).2 _ (List.get_mem _ i)
  exact ⟨lo, hi, kind, arity, op, owner⟩

theorem safety :
    Nonempty (a.original.Safety (fun i => (a.worker i).objectName)
      (fun i => (a.worker i).operationName) (fun i => (a.worker i).target)) :=
  a.original.safety (by have := a.count; omega) _ _ _ a.resolved

end Inventory
end Silver.Packages.ProtectedObjects.StaticTasks
