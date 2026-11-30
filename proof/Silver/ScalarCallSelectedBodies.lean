module

public import Silver.ScalarCallSourceHeader
public import Silver.ScalarCallBodyDeclarations
public import Silver.ApplicationPackageCallsSemantics
public import Silver.PackageSummaryLibrarySafety

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open Packages PackageBindings

/-- Native argument association uses the physical slice belonging to the
selected declaration. Its semantic argument list has the same order. -/
def selectedSignature (catalog : Visibility.Catalog) (types : ArrayBindings.TypeEnvironment)
    (callee : Callee) : Signature :=
  let decl := sourceSignature catalog callee
  ⟨(List.range' decl.formalFirst decl.count).map (fun slot => Predicate.formalType (sourceFormal catalog callee slot) types),
    Predicate.resultType decl⟩

private theorem formalTypes_slots (catalog : FunctionBindings.Metadata) (types : ArrayBindings.TypeEnvironment)
    (first count : Nat) :
    Predicate.formalTypes catalog first count types =
      (List.range' first count).map fun slot => Predicate.formalType (FunctionBindings.parameter catalog slot) types := by
  induction count generalizing first with
  | zero => rfl
  | succ count ih => simp only [Predicate.formalTypes, List.range'_succ, List.map_cons, ih]

theorem local_selectedSignature (catalog : Visibility.Catalog) (types : ArrayBindings.TypeEnvironment) (id : Nat) :
    Predicate.signatureModel catalog.locals (FunctionBindings.signature catalog.locals id) types =
      selectedSignature catalog types (.localFunction id) := by
  simp only [selectedSignature, Predicate.signatureModel, sourceSignature, sourceFormal, formalTypes_slots]

theorem package_selectedSignature (catalog : Visibility.Catalog) (types : ArrayBindings.TypeEnvironment) (id : Nat)
    (function : (catalog.library.routineAt id).kind = .function) :
    (catalog.library.routineAt id).signature catalog.library = .function (selectedSignature catalog types (.packageFunction id)) := by
  have formal (p : PackageBindings.Formal) :
      Predicate.formalType (ApplicationPackageCalls.inputFormal p) types = p.domain := rfl
  simp only [Routine.signature, function, selectedSignature, sourceSignature, sourceFormal, Routine.formals,
    List.range'_eq_map_range, List.map_map, Function.comp_def, formal]
  rfl

theorem selectedSignature_arity (catalog : Visibility.Catalog) (types : ArrayBindings.TypeEnvironment) (callee : Callee) :
    (selectedSignature catalog types callee).formals.length = (sourceSignature catalog callee).count := by
  simp [selectedSignature]

theorem localFrom_signature (earlier : Environment) (first : Nat) (defs : List Definition) (id : Nat) :
    (localFrom earlier first defs id).map Body.signature = ScalarFunctions.lookup (defs.map Definition.signature) id := by
  induction defs generalizing earlier first id with
  | nil => cases id <;> rfl
  | cons head tail ih =>
    cases id with
    | zero => rfl
    | succ id =>
      cases id with
      | zero => rfl
      | succ id => exact ih (earlier.extend head) _ (id + 1)

/-- Read the callable body at its declaration index. Its environment contains
exactly the preceding checked definitions and their original effect summaries. -/
def summaryBody (entries : List SummaryRoutineEntry) (id first : Nat) (frame : Frame) : Option Body := do
  let entry ← Packages.lookupRoutine entries id
  let .function sig := entry.routine.definition.signature | none
  if entry.effects.writes.isEmpty then
    let earlier := buildSummaryLibrary (entries.take (id - 1))
    some (.ofPackage first sig earlier.environment entry.routine.definition (fun _ => frame))
  else none

/-- Keep the SPARK slot numbers attached to the source declaration. A
zero-formal package function may store zero as its physical first slot. -/
def selectedBodies (catalog : Visibility.Catalog) (defs : List Definition) (packages : List SummaryRoutineEntry)
    (frame : Frame) (callee : Callee) : Option Body :=
  let first := (sourceSignature catalog callee).formalFirst
  match callee with
  | .localFunction id => (localFrom .empty 1 defs id).map fun body => {body with firstFormal := first}
  | .packageFunction id => summaryBody packages id first frame

theorem selectedBodies_declarations (catalog : Visibility.Catalog) (defs : List Definition)
    (packages : List SummaryRoutineEntry) (first second : Frame) :
    SameDeclarations (selectedBodies catalog defs packages first) (selectedBodies catalog defs packages second) := by
  intro callee
  cases callee with
  | localFunction => rfl
  | packageFunction id =>
    cases found : Packages.lookupRoutine packages id with
    | none => simp [selectedBodies, summaryBody, found]
    | some entry =>
      cases kind : entry.routine.definition.signature with
      | procedure => simp [selectedBodies, summaryBody, found, kind]
      | function sig =>
        simp only [selectedBodies, summaryBody, found, Option.bind_eq_bind, Option.bind_some, kind]
        split <;> rfl

private theorem summary_safe_at {schema : StateSchema} {earlier : RoutineLibrary} {entries : List SummaryRoutineEntry}
    (safe : SummaryRoutinesSafeFrom schema earlier entries) {index : Nat} {entry : SummaryRoutineEntry}
    (found : entries[index]? = some entry) :
    entry.routine.definition.Safe schema (buildSummaryLibraryFrom earlier (entries.take index)).environment := by
  induction entries generalizing earlier index with
  | nil => simp at found
  | cons head tail ih =>
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      exact found ▸ safe.1
    | succ index =>
      exact ih safe.2 (by simpa only [List.getElem?_cons_succ] using found)

theorem selectedBodies_sound {catalog : Visibility.Catalog} {defs packages schema}
    (locals : DefinitionsChecked [] defs) (safe : SummaryRoutinesSafeFrom schema .empty packages)
    {frame : Frame} (fits : schema.Fits frame) {callee body}
    (selected : selectedBodies catalog defs packages frame callee = some body) (allowed : State → Prop) : body.Sound allowed := by
  cases callee with
  | localFunction id =>
    obtain ⟨original, found, rfl⟩ := Option.map_eq_some_iff.mp selected
    exact localFrom_sound Environment.empty_valid locals 1 id found allowed
  | packageFunction id =>
    obtain ⟨entry, found, picked⟩ := Option.bind_eq_some_iff.mp selected
    have positive := (Packages.lookupRoutine_before found).1
    have member : packages[id - 1]? = some entry := by
      simpa only [Packages.lookupRoutine, Nat.ne_of_gt positive, ↓reduceIte] using found
    have bodySafe := summary_safe_at safe member
    cases kind : entry.routine.definition.signature with
    | procedure => simp [kind] at picked
    | function signature =>
      simp only [kind] at picked
      split at picked
      · cases picked
        exact Body.ofPackage_sound _ kind bodySafe allowed (fun _ _ => fits)
      · contradiction

private theorem empty_effect_cells (info : Metadata) : info.effectCells emptyStateSet = [] := by
  have empty (index : Nat) : StateSet.get emptyStateSet index = false := by
    simp only [StateSet.get, emptyStateSet, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  simp [Metadata.effectCells, empty]

/-- The original Main catalogue and completion-order summaries determine the
body, every typed parameter slot and the result at the written head. -/
theorem HeaderAt.selected_body {text ctx catalog mask p kind header}
    (source : HeaderAt text ctx catalog mask p kind header)
    {defs packages types} (locals : Predicate.catalogSignatures catalog.locals types = defs.map Definition.signature)
    (summaries : packages.map SummaryRoutineEntry.summary = ApplicationPackageCalls.completedEnvironment catalog.library)
    (completed : catalog.library.completed ≤ catalog.library.routines.length) (frame : Frame) :
    ∃ body, selectedBodies catalog defs packages frame header.callee = some body ∧
      body.firstFormal = (sourceSignature catalog header.callee).formalFirst ∧
      body.signature = selectedSignature catalog types header.callee := by
  rcases header with ⟨callee, afterName, opened⟩
  cases callee with
  | localFunction id =>
    have active := head_active source.head
    have declared := Predicate.catalogSignatures_lookup (types := types) active.1 active.2
    rw [locals, local_selectedSignature catalog types id, ← localFrom_signature .empty 1 defs id] at declared
    obtain ⟨body, found, signature⟩ := Option.map_eq_some_iff.mp declared
    exact ⟨{body with firstFormal := (sourceSignature catalog (.localFunction id)).formalFirst},
      by simp only [selectedBodies, found, Option.map_some], rfl, signature⟩
  | packageFunction id =>
    have active := head_active source.head
    have allowed := source.result.2.2
    have selected := ApplicationPackageCalls.completedEnvironment_lookup catalog.library id active.1 active.2.1 completed
    rw [← summaries] at selected
    simp only [Packages.lookupRoutine, Nat.ne_of_gt active.1, ↓reduceIte, List.getElem?_map] at selected
    obtain ⟨entry, member, summary⟩ := Option.map_eq_some_iff.mp selected
    have sig := congrArg RoutineEffects.signature summary
    change entry.routine.definition.signature = (catalog.library.routineAt id).signature catalog.library at sig
    rw [package_selectedSignature catalog types id active.2.2] at sig
    have empty := (Bool.and_eq_true_iff.mp allowed).1
    have writes := congrArg (fun e : RoutineEffects => e.effects.writes) summary
    change entry.effects.writes = catalog.library.effectCells (catalog.library.routineAt id).mayWrite at writes
    rw [of_decide_eq_true empty, empty_effect_cells] at writes
    refine ⟨.ofPackage (sourceSignature catalog (.packageFunction id)).formalFirst (selectedSignature catalog types (.packageFunction id))
      (buildSummaryLibrary (packages.take (id - 1))).environment entry.routine.definition (fun _ => frame), ?_, rfl, rfl⟩
    simp only [selectedBodies, summaryBody, Packages.lookupRoutine, Nat.ne_of_gt active.1, ↓reduceIte,
      member, Option.bind_eq_bind, Option.bind_some, sig, writes, List.isEmpty_nil]

end Silver.ScalarFunctions.Occurrence
