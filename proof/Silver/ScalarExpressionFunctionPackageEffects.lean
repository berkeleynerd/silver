module

public import Silver.ScalarExpressionFunctionPackage
public import Silver.ScalarCallReadEffectFootprints
public import Silver.ScalarCallDirectCallees

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions
open Occurrence Packages ApplicationPackageDeclarations

/-- Each completed function reads precisely the cells decoded from its own
stored native mask. Procedures keep their ordinal in the prefix. -/
def Prefix.StoredReads (p : Prefix) (info : PackageBindings.Metadata) : Prop :=
  ∀ i f, p.routines[i]? = some (some f) → f.reads = info.effectCells (info.routineAt (i + 1)).mayRead

theorem Prefix.empty_storedReads (info : PackageBindings.Metadata) : ({} : Prefix).StoredReads info := by
  intro i f stored
  simp at stored

theorem Prefix.StoredReads.transfer {p : Prefix} {before after : PackageBindings.Metadata}
    (stored : p.StoredReads before) (count : p.routines.length = before.completed)
    (states : after.states = before.states) (tables : CompletedTables before after) : p.StoredReads after := by
  intro i f selected
  have inside := (List.getElem?_eq_some_iff.mp selected).1
  have different : i ≠ before.completed := by omega
  have row : after.routineAt (i + 1) = before.routineAt (i + 1) := by
    simp only [PackageBindings.Metadata.routineAt, Nat.add_one_sub_one, List.getD_eq_getElem?_getD,
      tables.otherRoutines i different]
  rw [row, stored i f selected]
  simp only [PackageBindings.Metadata.effectCells, PackageBindings.Metadata.stateAt, states]

theorem Prefix.StoredReads.append {p : Prefix} {info : PackageBindings.Metadata} {next : Option PackageFunction}
    (prior : p.StoredReads info)
    (last : ∀ f, next = some f → f.reads = info.effectCells (info.routineAt (p.routines.length + 1)).mayRead) :
    (p.appendRoutine next).StoredReads info := by
  intro i f selected
  change (p.routines ++ [next])[i]? = some (some f) at selected
  by_cases before : i < p.routines.length
  · rw [List.getElem?_append_left before] at selected
    exact prior i f selected
  · have inside := (List.getElem?_eq_some_iff.mp selected).1
    simp only [List.length_append, List.length_singleton] at inside
    have atLast : i = p.routines.length := by omega
    subst i
    exact last f (by simpa using selected)

theorem Prefix.StoredReads.covered {p : Prefix} {ctx : ReadEffects.Context}
    (stored : p.StoredReads ctx.catalog.library) (key : Key) :
    ReadEffects.Covers ctx.catalog.library (p.reads key.callee) (ReadEffects.calleeRead ctx key) := by
  rcases key with ⟨site, kind, id⟩
  cases id with
  | localFunction id => exact ReadEffects.Covers.nil _ _
  | packageFunction id =>
    cases id with
    | zero => exact ReadEffects.Covers.nil _ _
    | succ i =>
      cases found : p.routines[i]? with
      | none => simp [reads, found, ReadEffects.Covers]
      | some row =>
        cases row with
        | none => simp [reads, found, ReadEffects.Covers]
        | some f => simp [reads, found, ReadEffects.Covers, ReadEffects.calleeRead, ScalarReadEffects.calleeReads,
            stored i f found]

/-- Inference counts direct resolved private cells and the earlier summaries
of all nested argument expressions. Expressions perform no writes. -/
def PackageHeader.footprint (h : PackageHeader) (file : OriginalFile) (prior : Prefix) (body : CheckedBody) : Effects :=
  let original := body.result.originalInput.value
  ⟨ReadEffects.Footprint.complete (h.layout file) prior.reads original.term original.nested, []⟩

theorem finished_reads (h : PackageHeader) (globals : Compose.ParserState) (after : Nat)
    (reads : ScalarReadEffects.ReadEffect) :
    (h.finish globals after reads).info.effectCells (h.finishedItem after reads).mayRead =
      h.signature.info.effectCells reads.stateReads := rfl

private theorem footprint_included (h : PackageHeader) (file : OriginalFile) (prior : Prefix)
    (body : CheckedBody) (globals : Compose.ParserState)
    (covered : ReadEffects.Covers h.signature.info (h.footprint file prior body).reads (h.bodyReads body)) :
    let reads := (h.bodyReads body)
    EffectSummaries.Included (h.footprint file prior body)
      ((h.finishedItem body.after reads).effects (h.finish globals body.after reads).info) := by
  constructor
  · intro cell hit
    change cell ∈ (h.finish globals body.after _).info.effectCells (h.finishedItem body.after _).mayRead
    rw [finished_reads]
    exact covered cell hit
  · intro cell impossible
    exact False.elim (List.not_mem_nil impossible)

/-- The physical routine row stores a summary covering the semantic footprint
of the original result expression. Earlier rows follow from the prefix;
there is no whole-expression effect premise. -/
theorem readPackageCompletion_included {file : OriginalFile} {grammars globals info out} {prior : Prefix}
    (started : file.first ≤ globals.position)
    (grammatical : let h := packageHeader file.prefixBytes globals info
      (grammars h.context h.catalog).Original (callerAt h.context))
    (capacity : info.states.length ≤ PackageBindings.maxStates)
    (count : prior.routines.length = info.completed) (stored : prior.StoredReads info)
    (completed : readPackageCompletion file grammars globals info prior = some out) :
    ∃ body, readPackage file grammars globals info prior = some body ∧
      EffectSummaries.Included ((packageHeader file.prefixBytes globals info).footprint file prior body)
        ((out.info.routineAt out.info.completed).effects out.info) := by
  obtain ⟨body, parsed, rfl⟩ := Option.map_eq_some_iff.mp completed
  let h := packageHeader file.prefixBytes globals info
  let ctx : ReadEffects.Context := ⟨h.context, h.catalog, none⟩
  have eligible : h.Eligible file.prefixBytes info := (readPackage_source started grammatical parsed).1
  have states : h.signature.info.states = info.states := readSignature_states file.prefixBytes globals info true
  have preserved : prior.StoredReads ctx.catalog.library :=
    stored.transfer count states (readSignature_tables file.prefixBytes globals info)
  have bound : ctx.catalog.library.states.length ≤ PackageBindings.maxStates := by
    change h.signature.info.states.length ≤ _
    rw [states]
    exact capacity
  have coverage := ReadEffects.complete_covered ctx (by cases held : h.inAction <;> simp [ctx, ReadEffects.Context.packageReads, PackageHeader.catalog, held]) bound file.prefixBytes.length prior.reads
    preserved.covered body.result.originalInput.value.term body.result.originalInput.value.nested
  let reads := (h.bodyReads body)
  have fields := finish_package_fields eligible body.after reads
  refine ⟨body, parsed, ?_⟩
  change EffectSummaries.Included (h.footprint file prior body)
    (((h.finish globals body.after reads).info.routineAt (info.completed + 1)).effects
      (h.finish globals body.after reads).info)
  rw [fields.2.2.2.1]
  exact footprint_included h file prior body globals coverage

/-- An expression declaration extends the source-ordered read table at its
actual routine ordinal. Specification constants and formals occupy local cells. -/
theorem readPackageCompletion_stored {file : OriginalFile} {grammars globals info out} {prior : Prefix}
    (started : file.first ≤ globals.position)
    (grammatical : let h := packageHeader file.prefixBytes globals info
      (grammars h.context h.catalog).Original (callerAt h.context))
    (count : prior.routines.length = info.completed) (stored : prior.StoredReads info)
    (completed : readPackageCompletion file grammars globals info prior = some out)
    (inputs : List InputBinding) (seeds : List LocalInitializer) :
    let h := packageHeader file.prefixBytes globals info
    ∃ body, readPackage file grammars globals info prior = some body ∧
      let next := prior.appendRoutine (some (h.function file prior body inputs seeds))
      next.routines.length = out.info.completed ∧ next.StoredReads out.info := by
  obtain ⟨body, parsed, rfl⟩ := Option.map_eq_some_iff.mp completed
  let h := packageHeader file.prefixBytes globals info
  have eligible : h.Eligible file.prefixBytes info := (readPackage_source started grammatical parsed).1
  let reads := (h.bodyReads body)
  let result := h.finish globals body.after reads
  have fields := finish_package_fields eligible body.after reads
  have states : result.info.states = info.states := readSignature_states file.prefixBytes globals info true
  have previous : prior.StoredReads result.info := stored.transfer count states fields.2.2.2.2
  refine ⟨body, parsed, ?_, previous.append ?_⟩
  · change (prior.routines ++ [_]).length = info.completed + 1
    simp [count]
  · intro f selected
    cases selected
    change h.signature.info.effectCells reads.stateReads = result.info.effectCells (result.info.routineAt _).mayRead
    rw [count, fields.2.2.2.1]
    exact (finished_reads h globals body.after reads).symm

/-- The completed expression-function row stores the declaration identities
read from its original operand and every nested actual, independently of the
callee's transitive state-read footprint. -/
theorem readPackageCompletion_callees {file : OriginalFile} {grammars globals info out} {prior : Prefix}
    (started : file.first ≤ globals.position)
    (grammatical : let h := packageHeader file.prefixBytes globals info
      (grammars h.context h.catalog).Original (callerAt h.context))
    (completed : readPackageCompletion file grammars globals info prior = some out) :
    ∃ body, readPackage file grammars globals info prior = some body ∧
      (out.info.routineAt out.info.completed).directCallees =
        ReadEffects.directCallees body.result.originalInput.value.term body.result.originalInput.value.nested := by
  obtain ⟨body, parsed, rfl⟩ := Option.map_eq_some_iff.mp completed
  let h := packageHeader file.prefixBytes globals info
  have eligible := (readPackage_source started grammatical parsed).1
  have fields := finish_package_fields eligible body.after (h.bodyReads body)
  refine ⟨body, parsed, ?_⟩
  change ((h.finish globals body.after (h.bodyReads body)).info.routineAt (info.completed + 1)).directCallees = _
  rw [fields.2.2.2.1]
  exact ReadEffects.complete_callees ⟨h.context, h.catalog, none⟩ _ _

end Silver.ScalarFunctions.ExpressionFunctions
