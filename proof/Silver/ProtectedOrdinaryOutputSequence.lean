module

public import Silver.ProtectedOrdinaryOutputSource

@[expose] public section

namespace Silver.Packages.ProtectedObjects.OrdinaryOutputs
open Compose Predicate Packages PackageBindings ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageFrameLayout ApplicationPackageSourceEffects ApplicationPackageFormalStorage
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative Initializers
open ScalarFunctions.Occurrence.Mixed.ControlNative

/-- Current output rows retain their whole-call acquisition flag and the
original operand used by the common output evaluation and obligation lists. -/
inductive OutputsAt (file : OriginalFile) (info : Metadata) (catalog : Visibility.Catalog) (static : Bodies) :
    List Nat → InitializationFrame → List Row → InitializationFrame → Prop
  | nil {s} : OutputsAt file info catalog static [] s [] s
  | skip {i rest s rows out} (regular : (info.parameterAt i).mode ≠ .output)
      (tail : OutputsAt file info catalog static rest s rows out) :
      OutputsAt file info catalog static (i :: rest) s rows out
  | add {i rest s next rows out v acquired}
      (source : OutputAt file catalog static (info.parameterAt i) s next v acquired)
      (tail : OutputsAt file info catalog static rest next rows out) :
      OutputsAt file info catalog static (i :: rest) s
        (⟨⟨s.frame, PackageBody.outputFormal (info.parameterAt i), v⟩, acquired⟩ :: rows) out

theorem OutputAt.unique {file catalog static formal before after value acquired other otherValue otherAcquired}
    (one : OutputAt file catalog static formal before after value acquired)
    (two : OutputAt file catalog static formal before other otherValue otherAcquired) :
    value = otherValue ∧ acquired = otherAcquired ∧ after = other := by
  obtain ⟨values, flags⟩ := one.valueSource.unique two.valueSource
  cases values
  cases flags
  have position := one.following.trans two.following.symm
  have frame := one.fields.trans ((congrArg (fun p => {before.frame with position := p}) position).trans two.fields.symm)
  have reads := one.reads.trans two.reads.symm
  have initialized := one.initialized.trans two.initialized.symm
  have callees := one.callees.trans two.callees.symm
  have acquires := one.acquires.trans two.acquires.symm
  cases after
  cases other
  cases frame
  cases reads
  cases initialized
  cases callees
  cases acquires
  exact ⟨rfl, rfl, rfl⟩

theorem OutputsAt.unique {file info catalog static indices start rows final rows' final'}
    (one : OutputsAt file info catalog static indices start rows final)
    (two : OutputsAt file info catalog static indices start rows' final') : rows = rows' ∧ final = final' := by
  induction one generalizing rows' final' with
  | nil => cases two; exact ⟨rfl, rfl⟩
  | skip regular _ ih =>
    cases two with
    | skip _ rest => exact ih rest
    | add source => exact False.elim (regular source.mode)
  | add step _ ih =>
    cases two with
    | skip regular => exact False.elim (regular step.mode)
    | add other rest =>
      obtain ⟨rfl, rfl, rfl⟩ := step.unique other
      obtain ⟨equal, finish⟩ := ih rest
      exact ⟨congrArg (List.cons _) equal, finish⟩

theorem OutputsAt.formals {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out) :
    (rows.map Row.original).map OutputPrefix.Row.formal = (chosen true info indices).map PackageBody.outputFormal := by
  induction source with
  | nil => rfl
  | skip regular _ ih =>
    simpa only [chosen, List.flatMap_cons, ApplicationPackageFormalStorage.selected, decide_eq_false regular,
      Bool.false_eq_true, ↓reduceIte, List.nil_append] using ih
  | add step _ ih =>
    simpa only [chosen, List.flatMap_cons, ApplicationPackageFormalStorage.selected, step.mode, decide_true, ↓reduceIte,
      List.singleton_append, List.map_cons] using congrArg (List.cons _) ih

theorem OutputsAt.preserves_context {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out) :
    PackageBody.context out = PackageBody.context s ∧ s.frame.position ≤ out.frame.position := by
  induction source with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | skip _ _ ih => exact ih
  | add step _ ih =>
    have fields := congrArg (fun q => procedurePrefixContext q 0) step.fields
    exact ⟨ih.1.trans fields, Nat.le_trans (Nat.le_of_lt step.progress) ih.2⟩

theorem OutputsAt.fields {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out) :
    out.frame = {s.frame with position := out.frame.position} := by
  induction source with
  | nil => rfl
  | skip _ _ ih => exact ih
  | @add i rest s next rows out v acquired step _ ih =>
    have fields := congrArg (fun f : ParserState => {f with position := out.frame.position}) step.fields
    exact ih.trans fields

theorem OutputsAt.row_context {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out) :
    ∀ row ∈ rows.map Row.original, procedurePrefixContext row.frame 0 = PackageBody.context s := by
  induction source with
  | nil => simp
  | skip _ _ ih => exact ih
  | add step _ ih =>
    intro row member
    rcases List.mem_cons.mp member with rfl | later
    · rfl
    · have fields := congrArg (fun f : ParserState => procedurePrefixContext f 0) step.fields
      exact (ih row later).trans fields

def prefixAcquires (incoming : Bool) (rows : List Row) : Bool :=
  rows.foldl (fun seen row => seen || row.acquired) incoming

theorem OutputsAt.callees {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out) :
    out.prefixCallees = PackageBody.outputPrefixCallees s.prefixCallees (rows.map Row.original) := by
  induction source with
  | nil => rfl
  | skip _ _ ih => exact ih
  | add step _ ih =>
    rw [step.callees, ReadEffects.complete_callees] at ih
    exact ih

theorem OutputsAt.acquires {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out) :
    out.prefixAcquires = prefixAcquires s.prefixAcquires rows := by
  induction source with
  | nil => rfl
  | skip _ _ ih => exact ih
  | add step _ ih =>
    rw [step.acquires] at ih
    exact ih

theorem OutputsAt.frame_callees {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out) :
    out.frame.directCallees = s.frame.directCallees := by
  have fields := congrArg (fun f : ParserState => f.directCallees) source.fields
  exact fields

private theorem appendOutput_callees {c : CompletionCalls}
    (native : c.appendFormal = ApplicationPackageDeclarations.appendFormal) {text formal before after}
    (read : appendOutput c text formal before = some after) : after.directCallees = before.directCallees := by
  dsimp only [appendOutput] at read
  split at read
  · cases read; rfl
  · split at read
    · contradiction
    · split at read
      · contradiction
      · cases read
        rw [native]
        unfold ApplicationPackageDeclarations.appendFormal
        split <;> (try split) <;> rfl

private theorem appendOutputs_callees {c : CompletionCalls}
    (native : c.appendFormal = ApplicationPackageDeclarations.appendFormal) {text info before after indices}
    (read : appendOutputs c text info indices before = some after) : after.directCallees = before.directCallees := by
  induction indices generalizing before with
  | nil => cases read; rfl
  | cons i rest ih =>
    obtain ⟨middle, one, later⟩ := Option.bind_eq_some_iff.mp read
    exact (ih later).trans (appendOutput_callees native one)

theorem output_sequence {file : OriginalFile} {length reader cells base info catalog static}
    (indices : List Nat) {s out : InitializationFrame}
    (same : SameDeclarations (CatalogDeclarations.lookup catalog (PackageBody.context s).arrayTypes) static)
    (accepted : indices.foldlM (fun current i => Completion.outputState (PackageReaders.completionCalls file length reader cells base)
      file.prefixBytes catalog (info.parameterAt i) current) s = some out) :
    ∃ rows, OutputsAt file info catalog static indices s rows out := by
  induction indices generalizing s with
  | nil => cases accepted; exact ⟨[], .nil⟩
  | cons head rest ih =>
    obtain ⟨next, first, later⟩ := Option.bind_eq_some_iff.mp accepted
    by_cases mode : (info.parameterAt head).mode = .output
    · obtain ⟨v, acquired, seen⟩ := output_at same mode first
      have changed := congrArg (fun q => procedurePrefixContext q 0) seen.fields
      have ctx : PackageBody.context next = PackageBody.context s := changed
      obtain ⟨rows, tail⟩ := ih (ctx ▸ same) later
      exact ⟨_, .add seen tail⟩
    · have skipped : s = next := Option.some.inj (by simpa only [Completion.outputState, ite_eq_left mode] using first)
      subst next
      obtain ⟨rows, tail⟩ := ih same later
      exact ⟨_, .skip mode tail⟩

/-- Both passes of the successful original completion, including the
zero-formal return which performs neither pass. -/
theorem installed_sequence {file : OriginalFile} {length reader cells base h static s out}
    (same : SameDeclarations (CatalogDeclarations.lookup h.catalog (PackageBody.context s).arrayTypes) static)
    (accepted : Completion.installOutputs (PackageReaders.completionCalls file length reader cells base) file.prefixBytes h h.catalog s = some out) :
    ∃ rows evaluated,
      OutputsAt file h.signature.info h.catalog static (formalIndices h.item) s rows evaluated ∧
      Stored evaluated.frame out.frame (chosen true h.signature.info (formalIndices h.item)) ∧
      out.reads = evaluated.reads ∧ out.initialized = evaluated.initialized ∧
      out.prefixCallees = evaluated.prefixCallees ∧ out.prefixAcquires = evaluated.prefixAcquires ∧
      out.frame.directCallees = s.frame.directCallees := by
  dsimp only [Completion.installOutputs] at accepted
  split at accepted
  · rename_i zero
    cases accepted
    have empty : formalIndices h.item = [] := by simp only [formalIndices, zero, List.range_zero, List.map_nil]
    rw [empty]
    exact ⟨[], s, .nil, Stored.nil _, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
    obtain ⟨evaluated, parsed, final, appended, installed⟩ := accepted
    cases installed
    obtain ⟨rows, original⟩ := output_sequence _ same parsed
    exact ⟨rows, evaluated, original, outputs_stored rfl _ _ _ appended, rfl, rfl, rfl, rfl,
      (appendOutputs_callees rfl appended).trans original.frame_callees⟩

theorem OutputsAt.domains {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out) :
    (rows.map Row.original).map (OutputPrefix.Row.domain s.frame 0) = (chosen true info indices).map Formal.domain := by
  let domain := fun (f : ProcedureBindings.Formal) => formalType (procedurePrefixFormal f) (PackageBody.context s).arrayTypes
  change (rows.map Row.original).map (domain ∘ OutputPrefix.Row.formal) = _
  rw [← List.map_map, source.formals, List.map_map]
  rfl

/-- Every explicit and nested read, as well as all earlier local initializer
reads, survives the output RHS fold. -/
theorem OutputsAt.coverage {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out) (library : catalog.library = info)
    (role : catalog.role = .packageRoutine ∨ catalog.role = .protectedAction) {prior : Prefix} (stored : prior.StoredReads info)
    (capacity : info.states.length ≤ maxStates) :
    (∀ cell ∈ info.effectCells s.reads, cell ∈ info.effectCells out.reads) ∧
      ∀ cell ∈ (rows.map Row.original).flatMap (PackageBody.outputReads file.prefixBytes.length info prior), cell ∈ info.effectCells out.reads := by
  induction source with
  | nil => exact ⟨fun _ h => h, by simp⟩
  | skip _ _ ih => exact ih
  | @add i rest s next rows out v acquired source _ ih =>
    let ctx := PackageBody.context s
    let origin : ReadEffects.Context := ⟨ctx, catalog, none⟩
    let bits := (ReadEffects.complete origin v.value.term v.value.nested).stateReads
    have kept : ∀ cell ∈ info.effectCells s.reads, cell ∈ info.effectCells next.reads := by
      rw [source.reads]
      exact union_left capacity _ _
    have nested := ReadEffects.complete_covered origin (Or.inr role) (library ▸ capacity) file.prefixBytes.length
      prior.reads ((library ▸ stored).covered (ctx := origin)) v.value.term v.value.nested
    rw [library] at nested
    refine ⟨fun cell member => ih.1 cell (kept cell member), ?_⟩
    intro cell used
    rcases List.mem_append.mp used with head | rest
    · apply ih.1
      rw [source.reads]
      exact union_right (info := info) capacity s.reads bits cell (nested cell head)
    · exact ih.2 cell rest

end Silver.Packages.ProtectedObjects.OrdinaryOutputs
