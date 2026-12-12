module

public import Silver.ScalarControlPackageOutputSource

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Predicate Compose Packages PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageFrameLayout ApplicationPackageSourceEffects ApplicationPackageFormalStorage
open ExpressionFunctions ExpressionFunctions.PackageNative Initializers

/-- The output assignment rows in their exact source order. Non-output
formals produce no expression and consume no bytes. -/
inductive OutputsAt (file : OriginalFile) (info : Metadata) (catalog : Visibility.Catalog) (static : Bodies) :
    List Nat → InitializationFrame → List OutputPrefix.Row → InitializationFrame → Prop
  | nil {s} : OutputsAt file info catalog static [] s [] s
  | skip {i rest s rows out} (regular : (info.parameterAt i).mode ≠ .output)
      (tail : OutputsAt file info catalog static rest s rows out) :
      OutputsAt file info catalog static (i :: rest) s rows out
  | add {i rest s next rows out v}
      (source : OutputAt file catalog static (info.parameterAt i) s next v)
      (tail : OutputsAt file info catalog static rest next rows out) :
      OutputsAt file info catalog static (i :: rest) s
        (⟨s.frame, outputFormal (info.parameterAt i), v⟩ :: rows) out

theorem OutputAt.unique {file catalog static formal before after value other otherValue}
    (one : OutputAt file catalog static formal before after value)
    (two : OutputAt file catalog static formal before other otherValue) : value = otherValue ∧ after = other := by
  have values := Option.some.inj (one.read.symm.trans two.read)
  cases values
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
  exact ⟨rfl, rfl⟩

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
      obtain ⟨rfl, rfl⟩ := step.unique other
      obtain ⟨equal, finish⟩ := ih rest
      exact ⟨congrArg (List.cons _) equal, finish⟩

theorem OutputsAt.formals {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out) :
    rows.map OutputPrefix.Row.formal = (chosen true info indices).map outputFormal := by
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
    context out = context s ∧ s.frame.position ≤ out.frame.position := by
  induction source with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | skip _ _ ih => exact ih
  | add step _ ih =>
    have fields := congrArg (fun q => procedurePrefixContext q 0) step.fields
    exact ⟨ih.1.trans fields, Nat.le_trans (Nat.le_of_lt step.progress) ih.2⟩

def outputPrefixCallees (incoming : RoutineSet) (rows : List OutputPrefix.Row) : RoutineSet :=
  rows.foldl (fun seen row => unionCallees seen
    (ReadEffects.directCallees row.input.value.term row.input.value.nested)) incoming

/-- Every originally read output RHS contributes its own operand and nested
actual call identities, in the physical initialization order. -/
theorem OutputsAt.callees {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out) :
    out.prefixCallees = outputPrefixCallees s.prefixCallees rows := by
  induction source with
  | nil => rfl
  | skip _ _ ih => exact ih
  | add step _ ih =>
    rw [step.callees, ReadEffects.complete_callees] at ih
    exact ih

theorem OutputsAt.acquires {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out) :
    out.prefixAcquires = s.prefixAcquires := by
  induction source with
  | nil => rfl
  | skip _ _ ih => exact ih
  | add step _ ih => exact ih.trans step.acquires

private theorem outputState_frame_callees {c text catalog formal before after}
    (read : outputState c text catalog formal before = some after) :
    after.frame.directCallees = before.frame.directCallees := by
  dsimp only [outputState] at read
  split at read
  · cases read; rfl
  · split at read
    · contradiction
    · split at read
      · contradiction
      · split at read
        · contradiction
        · cases read; rfl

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

/-- Appending the already evaluated output formals does not change the
direct-callee row accumulated by the earlier local declarations. -/
theorem installOutputs_frame_callees {c text h catalog before after}
    (native : c.primitives.appendFormal = ApplicationPackageDeclarations.appendFormal)
    (read : installOutputs c text h catalog before = some after) :
    after.frame.directCallees = before.frame.directCallees := by
  have fold (indices : List Nat) (start final : InitializationFrame)
      (read : indices.foldlM (fun state i => outputState c text catalog (h.signature.info.parameterAt i) state) start = some final) :
      final.frame.directCallees = start.frame.directCallees := by
    induction indices generalizing start with
    | nil => cases read; rfl
    | cons i rest ih =>
      obtain ⟨middle, one, later⟩ := Option.bind_eq_some_iff.mp read
      exact (ih middle later).trans (outputState_frame_callees one)
  dsimp only [installOutputs] at read
  split at read
  · cases read; rfl
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at read
    obtain ⟨evaluated, parsed, frame, appended, installed⟩ := read
    cases installed
    exact (appendOutputs_callees native appended).trans (fold _ before evaluated parsed)

theorem output_sequence {file : OriginalFile} {length reader cells base info catalog static}
    (indices : List Nat) {s out : InitializationFrame}
    (same : SameDeclarations (CatalogDeclarations.lookup catalog (context s).arrayTypes) static)
    (accepted : indices.foldlM (fun current i => outputState (ordinaryCalls file length reader cells base)
      file.prefixBytes catalog (info.parameterAt i) current) s = some out) :
    ∃ rows, OutputsAt file info catalog static indices s rows out := by
  induction indices generalizing s with
  | nil => cases accepted; exact ⟨[], .nil⟩
  | cons head rest ih =>
    obtain ⟨next, first, later⟩ := Option.bind_eq_some_iff.mp accepted
    by_cases mode : (info.parameterAt head).mode = .output
    · obtain ⟨v, seen⟩ := output_at same mode first
      have changed := congrArg (fun q => procedurePrefixContext q 0) seen.fields
      have ctx : context next = context s := changed
      obtain ⟨rows, tail⟩ := ih (ctx ▸ same) later
      exact ⟨_, .add seen tail⟩
    · have skipped : s = next := Option.some.inj (by simpa only [outputState, ite_eq_left mode] using first)
      subst next
      obtain ⟨rows, tail⟩ := ih same later
      exact ⟨_, .skip mode tail⟩

/-- Both passes of the successful original completion, including the
zero-formal return which performs neither pass. -/
theorem installed_sequence {file : OriginalFile} {length reader cells base h static s out}
    (same : SameDeclarations (CatalogDeclarations.lookup h.catalog (context s).arrayTypes) static)
    (accepted : installOutputs (ordinaryCalls file length reader cells base) file.prefixBytes h h.catalog s = some out) :
    ∃ rows evaluated,
      OutputsAt file h.signature.info h.catalog static (formalIndices h.item) s rows evaluated ∧
      Stored evaluated.frame out.frame (chosen true h.signature.info (formalIndices h.item)) ∧
      out.reads = evaluated.reads ∧ out.initialized = evaluated.initialized ∧
      out.prefixCallees = evaluated.prefixCallees ∧ out.prefixAcquires = evaluated.prefixAcquires := by
  dsimp only [installOutputs] at accepted
  split at accepted
  · rename_i zero
    cases accepted
    have empty : formalIndices h.item = [] := by simp only [formalIndices, zero, List.range_zero, List.map_nil]
    rw [empty]
    exact ⟨[], s, .nil, Stored.nil _, rfl, rfl, rfl, rfl⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
    obtain ⟨evaluated, parsed, final, appended, installed⟩ := accepted
    cases installed
    obtain ⟨rows, original⟩ := output_sequence _ same parsed
    exact ⟨rows, evaluated, original, outputs_stored rfl _ _ _ appended, rfl, rfl, rfl, rfl⟩

def outputReads (bound : Nat) (info : Metadata) (prior : Prefix) (row : OutputPrefix.Row) : List Cell :=
  ReadEffects.Footprint.complete (layout bound info (procedurePrefixContext row.frame 0)) prior.reads
    row.input.value.term row.input.value.nested

/-- Every explicit and nested read, as well as all earlier local initializer
reads, survives the output RHS fold. -/
theorem OutputsAt.coverage {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out) (library : catalog.library = info)
    (role : catalog.role = .packageRoutine ∨ catalog.role = .protectedAction) {prior : Prefix} (stored : prior.StoredReads info)
    (capacity : info.states.length ≤ maxStates) :
    (∀ cell ∈ info.effectCells s.reads, cell ∈ info.effectCells out.reads) ∧
      ∀ cell ∈ rows.flatMap (outputReads file.prefixBytes.length info prior), cell ∈ info.effectCells out.reads := by
  induction source with
  | nil => exact ⟨fun _ h => h, by simp⟩
  | skip _ _ ih => exact ih
  | @add i rest s next rows out v source _ ih =>
    let ctx := context s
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

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
