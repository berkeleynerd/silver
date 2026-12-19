module

public import Silver.StaticTaskInventory
public import Silver.ProtectedCompletionEffects

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.BoundMetadata
open Compose PackageBindings ApplicationPackageDeclarations ApplicationPackageBodies
open ScalarFunctions.Initializers.MainPhysical.Application
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

/-- Valid_Metadata checks each reference into the formal pool, but does
not by itself exclude an unreferenced cell. Start with an empty pool and
account for the actual formal loop before projecting the procedure views. -/
def NoFormals (info : Metadata) : Prop :=
  (∀ item ∈ info.routines, item.count = 0) → info.parameters.length = 0

private def Pending (s : SignatureState) : Prop := s.formalCount = 0 → NoFormals s.info

private def Entered : SignatureStart → Prop
  | .returned result => result.header.position = 0
  | .ready state | .loop state => Pending state

private def Iterated : SignatureStep → Prop
  | .returned result => result.header.position = 0
  | .ready state | .next state => Pending state

private def Exited : SignatureExit → Prop
  | .returned result => result.header.position = 0
  | .ready state => Pending state

private theorem entered (calls : SignatureCalls) (text : Source) (frame : ParserState) (info : Metadata)
    (empty : NoFormals info) : Entered (signatureStart calls text frame info false) := by
  dsimp only [signatureStart, startSignatureBody]
  simp only [Bool.false_eq_true, ↓reduceIte]
  repeat' first | rfl | exact fun _ => empty | split

private theorem advanced (calls : SignatureCalls) (text : Source) (before : Nat)
    (state : SignatureState) (positive : state.formalCount ≠ 0) :
    Iterated (finishFormal calls text before state) := by
  dsimp only [finishFormal]
  split
  · exact fun zero => False.elim (positive zero)
  · split
    · rfl
    · exact fun zero => False.elim (positive zero)

private theorem stored (calls : SignatureCalls) (text : Source) (before : Nat)
    (state : SignatureState) (first last slot : Nat) (mode : ProcedureBindings.Mode)
    (mark : ApplicationPackageNames.PackageTypeResult) :
    Iterated (storeFormal calls text false before state first last slot mode mark) := by
  unfold storeFormal
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i zero
    exact zero
  · exact advanced _ _ _ _ (Nat.succ_ne_zero _)

private theorem typed (calls : SignatureCalls) (text : Source) (before : Nat)
    (state : SignatureState) (first last slot : Nat) :
    Iterated (readFormalType calls text false before state first last slot) := by
  dsimp only [readFormalType]
  repeat' first | rfl | exact stored .. | split

private theorem named (calls : SignatureCalls) (text : Source) (before : Nat)
    (state : SignatureState) (first last slot : Nat) :
    Iterated (readFormalName calls text false before state first last slot) := by
  dsimp only [readFormalName]
  split
  · rfl
  · split
    · rename_i zero
      exact zero
    · exact typed ..

private theorem iterated (calls : SignatureCalls) (text : Source) (state : SignatureState) :
    Iterated (signatureStep calls text false state) := by
  dsimp only [signatureStep]
  split
  · rfl
  · split
    · rfl
    · exact named ..

private theorem exited {calls text state result}
    (trace : SignatureLoop calls text false state result) : Exited result := by
  induction trace with
  | @returned state result step | @ready state result step =>
    have valid := iterated calls text state
    rw [step] at valid
    exact valid
  | next _ _ ih => exact ih

private theorem appended {state : SignatureState} (valid : Pending state)
    (item : Routine) (count : item.count = state.formalCount) :
    NoFormals {state.info with routines := state.info.routines ++ [item]} := by
  intro zero
  have last := zero item (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  exact valid (count.symm.trans last) (fun row member => zero row (List.mem_append_left _ member))

private theorem signed (calls : SignatureCalls) (text : Source) (frame : ParserState)
    (state : SignatureState) (valid : Pending state) :
    let result := finishSignature calls text frame false state
    result.header.position ≠ 0 → NoFormals result.info := by
  dsimp only [finishSignature]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  repeat' first | exact fun no => False.elim (no rfl) | exact fun _ => appended valid _ rfl | split

private theorem signature {calls text frame info result}
    (read : SignatureExec calls text frame info false result) (initial : NoFormals info)
    (accepted : result.header.position ≠ 0) : NoFormals result.info := by
  have start := entered calls text frame info initial
  unfold SignatureExec at read
  cases step : signatureStart calls text frame info false with
  | returned failed =>
    simp only [step] at start read
    subst result
    exact False.elim (accepted start)
  | ready state =>
    simp only [step] at start read
    subst result
    exact signed calls text frame state start accepted
  | loop state =>
    simp only [step] at read
    obtain ⟨exit, loop, same⟩ := read
    have reached := exited loop
    cases exit with
    | returned failed =>
      subst result
      exact False.elim (accepted reached)
    | ready finalState =>
      subst result
      exact signed calls text frame finalState reached accepted

private structure Clean (info : Metadata) : Prop where
  empty : NoFormals info
  uses : info.directUses = {}

private theorem header {calls : SpecificationCalls} {text units first}
    (read : specificationStart calls text {units} = .loop first) : Clean first.info := by
  dsimp only [specificationStart] at read
  split at read
  · contradiction
  · split at read
    · contradiction
    · cases read
      exact ⟨fun _ => rfl, rfl⟩

private theorem entered_spec {text frame info entry}
    (read : Specification.start text frame info = .next entry)
    (initial : Clean info) : Clean entry.info := by
  dsimp only [Specification.start] at read
  split at read
  · contradiction
  · cases read
    exact ⟨initial.empty, initial.uses⟩

private def Member : Specification.Step Specification.State Specification.State → Prop
  | .rejected _ => True
  | .finished state | .next state => Clean state.info

private theorem member (reader : BooleanElaboration.Native.Reader) (text : Source)
    (state : Specification.State) (initial : Clean state.info) :
    Member (Specification.signatureStep (Specification.modelReaders reader) text state) := by
  dsimp only [Specification.signatureStep]
  split
  · split
    · exact True.intro
    · exact initial
  · split
    · exact True.intro
    · rename_i advanced
      have live : (Specification.readMemberSignature text state.inner state.info).header.position ≠ 0 :=
        Nat.ne_of_gt (Nat.zero_lt_of_lt (Nat.lt_of_not_ge (not_or.mp advanced).1))
      have read := Specification.readMemberSignature_exec text state.inner state.info
      have empty := signature read initial.empty live
      have uses : (Specification.readMemberSignature text state.inner state.info).info.directUses = {} :=
        (congrArg Metadata.directUses read.retains_fields).trans initial.uses
      split
      · exact True.intro
      · split
        · exact True.intro
        · exact ⟨empty, uses⟩

private theorem members {reader text before after}
    (read : Specification.MemberReads reader text before after) (initial : Clean before.info) :
    Clean after.info := by
  induction read with
  | @finished state privatePart step =>
    have valid := member reader text state initial
    rwa [step] at valid
  | @next state following privatePart step _ ih =>
    have valid := member reader text state initial
    rw [step] at valid
    exact ih valid

private theorem finished {text} {state : Specification.State} (initial : Clean state.info)
    (live : (Specification.finish text state).exports.position ≠ 0) :
    let result := Specification.finish text state
    Clean result.info ∧ result.info.protectedSpecEnd.after ≤ result.exports.position := by
  dsimp only [Specification.finish, Specification.finishWith] at live ⊢
  split at live
  · exact False.elim (live rfl)
  · rename_i passed
    rw [ite_eq_right passed]
    refine ⟨⟨initial.empty, initial.uses⟩, ?_⟩
    exact Nat.le_of_lt (ApplicationPackageObjectRows.fixed_window
      (spelling := ";") (word := false) (by decide) live).1

private theorem components {reader text state rows result}
    (trace : Specification.ComponentReads reader text state rows result)
    (initial : Clean state.info) (live : result.exports.position ≠ 0) :
    Clean result.info ∧ result.info.protectedSpecEnd.after ≤ result.exports.position := by
  induction trace with
  | rejected => exact False.elim (live rfl)
  | finished step =>
    dsimp only [Specification.componentStep] at step
    split at step
    · cases step
      exact finished initial live
    · split at step <;> try contradiction
      split at step <;> contradiction
  | next step _ ih =>
    refine ih ?_ live
    dsimp only [Specification.componentStep] at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    exact ⟨initial.empty, initial.uses⟩

variable {ctx : CurrentTools.Context} {sources : ApplicationUnits.Bundle}

/-- The shared protected specification ends before the next declaration.
A following scalar helper does not change the initial direct uses. -/
theorem declaration_fields {calls : SpecificationCalls} {reader text units first result}
    (entered : specificationStart calls text {units} = .loop first)
    (history : Specification.DeclarationHistory reader text first.exports first.info result)
    (present : result.exports.position ≠ 0) :
    result.info.directUses = {} ∧ result.info.protectedSpecEnd.after ≤ result.exports.position := by
  have clean := components history.components (members history.members
    (entered_spec history.entered (header entered))) present
  exact ⟨clean.1.uses, clean.2⟩

private theorem specification (r : OriginalPrefix ctx sources) :
    Clean r.spec.info ∧ r.spec.info.protectedSpecEnd.after ≤ r.spec.exports.position := by
  obtain ⟨history⟩ := r.declaration
  exact components history.components (members history.members
    (entered_spec history.entered (header r.entered))) r.present

theorem no_formals (r : OriginalPrefix ctx sources) : NoFormals r.completed.info := by
  intro zero
  have same : r.completed.info.parameters.length = r.spec.info.parameters.length := by
    simpa only [List.length_map] using congrArg List.length r.declarations.parameters
  rw [same]
  apply (specification r).1.empty
  intro item member
  have found : routineDeclaration item ∈ r.completed.info.routines.map routineDeclaration := by
    rw [r.declarations.routines]
    exact List.mem_map.mpr ⟨item, member, rfl⟩
  obtain ⟨row, declared, fields⟩ := List.mem_map.mp found
  have count := congrArg Routine.count fields
  exact count.symm.trans (zero row declared)

theorem declared (r : OriginalPrefix ctx sources) :
    0 < r.completed.info.states.length ∧ r.completed.info.protectedObject ≠ {} := by
  have read := Specification.read_post ctx.booleans.condition
    (sources.prefix .packageSpecification) r.first.exports r.first.info
  rw [r.declared] at read
  obtain ⟨_, _, _, owner, nonempty, _⟩ := read.2.2 r.present
  rw [r.states, r.owner]
  exact ⟨nonempty, owner⟩


/-- The executable protected operation footer resets the procedure's
runtime summary. Its state masks remain in the installed routine. -/
structure Kept (before after : Metadata) : Prop where
  closing : after.protectedSpecEnd = before.protectedSpecEnd
  loaded : after.ioLoaded = before.ioLoaded
  uses : after.directUses = before.directUses
  rows : ∀ id, before.completed < id → id ≤ after.completed →
    (after.routineAt id).kind = .procedure → (after.routineAt id).effectSummary = {}

private theorem installed {text : Source} {frame : ParserState} {info : Metadata}
    {expression calls} (inside : info.completed < info.protectedRoutineCount)
    (live : (Completion.run expression calls text frame info).globals.position ≠ 0) :
    Kept info (Completion.run expression calls text frame info).info := by
  let h := packageHeader text frame info
  have locked : h.inAction = true := Completion.protected_header inside
  obtain ⟨_, result, ordinary, stored⟩ := Completion.action_block locked live
  obtain ⟨_, _, _, _, _, _, _, ending⟩ := Completion.ordinary_source ordinary
  have room : h.index - 1 < h.signature.info.routines.length := by
    change info.completed + 1 - 1 < (readSignature text frame info true).info.routines.length
    rw [Nat.add_one_sub_one, (readSignature_tables text frame info).lengths.2]
    exact (Completion.accepted_arm live).1
  have same := (readSignature_exec text frame info true).retains_fields
  have uses := congrArg Metadata.directUses same
  have closing := congrArg Metadata.protectedSpecEnd same
  have loaded := congrArg Metadata.ioLoaded same
  have row := result.installed_routine h frame room
  rw [stored]
  refine ⟨closing, loaded, ?_, ?_⟩
  · cases kind : h.item.kind with
    | procedure =>
      exact (Completion.installed_action_effects kind locked ending room).2.trans uses
    | function =>
      change (match result.value.runtimeEffects with
        | none => h.signature.info.directUses
        | some effects => h.signature.info.directUses.union effects.directUses) = _
      rw [Completion.ending_function_effects kind ending]
      exact uses
  · intro id above below
    change id ≤ info.completed + 1 at below
    have selected : id = (result.install h frame).info.completed := by
      change id = info.completed + 1
      omega
    rw [selected]
    intro procedure
    have kind : h.item.kind = .procedure := by
      rw [row] at procedure
      exact procedure
    exact (Completion.installed_action_effects kind locked ending room).1

theorem kept {expression calls text frame info rows result}
    (history : BodyFrame.Completions (Completion.step expression calls) text frame info rows result)
    (live : result.globals.position ≠ 0) : Kept info result.info := by
  induction history with
  | done => exact ⟨rfl, rfl, rfl, fun _ above below => False.elim (Nat.not_le.mpr above below)⟩
  | rejected => exact False.elim (live rfl)
  | @next inner info rows result inside moved tail ih =>
    have first := installed inside (Nat.ne_of_gt (Nat.zero_lt_of_lt moved))
    have last := ih live
    have retained := (tail.retained live).1
    refine ⟨last.closing.trans first.closing, last.loaded.trans first.loaded,
      last.uses.trans first.uses, ?_⟩
    intro id positive bound
    by_cases early : id ≤ (Completion.run expression calls text inner info).info.completed
    · rw [retained.rows id (Nat.zero_lt_of_lt positive) early]
      exact first.rows id positive early
    · exact last.rows id (Nat.lt_of_not_ge early) bound

private theorem start {calls : UnitCalls} {text frame info outer}
    (read : startUnit calls text frame info = .continued outer) :
    outer.info.protectedSpecEnd = info.protectedSpecEnd ∧ outer.info.directUses = info.directUses := by
  dsimp only [startUnit] at read
  split at read
  · contradiction
  · split at read
    · contradiction
    · cases read
      exact ⟨rfl, rfl⟩

private theorem body (r : OriginalPrefix ctx sources) :
    Kept r.outer.info r.completed.info ∧ r.outer.info.completed = 0 := by
  obtain ⟨saved, inner, rows, ended, entry, trace, live, _, _, _, footer, _⟩ := r.body.source
  have preserved := kept trace live
  rw [entry.name] at preserved
  rw [footer]
  exact ⟨⟨preserved.closing, preserved.loaded, preserved.uses, preserved.rows⟩, entry.empty⟩

theorem cursor (r : OriginalPrefix ctx sources) :
    r.completed.info.protectedSpecEnd.after ≤ r.spec.exports.position := by
  rw [(body r).1.closing, (start r.started).1]
  exact (specification r).2

theorem uses (r : OriginalPrefix ctx sources) : r.completed.info.directUses = {} :=
  (body r).1.uses.trans ((start r.started).2.trans (specification r).1.uses)

theorem loaded (r : OriginalPrefix ctx sources) :
    r.completed.info.ioLoaded = false :=
  (body r).1.loaded.trans (startUnit_context r.started).2

theorem effects (r : OriginalPrefix ctx sources) {id : Nat}
    (positive : 0 < id) (bounded : id ≤ r.completed.info.routines.length)
    (kind : (r.completed.info.routineAt id).kind = .procedure) :
    (r.completed.info.routineAt id).effectSummary = {} :=
  (body r).1.rows id (by rw [(body r).2]; exact positive)
    (by rw [completeMetadata_count r.complete]; exact bounded) kind

end Silver.Packages.ProtectedObjects.StaticTasks.BoundMetadata
