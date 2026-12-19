module

public import Silver.ScalarWorkerBound

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission
open Compose PackageBindings ApplicationUnits ApplicationPackageDeclarations
open ApplicationPackageNames StaticTasks
open ScalarFunctions.Initializers.MainPhysical.Application

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace MemberNames

/- The freshness check is made before the formal loop. Its argument
is the declaration name retained in the last routine cell on success. -/
private def Start (fresh : NameSpan → Bool) : SignatureStart → Prop
  | .returned r => r.header.position = 0
  | .ready s | .loop s => fresh s.item.specName = true

private def Step (fresh : NameSpan → Bool) : SignatureStep → Prop
  | .returned r => r.header.position = 0
  | .ready s | .next s => fresh s.item.specName = true

private def Exit (fresh : NameSpan → Bool) : SignatureExit → Prop
  | .returned r => r.header.position = 0
  | .ready s => fresh s.item.specName = true

private theorem start (calls : SignatureCalls) (text : Source) (frame : ParserState) (info : Metadata) :
    Start (calls.fresh text info) (signatureStart calls text frame info false) := by
  simp only [signatureStart, Bool.false_eq_true, ↓reduceIte]
  split <;> split <;> try rfl
  all_goals
    split
    · rfl
    · rename_i passed
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at passed
      dsimp only [startSignatureBody]
      split <;> exact passed.2

private theorem store (fresh : NameSpan → Bool) (calls : SignatureCalls) (text : Source)
    (before : Nat) (s : SignatureState) (first last slot : Nat) (mode : ProcedureBindings.Mode)
    (mark : PackageTypeResult) (ok : fresh s.item.specName = true) :
    Step fresh (storeFormal calls text false before s first last slot mode mark) := by
  simp only [storeFormal, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · assumption
  · dsimp only [finishFormal]
    repeat' first | exact ok | rfl | split

private theorem step (fresh : NameSpan → Bool) (calls : SignatureCalls) (text : Source)
    (s : SignatureState) (ok : fresh s.item.specName = true) :
    Step fresh (signatureStep calls text false s) := by
  dsimp only [signatureStep, readFormalName, readFormalType]
  repeat' first | rfl | assumption | exact store fresh _ _ _ _ _ _ _ _ _ ok | split

private theorem loop {fresh calls text s exit} (read : SignatureLoop calls text false s exit)
    (ok : fresh s.item.specName = true) : Exit fresh exit := by
  induction read with
  | returned parsed | ready parsed =>
    have preserved := step fresh calls text _ ok
    rwa [parsed] at preserved
  | next parsed _ ih =>
    have preserved := step fresh calls text _ ok
    rw [parsed] at preserved
    exact ih preserved

private def Result (fresh : NameSpan → Bool) (r : SignatureResult) : Prop :=
  r.header.position ≠ 0 → fresh (r.info.routineAt r.info.routines.length).specName = true

private theorem stored (fresh : NameSpan → Bool) (info : Metadata) (item : Routine)
    (header : ParserState) (ok : fresh item.specName = true) :
    Result fresh ⟨{info with routines := info.routines ++ [item]},header⟩ := by
  intro _
  simpa [Metadata.routineAt, List.getD_eq_getElem?_getD] using ok

private theorem finish (fresh : NameSpan → Bool) (calls : SignatureCalls) (text : Source)
    (frame : ParserState) (s : SignatureState) (ok : fresh s.item.specName = true) :
    Result fresh (finishSignature calls text frame false s) := by
  cases kind : s.item.kind <;> simp [finishSignature, kind] <;>
    repeat' first | split | exact fun live => (live rfl).elim | exact stored _ _ _ _ ok

private theorem fresh_member (text : Source) (frame : ParserState) (info : Metadata) :
    Result (fun name => scopedNameFresh text info name true)
      (Specification.readMemberSignature text frame info) := by
  have initial := start Specification.protectedSignatureCalls text frame info
  unfold Specification.readMemberSignature
  cases entry : signatureStart Specification.protectedSignatureCalls text frame info false with
  | returned failed =>
    rw [entry] at initial
    exact fun live => (live initial).elim
  | ready s =>
    rw [entry] at initial
    exact finish _ _ _ _ _ initial
  | loop s =>
    rw [entry] at initial
    dsimp only
    have kept := loop (runSignatureLoop_exec text false s) initial
    cases last : runSignatureLoop text false s with
    | returned failed =>
      rw [last] at kept
      exact fun live => (live kept).elim
    | ready final =>
      rw [last] at kept
      exact finish _ _ _ _ _ kept

private structure Rows (text : Source) (rs : List Routine) : Prop where
  valid : ∀ r ∈ rs, validName (metadataText text) r.specName = true
  apart : rs.Pairwise (fun x y => sameName (metadataText text) y.specName x.specName = false)

private theorem add {text : Source} {info : Metadata} {item : Routine}
    (prior : Rows text info.routines) (scope : info.routines.length ≤ info.protectedRoutineCount)
    (fresh : scopedNameFresh text info item.specName true = true) :
    Rows text (info.routines ++ [item]) := by
  simp only [scopedNameFresh, Bool.and_eq_true, and_assoc] at fresh
  refine ⟨?_, List.pairwise_append.mpr ⟨prior.apart, by simp, ?_⟩⟩
  · intro r member
    rcases List.mem_append.mp member with old | last
    · exact prior.valid _ old
    · obtain rfl := List.mem_singleton.mp last
      exact fresh.1
  · intro x old y last
    obtain rfl := List.mem_singleton.mp last
    obtain ⟨i, hit, rfl⟩ := List.mem_iff_getElem.mp old
    have check := List.all_eq_true.mp fresh.2.2.2.2.2.2 i (List.mem_range.mpr hit)
    simpa only [decide_eq_true (Nat.le_trans hit scope), ↓reduceIte, Bool.not_eq_true',
      Metadata.routineAt, Nat.add_one_sub_one, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hit, Option.getD_some] using check

private theorem extend (text : Source) (frame : ParserState) (info : Metadata)
    (prior : Rows text info.routines) (scope : info.routines.length ≤ info.protectedRoutineCount)
    (live : (Specification.readMemberSignature text frame info).header.position ≠ 0) :
    Rows text (Specification.readMemberSignature text frame info).info.routines := by
  have read := Specification.readMemberSignature_exec text frame info
  obtain ⟨item, installed⟩ := DeclarationOrder.signature
    (fresh := Specification.protectedSignatureCalls.fresh) read live
  have fresh := fresh_member text frame info live
  rw [installed.rows]
  apply add prior scope
  simpa [Metadata.routineAt, installed.rows, List.getD_eq_getElem?_getD] using fresh

private def Before (text : Source) (state : Specification.State) : Prop :=
  Rows text state.info.routines ∧ state.info.routines.length ≤ state.info.protectedRoutineCount

private def Member (text : Source) : Specification.Step Specification.State Specification.State → Prop
  | .rejected _ => True
  | .finished state | .next state => Before text state

private theorem member (reader : BooleanElaboration.Native.Reader) (text : Source)
    (state : Specification.State) (prior : Before text state) :
    Member text (Specification.signatureStep (Specification.modelReaders reader) text state) := by
  dsimp only [Specification.signatureStep]
  split
  · split
    · trivial
    · exact prior
  · split
    · trivial
    · rename_i advanced
      have live := Nat.ne_of_gt (Nat.zero_lt_of_lt (Nat.lt_of_not_ge (not_or.mp advanced).1))
      split
      · trivial
      · split
        · trivial
        · exact ⟨extend _ _ _ prior.1 prior.2 live, Nat.le_refl _⟩

private theorem members {reader text before after}
    (read : Specification.MemberReads reader text before after) (prior : Before text before) :
    Before text after := by
  induction read with
  | @finished state _ parsed =>
    have valid := member reader text state prior
    rwa [parsed] at valid
  | @next state _ _ parsed _ ih =>
    have valid := member reader text state prior
    rw [parsed] at valid
    exact ih valid

private theorem retained {reader text state rows result}
    (trace : Specification.ComponentReads reader text state rows result)
    (live : result.exports.position ≠ 0) : result.info.routines = state.info.routines := by
  induction trace with
  | rejected => exact False.elim (live rfl)
  | finished parsed =>
    dsimp only [Specification.componentStep] at parsed
    split at parsed
    · cases parsed
      dsimp only [Specification.finish, Specification.finishWith]
      split <;> rfl
    · split at parsed <;> try contradiction
      split at parsed <;> contradiction
  | next parsed _ ih =>
    refine (ih live).trans ?_
    dsimp only [Specification.componentStep] at parsed
    split at parsed <;> try contradiction
    split at parsed <;> try contradiction
    split at parsed <;> try contradiction
    cases parsed
    rfl

variable {ctx : CurrentTools.Context} {sources : Bundle}

private theorem entered {text frame info state}
    (entry : Specification.start text frame info = .next state) (empty : info.routines = []) :
    Before text state := by
  dsimp only [Specification.start] at entry
  split at entry
  · contradiction
  · cases entry
    exact ⟨⟨by simp [empty], by simp [empty]⟩, by simp [empty]⟩

private theorem actions (r : Prefix ctx sources) :
    Rows (sources.prefix .packageSpecification) r.spec.info.routines := by
  obtain ⟨history⟩ := r.declaration
  rw [retained history.components r.present]
  exact (members history.members (entered history.entered r.first_fields.2.1)).1

end MemberNames

/-- The helper appends a fourth signature. Body completion and Main
preserve the three original protected names and the packed comparisons. -/
theorem Inventory.action_names (a : Inventory ctx sources) {i j : Nat}
    (order : i < j) (upper : j < 3) :
    sameName (metadataText (sources.pool.take sources.used))
      (a.original.finalInfo.routineAt (j + 1)).specName
      (a.original.finalInfo.routineAt (i + 1)).specName = false := by
  obtain ⟨item, added⟩ := DeclarationOrder.helper a.prefix
  have four : a.prefix.signature.info.routines.length = 4 := (roles a).1.routineCount
  rw [added.rows, List.length_append, List.length_singleton] at four
  have lo : i < a.prefix.spec.info.routines.length := by omega
  have hi : j < a.prefix.spec.info.routines.length := by omega
  have kept (k : Nat) (h : k < a.prefix.spec.info.routines.length) :
      (a.original.finalInfo.routineAt (k + 1)).specName =
        a.prefix.spec.info.routines[k].specName := by
    have name : (a.original.finalInfo.routineAt (k + 1)).specName =
        (a.prefix.signature.info.routineAt (k + 1)).specName := by
      have original := congrArg Routine.specName (a.routine_declaration (k + 1))
      exact original
    rw [name, Metadata.routineAt, added.rows, Nat.add_one_sub_one, List.getD_eq_getElem?_getD,
      List.getElem?_append_left h, List.getElem?_eq_getElem h]
    rfl
  have rows := MemberNames.actions a.prefix
  rw [kept j hi, kept i lo, ScalarReader.packed_eq a.original.valid
    (rows.valid _ (List.getElem_mem hi)) (rows.valid _ (List.getElem_mem lo))]
  exact List.pairwise_iff_getElem.mp rows.apart i j lo hi order

end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission
