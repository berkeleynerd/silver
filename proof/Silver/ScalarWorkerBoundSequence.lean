module

public import Silver.ScalarWorkerBoundHeader
public import Silver.ScalarWorkerBoundBody

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission.DeclarationOrder

open Compose PackageBindings ApplicationPackageDeclarations ApplicationPackageNames ApplicationUnits
open ScalarFunctions.Initializers.MainPhysical.Application

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

structure Rows (items : List Routine) (params : List Formal) : Prop where
  order : items.Pairwise (fun a b => a.specAfter ≤ b.specFirst)
  single : ∀ item ∈ items, item.count = 1 →
    Window params item.formalFirst item.specName.after item.specAfter

structure Before (state : Specification.State) : Prop where
  rows : Rows state.info.routines state.info.parameters
  earlier : ∀ item ∈ state.info.routines, item.specAfter ≤ state.inner.position

theorem add {state result item} (prior : Before state)
    (step : Added state.info state.inner.position result item)
    (advanced : state.inner.position < result.header.position) :
    Rows result.info.routines result.info.parameters ∧
      ∀ r ∈ result.info.routines, r.specAfter ≤ result.header.position := by
  rw [step.rows]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine List.pairwise_append.mpr ⟨prior.rows.order, by simp, ?_⟩
    intro r mem s last
    obtain rfl := List.mem_singleton.mp last
    exact Nat.le_trans (prior.earlier r mem) step.start
  · intro r mem count
    rcases List.mem_append.mp mem with old | last
    · exact (prior.rows.single r old count).extend step.params
    · obtain rfl := List.mem_singleton.mp last
      exact step.single count
  · intro r mem
    rcases List.mem_append.mp mem with old | last
    · exact Nat.le_trans (prior.earlier r old) (Nat.le_of_lt advanced)
    · obtain rfl := List.mem_singleton.mp last
      exact Nat.le_of_eq step.stop

private theorem entered {text frame info state} (read : Specification.start text frame info = .next state)
    (empty : info.routines = []) : Before state := by
  dsimp only [Specification.start] at read
  split at read
  · contradiction
  · cases read
    exact ⟨⟨by simp [empty], by simp [empty]⟩, by simp [empty]⟩

private def Member : Specification.Step Specification.State Specification.State → Prop
  | .rejected _ => True
  | .finished state => Rows state.info.routines state.info.parameters
  | .next state => Before state

private theorem member (reader : BooleanElaboration.Native.Reader) (text : Source)
    (state : Specification.State) (initial : Before state) :
    Member (Specification.signatureStep (Specification.modelReaders reader) text state) := by
  dsimp only [Specification.signatureStep]
  split
  · split
    · exact True.intro
    · exact initial.rows
  · split
    · exact True.intro
    · rename_i advanced
      have live : (Specification.readMemberSignature text state.inner state.info).header.position ≠ 0 :=
        Nat.ne_of_gt (Nat.zero_lt_of_lt (Nat.lt_of_not_ge (not_or.mp advanced).1))
      have read := Specification.readMemberSignature_exec text state.inner state.info
      obtain ⟨_, installed⟩ := signature (fresh := Specification.protectedSignatureCalls.fresh) read live
      obtain ⟨rows, earlier⟩ := add initial installed (Nat.lt_of_not_ge (not_or.mp advanced).1)
      split
      · exact True.intro
      · split
        · exact True.intro
        · exact ⟨rows, earlier⟩

private theorem members {reader text before after}
    (read : Specification.MemberReads reader text before after) (initial : Before before) :
    Rows after.info.routines after.info.parameters := by
  induction read with
  | @finished state privatePart step =>
    have valid := member reader text state initial
    rwa [step] at valid
  | @next state following privatePart step _ ih =>
    have valid := member reader text state initial
    rw [step] at valid
    exact ih valid

private theorem finished {text} {state : Specification.State}
    (initial : Rows state.info.routines state.info.parameters)
    (live : (Specification.finish text state).exports.position ≠ 0) :
    Rows (Specification.finish text state).info.routines (Specification.finish text state).info.parameters := by
  dsimp only [Specification.finish, Specification.finishWith] at live ⊢
  split at live
  · exact False.elim (live rfl)
  · rename_i passed
    rw [ite_eq_right passed]
    exact initial

private theorem components {reader text state rows result}
    (trace : Specification.ComponentReads reader text state rows result)
    (initial : Rows state.info.routines state.info.parameters) (live : result.exports.position ≠ 0) :
    Rows result.info.routines result.info.parameters := by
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
    exact initial

variable {ctx : CurrentTools.Context} {sources : Bundle}

theorem protected_rows (r : Prefix ctx sources) : Rows r.spec.info.routines r.spec.info.parameters := by
  obtain ⟨history⟩ := r.declaration
  exact components history.components (members history.members
    (entered history.entered r.first_fields.2.1)) r.present

theorem helper (r : Prefix ctx sources) :
    ∃ item, Added r.spec.info r.spec.exports.position r.signature item :=
  signature (fresh := modelSignatureCalls.fresh)
    (readSignature_exec (sources.prefix .packageSpecification) r.spec.exports r.spec.info false) r.written

end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission.DeclarationOrder
