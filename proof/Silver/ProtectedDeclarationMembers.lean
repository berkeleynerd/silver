module

public import Silver.ProtectedDeclarationComponents

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification.DeclarationNative
open Compose ApplicationNative ApplicationPackageDeclarations Control
open ApplicationPackageProcedure (ProcedureCalls)
open ApplicationPackageNames (packageWord)

def hasMember (ctx : Context) : Prop :=
  ctx.2.inner.position ≠ 0 ∧ packageWord ctx.1 ctx.2.inner.position "private" = 0

instance (ctx : Context) : Decidable (hasMember ctx) := by unfold hasMember; infer_instance

def memberStep (reader : BooleanElaboration.Native.Reader) (ctx : Context) : Observation Context SpecificationResult :=
  if hasMember ctx then entering ctx.1 (signatureStep (modelReaders reader) ctx.1 ctx.2) else .exited ctx

theorem member_agrees (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls)
    (backing : Backing) (store : Locals) :
    (whileStep (functions reader) (procedures other) backing membersGuard member store).project context result =
      memberStep reader (context store) := by
  unfold whileStep memberStep
  have same : membersGuard.eval (functions reader) store = true ↔ hasMember (context store) := member_guard ..
  by_cases inside : membersGuard.eval (functions reader) store = true
  · rw [ite_eq_left inside, ite_eq_left (same.mp inside), transfer_observation, Statement.resume_step]
    exact member_observation reader other backing store inside
  · rw [ite_eq_right inside, ite_eq_right (fun h => inside (same.mpr h))]
    rfl

def membersValue (reader : BooleanElaboration.Native.Reader) (ctx : Context) := readMembers reader ctx.1 ctx.2

def privateValue (reader : BooleanElaboration.Native.Reader) (ctx : Context) : SpecificationResult :=
  let position := packageWord ctx.1 ctx.2.inner.position "private"
  if ctx.2.info.routines.length = 0 ∨ position = 0 then rejectedSpecification ctx.2.info
  else readComponents reader ctx.1 {ctx.2 with inner := {ctx.2.inner with position}}

theorem member_transition (reader : BooleanElaboration.Native.Reader) (ctx : Context) :
    Transition rank (membersValue reader) (privateValue reader) ctx (memberStep reader ctx) := by
  obtain ⟨source, state⟩ := ctx
  unfold memberStep
  by_cases inside : hasMember (source, state)
  · rw [ite_eq_left inside]
    cases step : signatureStep (modelReaders reader) source state with
    | rejected info =>
      change rejectedSpecification info = readMembers reader source state
      rw [readMembers, step]
    | next next =>
      obtain ⟨advanced, bounded⟩ := member_progress (reader := reader) step
      change source.length + 1 - next.inner.position < source.length + 1 - state.inner.position ∧
        readMembers reader source next = readMembers reader source state
      refine ⟨by omega, ?_⟩
      conv => rhs; rw [readMembers, step]
    | finished last =>
      have absent : ¬(state.inner.position = 0 ∨ packageWord source state.inner.position "private" ≠ 0) :=
        fun h => h.elim inside.1 (fun noPrivate => noPrivate inside.2)
      dsimp only [signatureStep] at step
      rw [ite_eq_right absent] at step
      split at step
      · contradiction
      · split at step
        · contradiction
        · split at step <;> contradiction
  · rw [ite_eq_right inside]
    have stopped : state.inner.position = 0 ∨ packageWord source state.inner.position "private" ≠ 0 := by
      by_cases zero : state.inner.position = 0
      · exact Or.inl zero
      · exact Or.inr (fun privateWord => inside ⟨zero, privateWord⟩)
    change privateValue reader (source, state) = readMembers reader source state
    by_cases missing : state.info.routines.length = 0 ∨ packageWord source state.inner.position "private" = 0
    · have ended : signatureStep (modelReaders reader) source state = .rejected state.info := by
        dsimp only [signatureStep]
        rw [ite_eq_left stopped, ite_eq_left missing]
      rw [readMembers, ended]
      exact ite_eq_left missing
    · have ended : signatureStep (modelReaders reader) source state = .finished
          {state with inner := {state.inner with position := packageWord source state.inner.position "private"}} := by
        dsimp only [signatureStep]
        rw [ite_eq_left stopped, ite_eq_right missing]
      rw [readMembers, ended]
      exact ite_eq_right missing

private def fieldLoop (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls)
    (backing : Backing) (wanted : SpecificationResult) (store : Locals) : Prop :=
  let done_ := fun last => wanted = result last
  whileExec (functions reader) (procedures other) backing componentsGuard component
    (fun s => finish.eval (functions reader) (procedures other) backing s done_ done_ (fun _ => False)) done_ store

private def afterMembers (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls)
    (backing : Backing) (wanted : SpecificationResult) (store : Locals) : Prop :=
  privatePart.eval (functions reader) (procedures other) backing store (fieldLoop reader other backing wanted)
    (fun last => wanted = result last) (fun _ => False)

private theorem after_members (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls)
    (backing : Backing) (wanted : SpecificationResult) (store : Locals) :
    afterMembers reader other backing wanted store ↔ wanted = privateValue reader (context store) := by
  have fields : fieldLoop reader other backing wanted = fun s => wanted = fieldsValue reader (context s) :=
    funext (fun s => propext (fields_exec reader other backing s wanted))
  unfold afterMembers
  rw [fields]
  unfold privatePart privateValue fieldsValue
  decl_values
  decl_lookups
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  split <;> rfl

private theorem members_exec (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls)
    (backing : Backing) (wanted : SpecificationResult) (store : Locals) :
    whileExec (functions reader) (procedures other) backing membersGuard member
      (afterMembers reader other backing wanted) (fun last => wanted = result last) store ↔
      wanted = membersValue reader (context store) :=
  while_value reader other backing membersGuard member (memberStep reader)
    (member_agrees reader other backing) (membersValue reader) (privateValue reader) (member_transition reader)
    (afterMembers reader other backing wanted) wanted (after_members reader other backing wanted) store

/-- The result of the two successive native while loops includes every metadata
write made before a rejecting return. Both loops terminate on the source cursor. -/
theorem procedure_exec (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls) (backing : Backing)
    (prior : Locals) (source : Source) (frame : ParserState) (incoming : PackageBindings.Metadata)
    (wanted : SpecificationResult) :
    procedure.Exec (functions reader) (procedures other) backing (arguments prior source frame incoming)
      (fun store => wanted = result store) ↔ wanted = read reader source frame incoming := by
  let done_ := fun store => wanted = result store
  let entry := declarations.foldl (Declaration.eval (functions reader)) (arguments prior source frame incoming)
  let next := whileExec (functions reader) (procedures other) backing membersGuard member
    (afterMembers reader other backing wanted) done_
  change enter.eval (functions reader) (procedures other) backing entry next done_ (fun _ => False) ↔ _
  have members : next = fun store => wanted = membersValue reader (context store) :=
    funext (fun store => propext (members_exec reader other backing wanted store))
  rw [members]
  unfold enter read start
  dsimp only [entry, done_, membersValue, declarations, arguments]
  decl_values
  decl_lookups
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', or_assoc]
  split <;> rfl

end Silver.Packages.ProtectedObjects.Specification.DeclarationNative
