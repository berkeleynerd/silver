module

public import Silver.ProtectedDeclarationMembers
public import Silver.ProtectedComponentScope

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification.DeclarationNative
open Compose ApplicationNative ApplicationPackageDeclarations Control
open Compose.Expressions (ValidText ValidCursor model_name_valid)
open ApplicationPackageProcedure (ProcedureCalls)
open ApplicationPackageNames (packageWord)
open ScalarFunctions.Initializers.PackageNoCalls (GlobalScope)

set_option backward.dsimp.instances true

abbrev ObjectWorker := Source → ParserState → PackageBindings.Metadata → Bool → ObjectResult

/-- Install the selected Package_Object_At worker at the native call site.
The declaration supplies the Protected_Component association. -/
def withObject (reader : BooleanElaboration.Native.Reader) (worker : ObjectWorker) : Calls Fn
  | _, .object => worker
  | ty, fn => functions reader ty fn

/-- The source is fixed at the original physical specification prefix. The
private frame can change when a member hides an export or a field is added. -/
private def InScope (source : Source) (ctx : Context) : Prop :=
  ctx.1 = source ∧ ReaderFrame ctx.1 ctx.2.inner ∧ GlobalScope ctx.1 ctx.2.inner

private def Preserved (source : Source) : Observation Context SpecificationResult → Prop
  | .returned _ => True
  | .next ctx | .exited ctx => InScope source ctx

private theorem start_scope (source : Source) (frame : ParserState) (metadata : PackageBindings.Metadata)
    (framed : ReaderFrame source frame) (scope : GlobalScope source frame) :
    Preserved source (entering source (start source frame metadata)) := by
  dsimp only [start]
  split
  · exact True.intro
  · let firstPos := skipAt source (packageWord source frame.position "protected")
    let lastPos := nameAfter source firstPos
    exact ⟨rfl, (framed.hidden_name (hideName source frame.hiding firstPos lastPos)).at_position
      (fixedAfter_result_bound source lastPos "is" true (by decide)),
      scope.rows, scope.strings, scope.dynamic, scope.arrays, scope.elaborated⟩

private theorem private_bound (source : Source) (position : Nat) :
    ValidCursor source (packageWord source position "private") := by
  dsimp only [packageWord]
  split
  · exact model_name_valid source _
  · exact Nat.zero_le _

private theorem member_scope (reader : BooleanElaboration.Native.Reader) (source : Source)
    (ctx : Context) (ok : InScope source ctx) : Preserved source (memberStep reader ctx) := by
  rcases ctx with ⟨t, state⟩
  obtain ⟨same, frame, scope⟩ := ok
  unfold memberStep
  split
  · dsimp only [signatureStep, modelReaders]
    split
    · split
      · exact True.intro
      · exact ⟨same, frame.at_position (private_bound t state.inner.position),
          scope.rows, scope.strings, scope.dynamic, scope.arrays, scope.elaborated⟩
    · split
      · exact True.intro
      · split
        · exact True.intro
        · split
          · exact True.intro
          · rename_i live
            have hidden := hidden_scope scope live
            exact ⟨same, (frame.hide_outer _ _ live).at_position
              (SignatureCursor.scoped_header (readMemberSignature_exec t state.inner state.info)),
              hidden.rows, hidden.strings, hidden.dynamic, hidden.arrays, hidden.elaborated⟩
  · exact ⟨same, frame, scope⟩

private theorem field_scope (reader : BooleanElaboration.Native.Reader) (source : Source)
    (valid : ValidText source) (ctx : Context) (ok : InScope source ctx) :
    Preserved source (fieldStep reader ctx) := by
  rcases ctx with ⟨t, state⟩
  obtain ⟨same, frame, scope⟩ := ok
  change t = source at same
  subst t
  unfold fieldStep
  dsimp only
  split
  · cases step : componentStep (modelReaders reader) source state with
    | rejected _ | finished _ => exact True.intro
    | next following =>
      obtain ⟨_, _, advanced, innerEq, _⟩ := accepted_component step
      rw [innerEq] at advanced
      change InScope source (source, following)
      dsimp only [InScope]
      rw [innerEq]
      exact ⟨rfl, component_scope valid frame scope (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advanced))⟩
  · exact ⟨rfl, frame, scope⟩

private def Live (source : Source) (s : Locals) := InScope source (context s)
private def Reached (source : Source) (t : Control.Transfer) := Preserved source (t.project context result)

/-- Transfer the complete loop, retaining the actual store on return and on
normal exit. Only continuing transfers must establish the next input frame. -/
private theorem transfer_loop {source : Source} {left right : Locals → Control.Transfer}
    (same : ∀ s, Live source s → left s = right s)
    (kept : ∀ s, Live source s → Reached source (right s))
    {s : Locals} {t : Control.Transfer} (entered : Live source s) (run : LoopExec left s t) :
    LoopExec right s t ∧ Reached source t := by
  induction run with
  | @returned before after eqn =>
    have step := (same before entered).symm.trans eqn
    exact ⟨.returned step, True.intro⟩
  | @exited before after eqn =>
    have step := (same before entered).symm.trans eqn
    exact ⟨.exited step, step ▸ kept before entered⟩
  | @next before after last eqn _ ih =>
    have step := (same before entered).symm.trans eqn
    have active := kept before entered
    rw [step] at active
    obtain ⟨tail, final⟩ := ih active
    exact ⟨.next step tail, final⟩

private theorem loop_iff {source : Source} {left right : Calls Fn} {procs : ProcedureCalls}
    {backing : Backing} {test : E .truth} {body : S} {afterA afterB done_ : Locals → Prop}
    (same : ∀ s, Live source s → whileStep left procs backing test body s =
      whileStep right procs backing test body s)
    (kept : ∀ s, Live source s → Reached source (whileStep right procs backing test body s))
    (after : ∀ s, Live source s → (afterA s ↔ afterB s))
    (store : Locals) (entered : Live source store) :
    whileExec left procs backing test body afterA done_ store ↔
      whileExec right procs backing test body afterB done_ store := by
  constructor
  · rintro ⟨t, run, value⟩
    obtain ⟨other, active⟩ := transfer_loop same kept entered run
    refine ⟨t, other, ?_⟩
    cases t with
    | next _ => exact value
    | returned _ => exact value
    | exited s => exact (after s active).mp value
  · rintro ⟨t, run, value⟩
    obtain ⟨other, active⟩ := transfer_loop (fun s live => (same s live).symm)
      (fun s live => (same s live).symm ▸ kept s live) entered run
    refine ⟨t, other, ?_⟩
    cases t with
    | next _ => exact value
    | returned _ => exact value
    | exited s => exact (after s active).mpr value

private theorem resume_iff {source : Source} {t : Control.Transfer} {nextA nextB done_ : Locals → Prop}
    (ok : Reached source t) (same : ∀ s, Live source s → (nextA s ↔ nextB s)) :
    t.resume nextA done_ (fun _ => False) ↔ t.resume nextB done_ (fun _ => False) := by
  cases t with
  | next s => exact same s ok
  | returned _ | exited _ => exact Iff.rfl

/-- Equality is needed at the input to Package_Object_At, including a
component whose name, initializer or subsequent literal guard is rejected. -/
def OnFrames (source : Source) (reader : BooleanElaboration.Native.Reader) (worker : ObjectWorker) : Prop :=
  ∀ frame, ReaderFrame source frame → GlobalScope source frame → ∀ metadata,
    worker source frame metadata true = readComponent reader source frame metadata

private theorem component_same (reader : BooleanElaboration.Native.Reader) (worker : ObjectWorker)
    (other : ProcedureCalls) (backing : Backing) (source : Source) (agree : OnFrames source reader worker)
    (s : Locals) (ok : Live source s) :
    whileStep (withObject reader worker) (procedures other) backing componentsGuard component s =
      whileStep (functions reader) (procedures other) backing componentsGuard component s := by
  obtain ⟨same, frame, scope⟩ := ok
  subst source
  have value : worker (s .source "text") (s .state "inner") (s .metadata "info") true =
      readComponent reader (s .source "text") (s .state "inner") (s .metadata "info") :=
    agree _ frame scope _
  unfold whileStep
  change (if componentsGuard.eval (functions reader) s then _ else _) = _
  split
  · unfold Statement.step component
    decl_values
    decl_lookups
    simp only [withObject, functions, value]
    rfl
  · rfl

private theorem private_scope (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls)
    (backing : Backing) (source : Source) (s : Locals) (ok : Live source s) :
    Reached source (privatePart.step (functions reader) (procedures other) backing s) := by
  obtain ⟨same, frame, scope⟩ := ok
  unfold Reached
  rw [transfer_observation, Statement.resume_step]
  unfold privatePart
  decl_values
  decl_lookups
  split
  · exact True.intro
  · exact ⟨same, frame.at_position (private_bound _ _),
      scope.rows, scope.strings, scope.dynamic, scope.arrays, scope.elaborated⟩

/- Only the component body calls the object worker. Compute the other
statements separately so that comparing the two call tables never requires
normalizing the continuation of a complete loop. -/
private theorem finish_same (reader : BooleanElaboration.Native.Reader) (worker : ObjectWorker)
    (procs : ProcedureCalls) (backing : Backing) (s : Locals) (done_ : Locals → Prop) :
    finish.eval (withObject reader worker) procs backing s done_ done_ (fun _ => False) =
      finish.eval (functions reader) procs backing s done_ done_ (fun _ => False) := by
  unfold finish
  decl_values
  dsimp only [withObject, functions] <;> rfl

private theorem private_same (reader : BooleanElaboration.Native.Reader) (worker : ObjectWorker)
    (procs : ProcedureCalls) (backing : Backing) (s : Locals) :
    privatePart.step (withObject reader worker) procs backing s =
      privatePart.step (functions reader) procs backing s := by
  unfold Statement.step privatePart
  decl_values
  dsimp only [withObject, functions] <;> rfl

private theorem member_same (reader : BooleanElaboration.Native.Reader) (worker : ObjectWorker)
    (procs : ProcedureCalls) (backing : Backing) (s : Locals) :
    whileStep (withObject reader worker) procs backing membersGuard member s =
      whileStep (functions reader) procs backing membersGuard member s := by
  unfold whileStep membersGuard Statement.step member
  decl_values
  dsimp only [withObject, functions] <;> rfl

private theorem enter_same (reader : BooleanElaboration.Native.Reader) (worker : ObjectWorker)
    (procs : ProcedureCalls) (backing : Backing) (s : Locals) :
    let entry := fun fs => declarations.foldl (Declaration.eval fs) s
    enter.step (withObject reader worker) procs backing (entry (withObject reader worker)) =
      enter.step (functions reader) procs backing (entry (functions reader)) := by
  dsimp only [Statement.step, enter, declarations]
  decl_values
  dsimp only [withObject, functions] <;> rfl

/-- Both loops execute with the supplied worker. All components receive the
frame left by the preceding member or field, including every earlier shadow. -/
theorem physical_exec (reader : BooleanElaboration.Native.Reader) (worker : ObjectWorker)
    (other : ProcedureCalls) (backing : Backing) (prior : Locals) (source : Source)
    (valid : ValidText source) (agree : OnFrames source reader worker)
    (frame : ParserState) (framed : ReaderFrame source frame) (scope : GlobalScope source frame)
    (incoming : PackageBindings.Metadata) (wanted : SpecificationResult) :
    procedure.Exec (withObject reader worker) (procedures other) backing
      (arguments prior source frame incoming) (fun store => wanted = result store) ↔
      wanted = read reader source frame incoming := by
  let native := withObject reader worker
  let model := functions reader
  let procs := procedures other
  let done_ := fun store => wanted = result store
  let fields := fun fs => whileExec fs procs backing componentsGuard component
    (fun s => finish.eval fs procs backing s done_ done_ (fun _ => False)) done_
  let middle := fun fs s => privatePart.eval fs procs backing s (fields fs) done_ (fun _ => False)
  let members := fun fs => whileExec fs procs backing membersGuard member (middle fs) done_
  let entry := fun fs => declarations.foldl (Declaration.eval fs) (arguments prior source frame incoming)
  have fieldsSame (s : Locals) (ok : Live source s) : fields native s ↔ fields model s := by
    refine loop_iff (component_same reader worker other backing source agree) ?_ ?_ s ok
    · intro before good
      unfold Reached
      rw [field_agrees]
      exact field_scope reader source valid (context before) good
    · intro after _
      exact Iff.of_eq (finish_same reader worker procs backing after done_)
  have middleSame (s : Locals) (ok : Live source s) : middle native s ↔ middle model s := by
    unfold middle
    rw [← Statement.resume_step, ← Statement.resume_step]
    unfold native
    rw [private_same]
    exact resume_iff (private_scope reader other backing source s ok) fieldsSame
  have membersSame (s : Locals) (ok : Live source s) : members native s ↔ members model s := by
    refine loop_iff (left := native) (right := model) (test := membersGuard) (body := member)
      (fun s _ => member_same reader worker procs backing s) ?_ middleSame s ok
    intro before good
    unfold Reached model procs
    rw [member_agrees]
    exact member_scope reader source (context before) good
  have entered : Reached source (enter.step model procs backing (entry model)) := by
    unfold Reached model procs entry
    rw [transfer_observation, Statement.resume_step, enter_observation]
    exact start_scope source frame incoming framed scope
  refine Iff.trans ?_ (procedure_exec reader other backing prior source frame incoming wanted)
  change enter.eval native procs backing (entry native) (members native) done_ (fun _ => False) ↔
     enter.eval model procs backing (entry model) (members model) done_ (fun _ => False)
  rw [← Statement.resume_step, ← Statement.resume_step]
  unfold native entry
  rw [enter_same]
  exact resume_iff entered membersSame

end Silver.Packages.ProtectedObjects.Specification.DeclarationNative
