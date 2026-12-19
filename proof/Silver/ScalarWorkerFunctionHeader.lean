module

public import Silver.ScalarWorkerExecution
public import Silver.ProtectedOrdinaryBlockSource

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.FunctionSource
open Compose Compose.Expressions PackageBindings ApplicationPackageNames ApplicationPackageBodies
open ApplicationPackageDeclarations
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

/-- The semantic signature uses precisely the checked slice of the
original formal table, including the declared result bounds. -/
theorem signature {info : Metadata}
    (kind : (info.routineAt 4).kind = .function)
    (first : (info.routineAt 4).formalFirst = 3)
    (count : (info.routineAt 4).count = 1)
    (input : (info.parameterAt 3).kind = .integer)
    (domain : (info.parameterAt 3).bounds = .full)
    (output : (info.routineAt 4).resultKind = .integer)
    (result : (info.routineAt 4).resultBounds = .full) :
    (info.routineAt 4).signature info = .function computeSignature := by
  simp only [Routine.signature, kind, Routine.formals, count, first, List.range_one, List.map_cons,
    List.map_nil, Nat.add_zero, Formal.domain, input, domain, Routine.resultDomain, output, result]
  rfl

theorem signed {text : Source} {globals : ParserState} {info : Metadata}
    (count : info.completed = 3)
    (sig : (info.routineAt 4).signature info = .function computeSignature) :
    let h := packageHeader text globals info
    h.item.signature h.signature.info = .function computeSignature ∧ h.item.kind = .function := by
  let h := packageHeader text globals info
  have tables : CompletedTables info h.signature.info := readSignature_tables text globals info
  have project (rows : List Routine) : routineDeclaration (rows.getD 3 {}) =
      (rows.map routineDeclaration).getD 3 (routineDeclaration {}) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases rows[3]? <;> rfl
  have index : h.index = 4 := by change info.completed + 1 = 4; omega
  have stored : routineDeclaration h.item = routineDeclaration (info.routineAt 4) := by
    rw [PackageHeader.item, index]
    change routineDeclaration (h.signature.info.routines.getD 3 {}) =
      routineDeclaration (info.routines.getD 3 {})
    rw [project, tables.routineDeclarations, project]
  have projected := congrArg (Routine.signature info) stored
  have equality : h.item.signature info = (info.routineAt 4).signature info := projected
  have exactSignature : h.item.signature h.signature.info = .function computeSignature :=
    (signature_stable tables.declared _).trans (equality.trans sig)
  refine ⟨exactSignature, ?_⟩
  change h.item.kind = .function
  cases kind : h.item.kind with
  | function => rfl
  | procedure => simp only [Routine.signature, kind, reduceCtorEq] at exactSignature

/- A successful completion header's cursor is immediately after the
"is" following its recorded result name. Carry only the slot and table
through the formal loop. Early failure cannot produce this cursor. -/
private def Pending (info : Metadata) (state : SignatureState) : Prop :=
  state.routineId = info.completed + 1 ∧ state.info.routines = info.routines

private def Start (info : Metadata) : SignatureStart → Prop
  | .returned result => result.header.position = 0
  | .ready state | .loop state => Pending info state

private def Step (info : Metadata) : SignatureStep → Prop
  | .returned result => result.header.position = 0
  | .ready state | .next state => Pending info state

private def Exit (info : Metadata) : SignatureExit → Prop
  | .returned result => result.header.position = 0
  | .ready state => Pending info state

private theorem start (calls : SignatureCalls) (text : Source) (outer : ParserState) (info : Metadata) :
    Start info (signatureStart calls text outer info true) := by
  dsimp only [signatureStart, startSignatureBody]
  simp only [↓reduceIte]
  repeat' first | rfl | exact And.intro rfl rfl | split

private theorem store (calls : SignatureCalls) (text : Source) (before : Nat) (state : SignatureState)
    (first last slot mode mark) {info : Metadata} (current : Pending info state) :
    Step info (storeFormal calls text true before state first last slot mode mark) := by
  dsimp only [storeFormal, finishFormal]
  simp only [Bool.true_and, ↓reduceIte]
  repeat' first | rfl | exact current | assumption | split

private theorem iteration (calls : SignatureCalls) (text : Source) (state : SignatureState)
    {info : Metadata} (current : Pending info state) : Step info (signatureStep calls text true state) := by
  dsimp only [signatureStep, readFormalName, readFormalType]
  repeat' first | rfl | assumption | exact store _ _ _ _ _ _ _ _ _ current | split

private theorem loop {calls text state exit info} (exec : SignatureLoop calls text true state exit)
    (current : Pending info state) : Exit info exit := by
  induction exec with
  | returned parsed =>
    have outcome := iteration calls text _ current
    rwa [parsed] at outcome
  | ready parsed =>
    have outcome := iteration calls text _ current
    rwa [parsed] at outcome
  | next parsed _ tail =>
    have outcome := iteration calls text _ current
    rw [parsed] at outcome
    exact tail outcome

private theorem end_mark (text : Source) (frame : ParserState) (info : Metadata) (position : Nat) :
    (packageTypeAt text frame info position).after = (packageTypeAt text frame info position).name.after := by
  dsimp only [packageTypeAt]
  repeat' first | rfl | split

private def CursorAfter (text : Source) (info : Metadata) (result : SignatureResult) : Prop :=
  let item := result.info.routineAt (info.completed + 1)
  result.header.position ≠ 0 → item.kind = .function → entryAt text item.bodyFirst = false →
    result.header.position = fixedAfter text item.bodyResultName.after "is" true

private theorem finish (text : Source) (outer : ParserState) (state : SignatureState)
    {info : Metadata} (room : info.completed < info.routines.length) (current : Pending info state) :
    CursorAfter text info (finishSignature modelSignatureCalls text outer true state) := by
  have assigned (item : Routine) :
      ({state.info with routines := state.info.routines.set (state.routineId - 1) item} : Metadata).routineAt
        (info.completed + 1) = item := by
    have slot : info.completed < state.info.routines.length := by rw [current.2]; exact room
    simp only [Metadata.routineAt, current.1, Nat.add_one_sub_one, List.getD_eq_getElem?_getD,
      List.getElem?_set_self slot, Option.getD_some]
  have failed : CursorAfter text info (rejectedSignature state.info) := fun live => (live rfl).elim
  dsimp only [finishSignature]
  simp only [Bool.true_and, ↓reduceIte, decide_eq_true_eq]
  split
  · exact failed
  cases kind : state.item.kind with
  | procedure =>
    simp [kind]
    split
    · exact failed
    unfold CursorAfter
    dsimp only
    rw [assigned, kind]
    intro _ impossible
    contradiction
  | function =>
    simp only [true_and, ↓reduceIte]
    repeat' first | exact failed | split
    unfold CursorAfter
    dsimp only
    rw [assigned]
    intro _ _ ordinary
    dsimp only at ordinary
    simp only [modelSignatureCalls, ShellToken.word, tokenAfter, afterBarrier, ordinary, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, end_mark]

private theorem cursor {text outer} {info : Metadata} {result}
    (room : info.completed < info.routines.length)
    (run : SignatureExec modelSignatureCalls text outer info true result) :
    CursorAfter text info result := by
  have entered := start modelSignatureCalls text outer info
  unfold SignatureExec at run
  cases initial : signatureStart modelSignatureCalls text outer info true with
  | returned failed =>
    simp only [initial] at entered run
    subst result
    exact fun live => (live entered).elim
  | ready state =>
    simp only [initial] at entered run
    subst result
    exact finish text outer state room entered
  | loop state =>
    simp only [initial] at entered run
    obtain ⟨exit, executed, returned⟩ := run
    have done := loop executed entered
    cases exit with
    | returned failed =>
      subst result
      exact fun live => (live done).elim
    | ready finalState =>
      subst result
      exact finish text outer finalState room done

/-- Read the post-completion guard at the original return subtype. It
excludes the expression-function branch at the actual dispatch cursor. -/
theorem not_selected {text globals expression calls} {info : Metadata} {out : CompletionResult}
    (count : info.completed = 3)
    (read : Completion.run expression calls text globals info = out)
    (live : out.globals.position ≠ 0)
    (ordinary : entryAt text (out.info.routineAt 4).bodyFirst = false)
    (closed : fixedAfter text (fixedAfter text (out.info.routineAt 4).bodyResultName.after "is" true)
      "(" false = 0) :
    ¬selected text (packageHeader text globals info) := by
  let h := packageHeader text globals info
  have reached : (Completion.run expression calls text globals info).globals.position ≠ 0 := read ▸ live
  obtain ⟨room, signed, _, framed, result, _, installed⟩ := Completion.accepted_arm reached
  obtain ⟨advance, _, _, stored⟩ := result.stored (text := text) (globals := globals) room
  have row : out.info.routineAt 4 = result.routine h := by
    rw [← read, installed, ← show (result.install h globals).info.completed = 4 from
      advance.trans (by rw [count])]
    exact stored
  rw [row] at ordinary closed
  intro chosen
  have position := cursor room (readSignature_exec text globals info true) signed chosen.1 ordinary
  have frame : h.frame.position = h.signature.header.position :=
    (packageHeader_source ⟨room, signed, (Completion.accepted_arm reached).2.2.1, framed, chosen⟩).2.2.1
  apply chosen.2
  change fixedAfter text h.frame.position "(" false = 0
  rw [frame]
  change fixedAfter text (readSignature text globals info true).header.position "(" false = 0
  rw [position]
  exact closed

end Silver.Packages.ProtectedObjects.ScalarWorkers.FunctionSource
