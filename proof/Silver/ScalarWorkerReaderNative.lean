module

public import Silver.ScalarWorkerReaderBlock
public import Silver.StaticTaskLexical

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks.ScalarReader

open PackageBindings ApplicationPackageNames

set_option maxRecDepth 8192

/-- The declaration list and every distinct operand sequence in the
completion. In particular assignment is a single contiguous token. -/
def Grammar.operands (g : Grammar) : List (List Native.Token) :=
  [g.task, g.separator, g.separator ++ g.task, g.head, g.intro, g.probe, g.localType, g.opening,
    g.selector, g.actual, g.nextStatement, g.assign, g.finishActual, g.finishLoop, g.finishTask]

namespace Bridge

private def legal : Native.Token → Bool
  | .keyword s => decide (Names.ValidWord s)
  | _ => true

private theorem scan_eq (c : Native.Lexical.Library) {text} (valid : Names.ValidText text)
    (steps : List Native.Token) (checked : steps.all legal = true) (pos : Nat) :
    steps.foldl (Native.Lexical.take c text) pos = Native.scan text pos steps := by
  induction steps generalizing pos with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at checked
    have token : Native.Lexical.TokenDomain t := by
      cases t with
      | keyword s =>
        change Names.ValidWord s
        exact of_decide_eq_true checked.1
      | _ => trivial
    rw [List.foldl_cons, Native.Lexical.take_eq c valid pos t token]
    exact ih checked.2 _

theorem scans (c : Native.Lexical.Library) {text} (valid : Names.ValidText text) (pos : Nat) :
    ∀ steps ∈ grammar.operands,
      steps.foldl (Native.Lexical.take c text) pos = Native.scan text pos steps := by
  have checked : grammar.operands.all (fun steps => steps.all legal) = true := by decide
  intro steps member
  exact scan_eq c valid steps (List.all_eq_true.mp checked steps member) pos

def readDeclarations (c : Native.Lexical.Library) (text : Source) (start : Nat) (info : Metadata) :
    List NameSpan :=
  let a := Native.Lexical.identifier.eval c text
    (grammar.task.foldl (Native.Lexical.take c text) start)
  let b := Native.Lexical.identifier.eval c text
    ((grammar.separator ++ grammar.task).foldl (Native.Lexical.take c text) a.after)
  let p := grammar.separator.foldl (Native.Lexical.take c text) b.after
  if info.protectedRoutineCount = 3 ∧ info.routines.length = 4 ∧
      Native.Lexical.allowed c (metadataText text) a (unitName info) info.protectedObject ∧
      Native.Lexical.allowed c (metadataText text) b (unitName info) info.protectedObject ∧
      c.packages.sameName (metadataText text) a b = false ∧
      c.packages.sameName (metadataText text) a (info.routineAt 4).specName = false ∧
      c.packages.sameName (metadataText text) b (info.routineAt 4).specName = false ∧
      Native.Lexical.close Native.declaration c text p (unitName info)
  then [a,b] else []

theorem declarations_eq (c : Native.Lexical.Library) {text} (valid : Names.ValidText text)
    (start : Nat) (info : Metadata) :
    readDeclarations c text start info = declarations text start info := by
  have task (p) := scans c valid p grammar.task (by simp [Grammar.operands])
  have sep (p) := scans c valid p grammar.separator (by simp [Grammar.operands])
  simp only [readDeclarations, List.foldl_append, task, sep, Native.Lexical.identifier_eq c valid,
    Native.Lexical.allowed_bytes, c.same, Native.Lexical.footer_eq c valid,
    declarations, Grammar.declarations, choose]

private theorem trivia (c : Native.Lexical.Library) {text} (valid : Names.ValidText text)
    (p : Nat) (lo : 1 ≤ p) (hi : p ≤ text.length + 1) :
    c.names.skipTrivia text p = Cursor.triviaPosition text p := by
  rw [c.lexical.skipTrivia text valid p lo hi, c.lexical.trivia text valid p lo hi]

/-- Use the native names library on every iteration. A failed match may
leave its own cursor anywhere. Only the returned span is observed. -/
def readBlock (c : Native.Lexical.Library) (text : Source) (valid : Names.ValidText text)
    (stop pos : Nat) (seen : Bool) : Bool :=
  if pos = 0 ∨ stop > text.length + 1 then false else
  if pos ≥ stop then seen else
  let p := c.names.skipTrivia text pos
  if p ≥ stop then seen else
  let name := Native.Lexical.identifier.eval c text p
  if name.first ≠ 0 ∧ name.after > p then
    if Native.Lexical.testName c text name grammar.loopWord then false
    else readBlock c text valid stop name.after
      (if Native.Lexical.testName c text name grammar.blockWord then true else seen)
  else readBlock c text valid stop (p + 1) seen
termination_by stop - pos
decreasing_by
  all_goals
    have lo : 1 ≤ pos := by omega
    have hi : pos ≤ text.length + 1 := by omega
    have lower := (Cursor.triviaPosition_bounds text pos lo hi).1
    rw [← trivia c valid pos lo hi] at lower
    try dsimp (config := {zetaDelta := true}) only at *
    omega

theorem readBlock_eq (c : Native.Lexical.Library) {text} (valid : Names.ValidText text)
    (stop pos : Nat) (seen : Bool) :
    readBlock c text valid stop pos seen = grammar.block text stop pos seen := by
  rw [readBlock, Grammar.block]
  by_cases failed : pos = 0 ∨ stop > text.length + 1
  · simp only [failed, ↓reduceIte]
  by_cases closed : pos ≥ stop
  · simp only [failed, closed, ↓reduceIte]
  have lo : 1 ≤ pos := by omega
  have hi : pos ≤ text.length + 1 := by omega
  have lower := (Cursor.triviaPosition_bounds text pos lo hi).1
  simp only [failed, closed, ↓reduceIte, trivia c valid pos lo hi, Native.Lexical.identifier_eq c valid]
  by_cases done : Cursor.triviaPosition text pos ≥ stop
  · simp only [done, ↓reduceIte]
  simp only [done, ↓reduceIte]
  by_cases live : (Reader.identifier text (Cursor.triviaPosition text pos)).first ≠ 0 ∧
      (Reader.identifier text (Cursor.triviaPosition text pos)).after > Cursor.triviaPosition text pos
  · have span := Native.Lexical.identifier_span text _ live.1
    simp only [ite_eq_left live, Native.Lexical.testName_eq c valid span grammar.loopWord (by decide),
      Native.Lexical.testName_eq c valid span grammar.blockWord (by decide)]
    split
    · rfl
    have assign (b : Bool) : (if b then true else seen) = (seen || b) := by cases b <;> simp
    rw [assign]
    exact readBlock_eq c valid stop _ _
  · simp only [live, ↓reduceIte]
    exact readBlock_eq c valid stop _ seen
termination_by stop - pos
decreasing_by all_goals omega

def readLocals (c : Native.Lexical.Library) (text : Source) (p : Nat) :
    Option (NameSpan × NameSpan) × Nat :=
  let move := Native.Lexical.take c text
  let get := Native.Lexical.identifier.eval c text
  if grammar.probe.foldl move p ≠ 0 then (none, p) else
  let request := get p
  let candidate := get (grammar.localType.foldl move request.after)
  (some (request, candidate), grammar.localType.foldl move candidate.after)

theorem locals_eq (c : Native.Lexical.Library) {text} (valid : Names.ValidText text) (p : Nat) :
    readLocals c text p = grammar.variables text p := by
  have probe (p) := scans c valid p grammar.probe (by simp [Grammar.operands])
  have localType (p) := scans c valid p grammar.localType (by simp [Grammar.operands])
  simp only [readLocals, probe, localType, Native.Lexical.identifier_eq c valid, Grammar.variables]

def readCalls (c : Native.Lexical.Library) (text : Source) (pos : Nat) :
    Option (NameSpan × NameSpan) → Option Sites × Nat
  | none => (none, pos)
  | some (request, candidate) =>
    let move := Native.Lexical.take c text
    let get := Native.Lexical.identifier.eval c text
    let takeActual := get (grammar.actual.foldl move pos)
    let assignmentTarget := get (grammar.nextStatement.foldl move takeActual.after)
    let functionName := get (grammar.assign.foldl move assignmentTarget.after)
    let functionActual := get (grammar.actual.foldl move functionName.after)
    let publishObject := get (grammar.nextStatement.foldl move functionActual.after)
    let publishName := get (grammar.selector.foldl move publishObject.after)
    let publishActual := get (grammar.actual.foldl move publishName.after)
    (some ⟨request, candidate, takeActual, assignmentTarget, functionName, functionActual,
      publishObject, publishName, publishActual⟩, grammar.finishActual.foldl move publishActual.after)

theorem calls_eq (c : Native.Lexical.Library) {text} (valid : Names.ValidText text)
    (p : Nat) (vars : Option (NameSpan × NameSpan)) :
    readCalls c text p vars = grammar.statements text p vars := by
  rcases vars with _ | ⟨request,candidate⟩
  · rfl
  have actual (p) := scans c valid p grammar.actual (by simp [Grammar.operands])
  have next (p) := scans c valid p grammar.nextStatement (by simp [Grammar.operands])
  have assign (p) := scans c valid p grammar.assign (by simp [Grammar.operands])
  have select (p) := scans c valid p grammar.selector (by simp [Grammar.operands])
  have finish (p) := scans c valid p grammar.finishActual (by simp [Grammar.operands])
  simp only [readCalls, actual, next, assign, select, finish, Native.Lexical.identifier_eq c valid,
    Grammar.statements]

def readParsed (c : Native.Lexical.Library) (text : Source) (start : Nat) : Parsed :=
  let move := Native.Lexical.take c text
  let get := Native.Lexical.identifier.eval c text
  let completion := get (grammar.head.foldl move start)
  let vars := readLocals c text (grammar.intro.foldl move completion.after)
  let objectName := get (grammar.opening.foldl move vars.2)
  let operationName := get (grammar.selector.foldl move objectName.after)
  let result := readCalls c text operationName.after vars.1
  let closing := get (grammar.finishTask.foldl move (grammar.finishLoop.foldl move result.2))
  ⟨completion, objectName, operationName, result.1, closing, grammar.separator.foldl move closing.after⟩

theorem parsed_eq (c : Native.Lexical.Library) {text} (valid : Names.ValidText text) (start : Nat) :
    readParsed c text start = grammar.parse text start := by
  have head (p) := scans c valid p grammar.head (by simp [Grammar.operands])
  have intro (p) := scans c valid p grammar.intro (by simp [Grammar.operands])
  have opening (p) := scans c valid p grammar.opening (by simp [Grammar.operands])
  have select (p) := scans c valid p grammar.selector (by simp [Grammar.operands])
  have finish (p) := scans c valid p grammar.finishLoop (by simp [Grammar.operands])
  have ending (p) := scans c valid p grammar.finishTask (by simp [Grammar.operands])
  have sep (p) := scans c valid p grammar.separator (by simp [Grammar.operands])
  simp only [readParsed, head, intro, opening, select, finish, ending, sep, Native.Lexical.identifier_eq c valid,
    locals_eq c valid, calls_eq c valid, Grammar.parse]

end Bridge
end Silver.Packages.ProtectedObjects.StaticTasks.ScalarReader
