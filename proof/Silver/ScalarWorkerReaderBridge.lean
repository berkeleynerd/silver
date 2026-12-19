module

public import Silver.ScalarWorkerReaderPacked
public import Silver.ScalarWorkerReaderNative

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks.ScalarReader.Bridge

open PackageBindings ApplicationPackageNames

set_option maxRecDepth 8192

def localName (c : Native.Lexical.Library) (text : Source) (info : Metadata)
    (a b name : NameSpan) : Bool :=
  Native.Lexical.allowed c (metadataText text) name (unitName info) info.protectedObject &&
  !c.packages.sameName (metadataText text) name (info.routineAt 4).specName &&
  !c.packages.sameName (metadataText text) name a &&
  !c.packages.sameName (metadataText text) name b

theorem localName_eq (c : Native.Lexical.Library) (text : Source) (info : Metadata)
    (a b name : NameSpan) :
    localName c text info a b name = privateName text name info [a,b] := by
  simp only [localName, Native.Lexical.allowed_bytes, c.same, privateName,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

def frame (c : Native.Lexical.Library) (text : Source) (info : Metadata) (a b : NameSpan)
    (s : Sites) : Bool :=
  localName c text info a b s.request && localName c text info a b s.candidate &&
    !c.packages.sameName (metadataText text) s.request s.candidate

def calls (c : Native.Lexical.Library) (text : Source) (info : Metadata) (s : Sites) : Bool :=
  c.packages.sameName (metadataText text) s.takeActual s.request &&
  c.packages.sameName (metadataText text) s.assignmentTarget s.candidate &&
  c.packages.sameName (metadataText text) s.functionName (info.routineAt 4).specName &&
  c.packages.sameName (metadataText text) s.functionActual s.request &&
  c.packages.sameName (metadataText text) s.publishObject info.protectedObject &&
  c.packages.sameName (metadataText text) s.publishName (info.routineAt 3).specName &&
  c.packages.sameName (metadataText text) s.publishActual s.candidate

private theorem parts (c : Native.Lexical.Library) (text : Source) (info : Metadata) (a b : NameSpan)
    (sites : Option Sites) :
    sites.all (bindings text info [a,b]) =
      (sites.all (frame c text info a b) && sites.all (calls c text info)) := by
  cases sites with
  | none => rfl
  | some s =>
    simp only [Option.all_some, bindings, frame, calls, localName_eq, c.same, Bool.and_assoc]

/-- Evaluate the early exits in Scalar_Body in their native order. Its
last mark supplies the caller's nonzero test, including a failed mark
after an otherwise correct closing name. -/
def check (c : Native.Lexical.Library) (p : Parsed) (text : Source) (info : Metadata)
    (a b d : NameSpan) : Option (Worker × Nat) :=
  let w := p.worker d
  if c.packages.sameName (metadataText text) p.completion d then
    if p.sites.all (frame c text info a b) then
      if c.packages.sameName (metadataText text) p.objectName info.protectedObject ∧
          c.packages.sameName (metadataText text) p.operationName (info.routineAt w.target).specName then
        if p.sites.all (calls c text info) then
          if c.packages.sameName (metadataText text) p.closing d then
            if p.after ≠ 0 then some (w,p.after) else none
          else none
        else none
      else none
    else none
  else none

private theorem combine {α : Type} (a b : Prop) [Decidable a] [Decidable b] (x : Option α) :
    (if a then if b then x else none else none) = (if a ∧ b then x else none) := by
  by_cases h : a <;> simp [h]

theorem check_eq (c : Native.Lexical.Library) (p : Parsed) (text : Source) (info : Metadata)
    (a b d : NameSpan) :
    check c p text info a b d = p.check text info [a,b] d := by
  simp only [check, Parsed.check, c.same, combine, parts c, Bool.and_eq_true,
    and_assoc, and_left_comm, and_comm]

def readPair (c : Native.Lexical.Library) (text : Source) (start : Nat) (info : Metadata)
    (a b : NameSpan) : Option (List Worker) := do
  let (first, p) ← check c (readParsed c text start) text info a b a
  let (second, q) ← check c (readParsed c text p) text info a b b
  if first.target = second.target ∨
      Native.Lexical.close Native.declaration c text q (unitName info) = false then none
  else some [first,second]

theorem pair_eq (c : Native.Lexical.Library) {text} (valid : Names.ValidText text)
    (start : Nat) (info : Metadata) (a b : NameSpan) :
    readPair c text start info a b = grammar.readPair text start info a b := by
  simp only [readPair, check_eq, parsed_eq c valid, Native.Lexical.footer_eq c valid,
    Grammar.readPair, Grammar.readBody]

def readCompletions (c : Native.Lexical.Library) (text : Source) (valid : Names.ValidText text)
    (start : Nat) (info : Metadata) (ds : List NameSpan) : List Worker :=
  match ds with
  | [a,b] =>
    let item := info.routineAt 4
    if info.protectedRoutineCount = 3 ∧ info.routines.length = 4 ∧ info.completed = 4 ∧
        readBlock c text valid item.bodyAfter item.bodyFirst false
    then (readPair c text start info a b).getD [] else []
  | _ => []

theorem completions_eq (c : Native.Lexical.Library) {text} (valid : Names.ValidText text)
    (start : Nat) (info : Metadata) (ds : List NameSpan) :
    readCompletions c text valid start info ds = completions text start info ds := by
  rcases ds with _ | ⟨a, _ | ⟨b, _ | ⟨d, tail⟩⟩⟩
  · rfl
  · rfl
  · simp only [readCompletions, pair_eq c valid, readBlock_eq, completions, Grammar.completions,
      Grammar.loopFreeBlock] <;> split <;> rename_i guard <;> simp only [guard, true_and, ↓reduceIte]
  · rfl

/-- The lexical library is interpreted on every valid unit prefix.
All task-reader operands use the same checked token plan as the complete
compiler-source equality, including on failure and on an empty cursor. -/
theorem correspondence (c : Native.Lexical.Library) :
    Native.Lexical.Checked ∧
    ∀ text, ∀ valid : Names.ValidText text, ∀ start,
      (∀ steps ∈ grammar.operands, steps.foldl (Native.Lexical.take c text) start =
        Native.scan text start steps) ∧
      (∀ info, readDeclarations c text start info = declarations text start info) ∧
      (∀ info ds, readCompletions c text valid start info ds = completions text start info ds) ∧
      (∀ info ds, readCompletions c text valid start info ds ≠ [] →
        Complete text start info ds (readCompletions c text valid start info ds)) := by
  refine ⟨Native.Lexical.checked, fun text valid start =>
    ⟨scans c valid start, declarations_eq c valid start, completions_eq c valid start, ?_⟩⟩
  intro info ds present
  rw [completions_eq] at present ⊢
  exact completions_sound present

end Silver.Packages.ProtectedObjects.StaticTasks.ScalarReader.Bridge
