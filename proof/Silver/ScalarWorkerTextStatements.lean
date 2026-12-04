module

public import Silver.ScalarWorkerStatementCalls

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached
open ScalarExpression.Native ApplicationPackages NativeText

private theorem character_zero (text : Source) (ctx : ParseContext) (read : Nat → FullResult) :
    CharacterAtom.read text ctx read 0 = ImageAtom.invalidAtom := by
  rw [CharacterAtom.read_step text ctx read 0 (Nat.zero_le _)]
  simp [CharacterAtom.leaf, IndexedAtom.headAt, skipAt, fixedAfter, characterLiteralAfter, nameAfter,
    lookupName, IndexedAtom.read, IndexedAtom.tests, IndexedAtom.Test.eval]

theorem OperandFrame.Agreement.character {file r lib} (h : OperandFrame.Agreement (file := file) r lib)
    {p} (cursor : Position file p) :
    CharacterAtom.read file.prefixBytes r.context.model (lib.integerAt r.inputs r.facts) p =
      CharacterAtom.read file.prefixBytes r.context.model r.reference.integer p := by
  obtain rfl | ⟨first, bound⟩ := cursor
  · rw [character_zero, character_zero]
  · exact CharacterAtom.read_suffix _ _ p p _ _ (Nat.le_refl _) bound
      (fun q past limit => (h.suffix q (Nat.le_trans first past) limit).1) (r.advances p)

private theorem element_equal {file r lib} (h : OperandFrame.Agreement (file := file) r lib) {p}
    (first : file.first ≤ p) :
    IndexedAtom.read file.prefixBytes r.context.model p true (lib.integerAt r.inputs r.facts) =
      IndexedAtom.read file.prefixBytes r.context.model p true r.reference.integer :=
  IndexedAtom.read_suffix _ _ p p true _ _ (Nat.le_refl _)
    (fun q past limit => (h.suffix q (Nat.le_trans first past) limit).1) (r.advances p)

attribute [local irreducible] OperandFrame.reference reachedSource integerResult ValueAtom.readInFlow

private theorem element_position {file} (r : OperandFrame file) (p : Nat) (atP : Position file p) :
    Position file (IndexedAtom.read file.prefixBytes r.context.model p true r.reference.integer).after := by
  let h := IndexedAtom.headAt file.prefixBytes r.context.model p
  have start : Position file h.start := atP.afterName.token "(" false (by decide)
  have next : Position file (fixedAfter file.prefixBytes (r.reference.integer h.start).after ")" false) :=
    (r.integerPosition start).token ")" false (by decide)
  unfold IndexedAtom.read
  dsimp only
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  simp only [↓reduceIte]
  split
  · exact Or.inl rfl
  · change Position file (fixedAfter file.prefixBytes (r.reference.integer h.start).after ")" false)
    exact next

attribute [local irreducible] IndexedAtom.read

attribute [local semireducible] OperandFrame.reference

private theorem text_integer {file} (s : BasicStatement.Site file) :
    (statementFrame s NativeInput.ordinary).reference.integer =
      fun p => integerResult s.text.origin s.text.static s.text.flow (s.text.grammar.read p) := by
  rfl

private theorem char_arm {file} (s : BasicStatement.Site file) (lib : PhysicalLibrary)
    (calls : (statementFrame s NativeInput.ordinary).Agreement lib) (target p mask) (cursor : Position file p) :
    TextAssignment.Native.charArm file.prefixBytes (textReaders lib.toPhysicalWorkers file.prefixBytes s.ctx s.catalog
        s.before.scan.facts).character s.before target p mask =
      TextAssignment.Native.charArm file.prefixBytes s.text.read.character s.before target p mask := by
  have value := calls.character (cursor.token ":=" false (by decide))
  rw [text_integer] at value
  unfold TextAssignment.Native.charArm
  dsimp only [textReaders, TextAssignment.Site.read, TextAssignment.Native.ordinary]
  rw [show CharacterAtom.read file.prefixBytes s.ctx.model
      (lib.integerAt (bodyInputs file.prefixBytes s.ctx s.catalog NativeInput.ordinary) s.before.scan.facts)
      (fixedAfter file.prefixBytes p ":=" false) = _ from value]
  rfl

/-- The true target kind selects Character_At, Indexed_At followed by
Character_At, or the physical String scanner. Failed targets and failed
indexes preserve both the native early-return and the original RHS cursor. -/
theorem text_statement {file} (s : BasicStatement.Site file) (lib : PhysicalLibrary)
    (first : file.first ≤ s.before.scan.position) (bound : s.before.scan.position ≤ file.prefixBytes.length + 1)
    (calls : (statementFrame s NativeInput.ordinary).Agreement lib) :
    TextAssignment.Native.arm file.prefixBytes s.ctx s.before
        (textReaders lib.toPhysicalWorkers file.prefixBytes s.ctx s.catalog s.before.scan.facts) =
      TextAssignment.Native.arm file.prefixBytes s.ctx s.before s.text.read := by
  let r := statementFrame s NativeInput.ordinary
  let actual := textReaders lib.toPhysicalWorkers file.prefixBytes s.ctx s.catalog s.before.scan.facts
  let t := stringAssignmentTarget file.prefixBytes s.ctx.model s.before.scan
  let row := (s.ctx.names.get t.target).getD {}
  unfold TextAssignment.Native.arm
  split
  · rfl
  rw [ScalarBodyNative.stringTargetEval_model]
  change (if t.target = 0 then _ else (TextAssignment.Native.branch _ row t.position).run _ s.before row
      ⟨t.position, t.target⟩ actual) =
    (if t.target = 0 then _ else (TextAssignment.Native.branch _ row t.position).run _ s.before row
      ⟨t.position, t.target⟩ s.text.read)
  split
  · rfl
  rename_i named
  obtain ⟨name, _, _, ending, _⟩ := TextAssignment.Native.writable_target named
  have extent := name.source.extent bound
  have nameEnd : Position file t.position := Or.inr ⟨ending ▸ Nat.le_trans first (Nat.le_of_lt extent.1), ending ▸ extent.2⟩
  cases TextAssignment.Native.branch file.prefixBytes row t.position with
  | character => exact char_arm s lib calls t.target t.position s.before.readEffect nameEnd
  | whole =>
    have same : actual.string (fixedAfter file.prefixBytes t.position ":=" false) =
        s.text.read.string (fixedAfter file.prefixBytes t.position ":=" false) :=
      calls.string (nameEnd.token ":=" false (by decide))
    simp only [TextAssignment.Native.Branch.run, same]
  | element =>
    have part := element_equal calls first
    have next := element_position r _ (Or.inr ⟨first, bound⟩)
    rw [text_integer] at part next
    have same : actual.element s.before.scan.position = s.text.read.element s.before.scan.position := part
    have inside : Position file (s.text.read.element s.before.scan.position).after := next
    simp only [TextAssignment.Native.Branch.run, same]
    exact char_arm s lib calls _ _ _ inside

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
