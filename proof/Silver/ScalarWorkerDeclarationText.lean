module

public import Silver.ScalarWorkerDeclarationOperands
public import Silver.ScalarInitializerMainOperands

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached NativeText

def textReaders (w : PhysicalWorkers) (state : ParserState) : NativeTextObjects.Readers where
  character bytes p names scalars arrays cells elaborating facts count c catalog :=
    CharacterAtom.read bytes (PhysicalText.tables c names scalars arrays elaborating count c.contextFirst)
      (w.integerAt (inputs bytes state c cells catalog ⟨0, 0⟩) facts) p
  string bytes p _ _ _ _ cells _ _ facts _ c catalog :=
    (w.strings (inputs bytes state c cells catalog ⟨0, 0⟩) facts).expression p

def objectReaders (w : PhysicalWorkers) (state : ParserState) : NativeObjects.Readers :=
  ⟨integer w state, condition w state, conditionModel w state, textReaders w state⟩

private theorem textPosition {file : OriginalFile} {state : ParserState}
    (entered : file.first ≤ state.position) (bounded : state.position ≤ file.prefixBytes.length + 1) (kind : TextKind) :
    let p := kind.valueFirst file.prefixBytes state
    (p = 0 ∨ file.first ≤ p) ∧ p ≤ file.prefixBytes.length + 1 := by
  let t := file.prefixBytes
  refine ⟨?_, kind.valueFirst_bound ..⟩
  by_cases zero : kind.valueFirst t state = 0
  · exact Or.inl zero
  have named : declarationAfter t state ≠ 0 := by
    intro absent
    have colon : declarationColonAfter t state = 0 :=
      (congrArg (fun p => fixedAfter t p ":" false) absent).trans rfl
    have constant : declarationConstantAfter t state = 0 :=
      (congrArg (fun p => fixedAfter t p "constant" true) colon).trans rfl
    have base : (if declarationConstantAfter t state ≠ 0 then declarationConstantAfter t state
        else declarationColonAfter t state) = 0 := by simp [constant, colon]
    apply zero
    cases kind with
    | string =>
      change fixedAfter t (fixedAfter t _ "string" true) ":=" false = 0
      rw [base]
      rfl
    | character =>
      have head : (characterDeclarationParts t state).typeAfter = fixedAfter t (scalarDeclarationTypeFirst t state) "character" true := rfl
      change fixedAfter t (characterDeclarationParts t state).typeAfter ":=" false = 0
      rw [head]
      unfold scalarDeclarationTypeFirst
      rw [base]
      rfl
  exact Or.inr (Nat.le_trans entered (Nat.le_of_lt
    (kind.valueFirst_after bounded (Expressions.model_name_advances t (declarationFirst t state) named).2 zero)))

/-- The actual String call supplies its Integer_Hidden argument before testing
the declaration name. The normalized mask contributes exactly the written
Integer token, including when the scanner later rejects that name. -/
private theorem declarationHidden (t : Source) (s : ParserState) :
    (textObjectContext t s).integerHidden t = declarationIntegerHidden t s := by
  let f := declarationFirst t s
  let a := declarationAfter t s
  change (s.hiding.integerHidden || BooleanBindings.hidesInteger t s.booleanNames ||
    (decide ((if 0 < f ∧ f < a then f else 0) ≠ 0) &&
      Named.nameIs t (if 0 < f ∧ f < a then f else 0) (if 0 < f ∧ f < a then a else 0) _)) =
    (decide (f ≠ 0 ∧ a > f ∧ fixedAfter t f "integer" true = a) ||
      BooleanBindings.hidesInteger t s.booleanNames || s.hiding.integerHidden)
  by_cases span : 0 < f ∧ f < a
  · have present := Nat.ne_of_gt span.1
    have identifier : Named.identifierEnd t f = a := by
      change Named.identifierEnd t f = nameAfter t f
      simp only [nameAfter, present, ↓reduceIte]
    obtain ⟨bytes, parsed⟩ := Named.identifierEnd_sound t f (by rw [identifier]; omega)
    rw [identifier] at parsed
    have spelling := Expressions.nameIs_fixedAfter_of_identifier t f a bytes "integer" span.1 parsed
    rw [ite_eq_left span, ite_eq_left span, spelling]
    simp [present, span.2, Bool.or_comm, Bool.or_assoc]
  · have absent : ¬ (f ≠ 0 ∧ a > f ∧ fixedAfter t f "integer" true = a) :=
      fun hit => span ⟨Nat.pos_of_ne_zero hit.1, hit.2.1⟩
    simp [span, absent, Bool.or_comm]

private theorem fileAtPrefix (file : OriginalFile) : CatalogOperands.fileAt file file.prefixBytes = file :=
  ite_eq_left rfl

section
attribute [local irreducible] IntegerAdvances reachedSource integerResult

private theorem headerIntegerAdvances (file : OriginalFile) (c : ParseContext) (catalog : Visibility.Catalog)
    (facts : ActiveFlow) (cells : ArrayBindings.InitializerCells.Storage) (p : Nat) :
    IntegerAdvances file.prefixBytes p (CatalogOperands.calls file c catalog ⟨0,0⟩ facts cells).integer := by
  dsimp only [CatalogOperands.calls, NativeInput.callsAt, NativeInput.concrete]
  apply integer_result_advances

end

section
attribute [local irreducible] CatalogOperands.calls

/-- Character_At receives the original tables and interval pool on
every attempted declaration. Preserve the whole Atom, including its reads. -/
theorem characterInitializer {lib file state cells catalog} (h : Operands lib file state cells catalog)
    (entered : file.first ≤ state.position) (bounded : state.position ≤ file.prefixBytes.length + 1) :
    NativeTextObjects.characterResult (textReaders lib.toPhysicalWorkers state) file.prefixBytes state cells catalog =
      NativeTextObjects.characterResult (PhysicalText.readers file) file.prefixBytes state cells catalog := by
  let t := file.prefixBytes
  let c := textObjectContext t state
  let tables := PhysicalText.tables c state.names state.scalarNames state.arrayNames.table true c.declarationCount c.contextFirst
  let p := TextKind.character.valueFirst t state
  let a := inputs t state c cells catalog ⟨0, 0⟩
  let f := booleanDeclarationFacts state
  let actual := lib.integerAt a f
  let reference := (CatalogOperands.calls file c catalog ⟨0, 0⟩ f cells).integer
  change CharacterAtom.read t tables actual p =
    CharacterAtom.read t tables (CatalogOperands.calls (CatalogOperands.fileAt file t) c catalog ⟨0,0⟩ f cells).integer p
  rw [fileAtPrefix]
  have atP := textPosition entered bounded .character
  obtain zero | first := atP.1
  · have indexed (raw : Nat → ScalarExpression.Native.FullResult) :
        IndexedAtom.read t tables 0 true raw = ImageAtom.invalidAtom := by
      unfold IndexedAtom.read
      apply ite_eq_left
      exact List.any_eq_true.mpr ⟨.noProgress, by simp [IndexedAtom.tests], rfl⟩
    rw [show p = 0 from zero, CharacterAtom.read_step _ _ _ _ (Nat.zero_le _),
      CharacterAtom.read_step _ _ _ _ (Nat.zero_le _)]
    simp only [show fixedAfter t 0 "(" false = 0 from rfl, ite_eq_right (not_not_intro (rfl : (0 : Nat) = 0)),
      CharacterAtom.leaf, indexed]
  · have within : declarationAfter t state ≤ t.length + 1 := Expressions.model_name_valid _ _
    have self := selfMask t state (declarationFirst t state) (declarationAfter t state) within
    have empty : (⟨0,0⟩ : Named.NameState).Valid t := Or.inl ⟨rfl, rfl⟩
    apply CharacterAtom.read_suffix t tables p p actual reference (Nat.le_refl _) atP.2
    · intro q past limit
      exact (h.readers (declarationFirst t state) (declarationAfter t state) self ⟨0,0⟩ empty q
        (Nat.le_trans first past) limit).1
    · exact headerIntegerAdvances file c catalog f cells p

end

theorem characterDeclaration {lib file state cells catalog} (h : Operands lib file state cells catalog)
    (entered : file.first ≤ state.position) (bounded : state.position ≤ file.prefixBytes.length + 1) (arguments : Bool) :
    NativeTextObjects.character (textReaders lib.toPhysicalWorkers state) file.prefixBytes state cells arguments catalog =
      NativeTextObjects.character (PhysicalText.readers file) file.prefixBytes state cells arguments catalog := by
  exact congrArg (fun v : Atom => NativeTextObjects.finishCharacter file.prefixBytes state arguments v.toValueResult)
    (characterInitializer h entered bounded)

/-- Compare the physical Expression_At result, including endpoint and read
effects, before the String declaration applies its length and name guards. -/
theorem stringInitializer {lib file state cells catalog} (h : Operands lib file state cells catalog)
    (entered : file.first ≤ state.position) (bounded : state.position ≤ file.prefixBytes.length + 1) :
    NativeTextObjects.stringResult (textReaders lib.toPhysicalWorkers state) file.prefixBytes state cells catalog =
      NativeTextObjects.stringResult (PhysicalText.readers file) file.prefixBytes state cells catalog := by
  let t := file.prefixBytes
  let c := textObjectContext t state
  let ctx := context state c
  let f := booleanDeclarationFacts state
  let p := TextKind.string.valueFirst t state
  let policy : NativeInput.Policy := {mask := ⟨0,0⟩}
  let model := fun g => ArrayBindings.InitializerCells.flow c g cells
  let bodies := CatalogDeclarations.lookup catalog c.arrayTypes
  let lengths := initializerLengths t c
  have modeled : ctx.model = c := rfl
  have whereAt := textPosition entered bounded .string
  have within : declarationAfter t state ≤ t.length + 1 := Expressions.model_name_valid _ _
  have self := selfMask t state (declarationFirst t state) (declarationAfter t state) within
  have empty : (⟨0,0⟩ : Named.NameState).Valid t := Or.inl ⟨rfl, rfl⟩
  have domain := h.domain _ _ self ⟨0,0⟩ empty
  have worker := string_call lib file ctx cells catalog policy f model bodies lengths domain.1 domain.2.2.1
    (fun q first limit => by
      rw [modeled]
      exact h.readers _ _ self ⟨0,0⟩ empty q first limit) p whereAt.1 whereAt.2
  apply worker.trans
  rw [modeled]
  change _ = expression t true (fun i => ValueAtom.read t
    (PhysicalText.withHidden (PhysicalText.tables c state.names state.scalarNames state.arrayNames.table true
      c.declarationCount state.contextFirst) (declarationIntegerHidden t state)) i
      (CatalogOperands.calls (CatalogOperands.fileAt file t) c catalog ⟨0,0⟩ f cells).integer) p
  have hidden : c.integerHidden t = declarationIntegerHidden t state := declarationHidden t state
  rw [fileAtPrefix, show PhysicalText.tables c state.names state.scalarNames state.arrayNames.table true
      c.declarationCount state.contextFirst = c from rfl, ← hidden]
  let raw := (CatalogOperands.calls file c catalog ⟨0,0⟩ f cells).integer
  change expression t true (fun i => ValueAtom.read t c i raw) p =
    expression t true (fun i => ValueAtom.read t (PhysicalText.withHidden c (c.integerHidden t)) i raw) p
  exact congrArg (fun atom : Nat → Atom => expression t true atom p)
    (funext fun i => (PhysicalText.value_hidden t c i raw).symm)

theorem stringDeclaration {lib file state cells catalog} (h : Operands lib file state cells catalog)
    (entered : file.first ≤ state.position) (bounded : state.position ≤ file.prefixBytes.length + 1) (arguments : Bool) :
    NativeTextObjects.string (textReaders lib.toPhysicalWorkers state) file.prefixBytes state cells arguments catalog =
      NativeTextObjects.string (PhysicalText.readers file) file.prefixBytes state cells arguments catalog := by
  exact congrArg (fun v : NativeText.Result => NativeTextObjects.finishString file.prefixBytes state arguments v.toExpressionResult)
    (stringInitializer h entered bounded)

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
