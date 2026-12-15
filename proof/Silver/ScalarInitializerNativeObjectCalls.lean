module

public import Silver.ScalarInitializerNativeArrayReads
public import Silver.ScalarInitializerNativeTextGuards
public import Silver.ScalarInitializerMainChoices

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.NativeObjects
open Occurrence Occurrence.Mixed Predicate Compose

structure Readers where
  integer : NativeInteger.Reader
  condition : NativeBoolean.Reader
  conditionModel : NativeArrayReads.ModelReader
  text : NativeTextObjects.Readers

/-- All primitive helpers read the same incoming Parser_State. The physical
Array_Names.Values field joins the other control fields at this cursor. -/
def Readers.calls (r : Readers) (cells : ArrayBindings.InitializerCells.Storage)
    (functions : Mixed.FunctionBodyNative.Calls) (procedures : Mixed.ProcedureBodyNative.Calls) : MainDispatch.Calls where
  function := functions
  procedure := procedures
  integer := fun text s arguments catalog => NativeInteger.declaration r.integer text s cells arguments catalog
  array := fun text s arguments catalog =>
    (NativeArrayReads.object r.integer r.conditionModel text s cells (arrayDeclarationParts text s) arguments catalog).control
  boolean := fun text s arguments catalog => NativeBoolean.run r.condition text s cells arguments catalog
  character := fun text s arguments catalog => NativeTextObjects.character r.text text s cells arguments catalog
  string := fun text s arguments catalog => NativeTextObjects.string r.text text s cells arguments catalog

/-- The original Add_Binding stores the lower endpoints and the source
cursor, length and mutability metadata. A named Character reference can
have a nonzero reference and read mask even when it installs the same
object metadata as the literal with the same value. -/
def characterFields (v : ValueResult) : ValueResult :=
  {after := v.after, valueFirst := v.valueFirst, staticLength := v.staticLength, dynamicSeen := v.dynamicSeen,
   firstIndex := .singleton v.firstIndex.lower, lastIndex := .singleton v.lastIndex.lower}

def stringFields (v : ExpressionResult) : ExpressionResult := {v with namedSeen := false}

def characterStored (v : NativeText.Atom) : NativeText.Atom :=
  (characterFields v.toValueResult).withReads v.reads

def stringStored (v : NativeText.Result) : NativeText.Result :=
  ⟨stringFields v.toExpressionResult, v.reads⟩

theorem character_fields (text : Source) (s : ParserState) (arguments : Bool) (v : NativeText.Atom) :
    NativeTextObjects.finishCharacter text s arguments v =
      NativeTextObjects.finishCharacter text s arguments (characterStored v) := rfl

theorem string_fields (text : Source) (s : ParserState) (arguments : Bool) (v : NativeText.Result) :
    NativeTextObjects.finishString text s arguments v =
      NativeTextObjects.finishString text s arguments (stringStored v) := rfl

/-- Only accepted declarations install operand fields. A native reader can retain a
partially read value when it returns a zero cursor. Both guards must still agree. -/
structure Installation {α : Type} (allowed : α → Prop) (fields : α → α) (native source : α) : Prop where
  accepted : allowed native ↔ allowed source
  stored : allowed native → fields native = fields source

abbrev CharacterInstallation (text : Source) (s : ParserState) (args : Bool) :=
  Installation (fun v : NativeText.Atom => NativeTextObjects.characterAllowed text s args v.toValueResult) characterStored

abbrev StringInstallation (text : Source) (s : ParserState) (args : Bool) :=
  Installation (fun v : NativeText.Result => NativeTextObjects.stringAllowed text s args v.toExpressionResult) stringStored

theorem CharacterInstallation.result {text s args native source} (same : CharacterInstallation text s args native source) :
    NativeTextObjects.finishCharacter text s args native = NativeTextObjects.finishCharacter text s args source := by
  by_cases ok : NativeTextObjects.characterAllowed text s args native.toValueResult
  · exact (character_fields ..).trans ((congrArg (NativeTextObjects.finishCharacter text s args) (same.stored ok)).trans
      (character_fields ..).symm)
  · simp only [NativeTextObjects.finishCharacter, ite_eq_right ok, ite_eq_right (fun h => ok (same.accepted.mpr h))]

theorem StringInstallation.result {text s args native source} (same : StringInstallation text s args native source) :
    NativeTextObjects.finishString text s args native = NativeTextObjects.finishString text s args source := by
  by_cases ok : NativeTextObjects.stringAllowed text s args native.toExpressionResult
  · exact (string_fields ..).trans ((congrArg (NativeTextObjects.finishString text s args) (same.stored ok)).trans
      (string_fields ..).symm)
  · simp only [NativeTextObjects.finishString, ite_eq_right ok, ite_eq_right (fun h => ok (same.accepted.mpr h))]

theorem characterPosition {text : Source} {s : ParserState} {args : Bool} {v : NativeText.Atom} :
    (NativeTextObjects.finishCharacter text s args v).position ≠ 0 ↔ NativeTextObjects.characterAllowed text s args v.toValueResult := by
  unfold NativeTextObjects.finishCharacter
  split
  · rename_i allowed
    exact ⟨fun _ => allowed, fun _ => Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) allowed.2)⟩
  · rename_i denied
    exact ⟨fun falseCursor => False.elim (falseCursor rfl), fun h => False.elim (denied h)⟩

theorem stringPosition {text : Source} {s : ParserState} {args : Bool} {v : NativeText.Result} :
    (NativeTextObjects.finishString text s args v).position ≠ 0 ↔ NativeTextObjects.stringAllowed text s args v.toExpressionResult := by
  unfold NativeTextObjects.finishString
  split
  · rename_i allowed
    exact ⟨fun _ => allowed, fun _ => allowed.2.1⟩
  · rename_i denied
    exact ⟨fun falseCursor => False.elim (falseCursor rfl), fun h => False.elim (denied h)⟩

/-- Rejection at the original declaration produces no candidate. On its
successful branch the semantic reader must recover all installed fields. -/
theorem CharacterInstallation.of_native {text : Source} {s : ParserState} {args : Bool} {native source : NativeText.Atom}
    (fields : NativeTextObjects.characterAllowed text s args native.toValueResult → characterStored native = characterStored source) :
    CharacterInstallation text s args native
      (if (NativeTextObjects.finishCharacter text s args native).position ≠ 0 then source else invalidValue.withNoReads) := by
  by_cases keep : NativeTextObjects.characterAllowed text s args native.toValueResult
  · rw [ite_eq_left (characterPosition.mpr keep)]
    have ok : NativeTextObjects.characterAllowed text s args (characterStored native).toValueResult := keep
    rw [fields keep] at ok
    exact ⟨⟨fun _ => ok, fun _ => keep⟩, fields⟩
  · rw [ite_eq_right (fun nonzero => keep (characterPosition.mp nonzero))]
    exact ⟨⟨fun h => False.elim (keep h), fun impossible => False.elim (Nat.not_lt_zero _ impossible.2)⟩,
      fun h => False.elim (keep h)⟩

theorem StringInstallation.of_native {text : Source} {s : ParserState} {args : Bool} {native source : NativeText.Result}
    (fields : NativeTextObjects.stringAllowed text s args native.toExpressionResult → stringStored native = stringStored source) :
    StringInstallation text s args native
      (if (NativeTextObjects.finishString text s args native).position ≠ 0 then source else NativeText.invalid) := by
  by_cases keep : NativeTextObjects.stringAllowed text s args native.toExpressionResult
  · rw [ite_eq_left (stringPosition.mpr keep)]
    have ok : NativeTextObjects.stringAllowed text s args (stringStored native).toExpressionResult := keep
    rw [fields keep] at ok
    exact ⟨⟨fun _ => ok, fun _ => keep⟩, fields⟩
  · rw [ite_eq_right (fun nonzero => keep (stringPosition.mp nonzero))]
    exact ⟨⟨fun h => False.elim (keep h), fun impossible => False.elim (impossible.2.1 rfl)⟩, fun h => False.elim (keep h)⟩

/-- These premises refer to the operand readers at their actual arguments.
The successful and rejected whole-object helper results and Main's selected
arm are derived below. -/
structure At (r : Readers) (file : OriginalFile) (s : ParserState) (before : Facts) (ctx : EntryContext)
    (scope : Scope) (g : StoredReaders file) (catalog : Visibility.Catalog) (arguments : Bool) (accepted : TextKind → Bool) : Prop where
  integer : let h := integerHeader file.prefixBytes s
    h.allowed file.prefixBytes s arguments = true →
    NativeArrayReads.integerRaw r.integer file.prefixBytes s before.cells h.valueFirst h.name.first h.name.after catalog =
      NativeInteger.Operand.fromSource (scope.caller ctx before) (NativeInteger.checkedOperand file s before ctx scope g)
  boolean : let h := booleanDeclarationParts file.prefixBytes s
    booleanDeclarationReady file.prefixBytes s arguments h = true →
    let checked := Mixed.checkBoolean (booleanDeclarationGrammar s g.booleans) (scope.caller ctx before)
      (scope.earlier (Packages.initialState ctx.schema)) h.valueFirst (initializerFlow s h.first h.after before.cells)
    NativeBoolean.observed (r.condition file.prefixBytes (booleanDeclarationContext s h) h.valueFirst
      (booleanDeclarationFacts s) s.scalarNames.length before.cells catalog) =
        (NativeBoolean.cursor checked, NativeBoolean.effects checked)
  arrayInteger : let p := arrayDeclarationParts file.prefixBytes s
    let caller := scope.caller ctx before
    ArrayDeclarationReady file.prefixBytes s arguments p → arrayComponentsFirst file.prefixBytes s p ≠ 0 →
    ∀ start, arrayComponentsFirst file.prefixBytes s p ≤ start → start ≤ file.prefixBytes.length + 1 →
      NativeArrayReads.integerRaw r.integer file.prefixBytes s before.cells start p.first p.after catalog =
      NativeInteger.Operand.fromSource caller (Mixed.checkInteger (arrayComponentGrammar s p g.integers) caller
        (scope.earlier (Packages.initialState ctx.schema)) start (initializerFlow s p.first p.after before.cells))
  arrayBoolean : let p := arrayDeclarationParts file.prefixBytes s
    BooleanArrayDeclarationReady file.prefixBytes s arguments p → arrayComponentsFirst file.prefixBytes s p ≠ 0 →
    ∀ start, arrayComponentsFirst file.prefixBytes s p ≤ start → start ≤ file.prefixBytes.length + 1 →
      let value := NativeArrayReads.booleanModel r.conditionModel file.prefixBytes s before.cells start p.first p.after catalog
      let checked := Mixed.checkBoolean (arrayBooleanGrammar s p g.booleans) (scope.caller ctx before)
        (scope.earlier (Packages.initialState ctx.schema)) start (initializerFlow s p.first p.after before.cells)
      (value.1, DeclarationEffects.ofReads value.2) = (NativeBoolean.cursor checked, NativeBoolean.effects checked)
  character : CharacterInstallation file.prefixBytes s arguments
    (NativeTextObjects.characterResult r.text file.prefixBytes s before.cells catalog)
    (if accepted .character then NativeTextObjects.characterValueOf (NativeTextObjects.operand file s before ctx scope .character g) else invalidValue.withNoReads)
  string : StringInstallation file.prefixBytes s arguments
    (NativeTextObjects.stringResult r.text file.prefixBytes s before.cells catalog)
    (if accepted .string then NativeTextObjects.stringValueOf (NativeTextObjects.operand file s before ctx scope .string g) else NativeText.invalid)

abbrev Control (file : OriginalFile) (s : ParserState) (before : Facts) (ctx : EntryContext) (scope : Scope) :=
  fun value : StoredObject => value.control file s (scope.caller ctx before)

private theorem integerReading (file : OriginalFile) (arguments : Bool) (s : ParserState) (before : Facts)
    (ctx : EntryContext) (scope : Scope) (g : StoredReaders file) :
    MainDispatch.project (fun r : MainDispatch.ObjectAt file arguments s before ctx scope g => Control file s before ctx scope r.val)
      (MainDispatch.ObjectKind.integer.read file arguments s before ctx scope g) =
      MainDispatch.project (fun r : IntegerDeclarationRead => r.nextState (scope.caller ctx before) s)
        (readIntegerDeclaration file arguments s before ctx scope g.integers) := by
  simp only [MainDispatch.ObjectKind.read]
  split <;> rename_i found <;> (conv => rhs; rw [found]) <;> rfl

private theorem arrayReading (file : OriginalFile) (arguments : Bool) (s : ParserState) (before : Facts)
    (ctx : EntryContext) (scope : Scope) (g : StoredReaders file) :
    MainDispatch.project (fun r : MainDispatch.ObjectAt file arguments s before ctx scope g => Control file s before ctx scope r.val)
      (MainDispatch.ObjectKind.array.read file arguments s before ctx scope g) =
      (NativeArrayObjects.project (NativeArrayObjects.readingState file s before.cells)
        (readArrayDeclaration file arguments s before ctx scope g.integers g.booleans)).control := by
  simp only [MainDispatch.ObjectKind.read]
  split <;> rename_i found <;> (conv => rhs; rw [found]) <;> rfl

private theorem booleanReading (file : OriginalFile) (arguments : Bool) (s : ParserState) (before : Facts)
    (ctx : EntryContext) (scope : Scope) (g : StoredReaders file) :
    MainDispatch.project (fun r : MainDispatch.ObjectAt file arguments s before ctx scope g => Control file s before ctx scope r.val)
      (MainDispatch.ObjectKind.boolean.read file arguments s before ctx scope g) =
      MainDispatch.project (fun r : BooleanDeclarationRead => r.nextState file s)
        (readBooleanDeclaration file arguments s before ctx scope g.booleans) := by
  simp only [MainDispatch.ObjectKind.read]
  split <;> rename_i found <;> (conv => rhs; rw [found]) <;> rfl

private theorem textReading (file : OriginalFile) (arguments : Bool) (s : ParserState) (before : Facts)
    (ctx : EntryContext) (scope : Scope) (g : StoredReaders file) (kind : TextKind) :
    MainDispatch.project (fun r : MainDispatch.ObjectAt file arguments s before ctx scope g => Control file s before ctx scope r.val)
      ((match kind with | .character => MainDispatch.ObjectKind.character | .string => .string).read file arguments s before ctx scope g) =
      MainDispatch.project (fun r : TextObjectRead => r.nextState file.prefixBytes s kind)
        (readTextObject file arguments s before ctx scope kind g.integers) := by
  cases kind <;> simp only [MainDispatch.ObjectKind.read] <;> split <;> rename_i found <;> (conv => rhs; rw [found]) <;> rfl

attribute [local irreducible] integerHeader arrayDeclarationParts booleanDeclarationParts

theorem At.objects {r file s before ctx scope g accepted} (arguments : Bool) (library : PackageBindings.Metadata)
    (functions : Mixed.FunctionBodyNative.Calls) (procedures : Mixed.ProcedureBodyNative.Calls)
    (source : At r file s before ctx scope g (mainCatalog s library) arguments accepted) :
    MainDispatch.ObjectResults (r.calls before.cells functions procedures) file.prefixBytes s arguments library
      (fun row : MainDispatch.ObjectAt file arguments s before ctx scope g => Control file s before ctx scope row.val)
      (MainDispatch.ObjectKind.guarded accepted (MainDispatch.ObjectKind.read file arguments s before ctx scope g)) := by
  let c := mainCatalog s library
  let t := file.prefixBytes
  let h := integerHeader t s
  constructor
  · simp only [MainDispatch.ObjectKind.guarded]
    rw [integerReading]
    change (NativeInteger.Frame.mk t s arguments h
      (NativeArrayReads.integerRaw r.integer t s before.cells h.valueFirst h.name.first h.name.after c)).run = _
    exact (NativeInteger.Frame.run_congr source.integer).trans (NativeInteger.projected file arguments s before ctx scope g)
  · simp only [MainDispatch.ObjectKind.guarded]
    rw [arrayReading]
    exact congrArg NativeArrayObjects.State.control
      (NativeArrayReads.source file arguments s before ctx scope g c source.arrayInteger source.arrayBoolean)
  · simp only [MainDispatch.ObjectKind.guarded]
    rw [booleanReading]
    change NativeBoolean.run r.condition t s before.cells arguments c = _
    rw [NativeBoolean.run_eq]
    exact (NativeBoolean.finish_congr source.boolean).trans (NativeBoolean.projected file arguments s before ctx scope g)
  · change NativeTextObjects.finishCharacter t s arguments _ = _
    apply source.character.result.trans
    cases gate : accepted .character
    · simp only [MainDispatch.ObjectKind.guarded, gate, Bool.false_eq_true, ↓reduceIte]
      exact ite_eq_right (fun ok => Nat.not_lt_zero _ ok.2)
    · simp only [MainDispatch.ObjectKind.guarded, gate, ↓reduceIte]
      exact (NativeTextObjects.character_projected file s before ctx scope arguments g).trans (textReading _ _ _ _ _ _ _ .character).symm
  · change NativeTextObjects.finishString t s arguments _ = _
    apply source.string.result.trans
    cases gate : accepted .string
    · simp only [MainDispatch.ObjectKind.guarded, gate, Bool.false_eq_true, ↓reduceIte]
      exact ite_eq_right (fun ok => ok.2.1 rfl)
    · simp only [MainDispatch.ObjectKind.guarded, gate, ↓reduceIte]
      exact (NativeTextObjects.string_projected file s before ctx scope arguments g).trans (textReading _ _ _ _ _ _ _ .string).symm

end Silver.ScalarFunctions.Initializers.NativeObjects
