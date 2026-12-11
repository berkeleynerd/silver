module

public import Silver.ScalarInitializerSourceTextBounds

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages Integer

attribute [local irreducible] textGrammar Compose.characterDeclarationParts Compose.declarationStringTypeHidden

def TextKind.valueFirst (text : Silver.Source) (state : Compose.ParserState) : TextKind → Nat
  | .string => Compose.declarationValuePosition text state
  | .character => Compose.fixedAfter text (Compose.characterDeclarationParts text state).typeAfter ":=" false

def textObjectContext (text : Silver.Source) (state : Compose.ParserState) :=
  initializationContext state (Compose.declarationFirst text state) (Compose.declarationAfter text state)

def textObjectIntegers (state : Compose.ParserState) (integers : ArrayOperandGrammar text IntegerOperand) :=
  integers (textObjectContext text state) ⟨0, 0⟩

def textObjectReads (text : Silver.Source) (state : Compose.ParserState) (catalog : Visibility.Catalog)
    (value : Mixed.Parsed TextReading) : ScalarReadEffects.ReadEffect :=
  Mixed.OutputStatement.textReads ⟨textObjectContext text state, catalog, none⟩ value

structure TextObjectRead where
  value : Mixed.Parsed TextReading
  estimate : TextEstimate
  following : Nat
  reads : ScalarReadEffects.ReadEffect

def TextObjectRead.nativeValue (read : TextObjectRead) : TextKind → Compose.ValueResult
  | .string => (read.estimate.stringResult read.value.after read.value.value.term.term.nonliteral).value
  | .character => Compose.characterValue read.value.after read.value.value.term.term.nonliteral

def TextObjectRead.binding (read : TextObjectRead) (text : Silver.Source) (state : Compose.ParserState) (kind : TextKind) :=
  textBinding (Compose.declarationFirst text state) (Compose.declarationAfter text state)
    (decide (Compose.declarationConstantAfter text state = 0)) (match kind with | .string => false | .character => true) (read.nativeValue kind)

def TextObjectRead.nextState (read : TextObjectRead) (text : Silver.Source) (state : Compose.ParserState) (kind : TextKind) : Compose.ParserState :=
  {state with
    position := read.following
    names := state.names ++ [read.binding text state kind]
    directUses := Compose.bindingUses state.directUses read.reads.queriesValidity
    directCallees := PackageBindings.unionCallees state.directCallees read.reads.directCallees}

theorem TextObjectRead.nextState_native (read : TextObjectRead) (text : Silver.Source) (state : Compose.ParserState) (kind : TextKind) :
    read.nextState text state kind = Compose.addBinding state (Compose.declarationFirst text state) (Compose.declarationAfter text state)
      ((read.nativeValue kind).withReads read.reads) (decide (Compose.declarationConstantAfter text state = 0)) read.following
      (match kind with | .string => false | .character => true) := rfl

def TextObjectRead.row (read : TextObjectRead) (file : OriginalFile) (state : Compose.ParserState) (s : Scope) (kind : TextKind) :=
  originalText file ⟨state.position, read.following⟩ s (state.names.length + 1)
    (TextCell.ofBinding (read.binding file.prefixBytes state kind)) read.value.value.term

def TextObjectRead.Accepted (read : TextObjectRead) (text : Silver.Source) (state : Compose.ParserState)
    (arguments : Bool) : TextKind → Prop
  | .string => Compose.newNameAllowed text state (Compose.declarationFirst text state) (Compose.declarationAfter text state) arguments = true ∧
      read.following ≠ 0 ∧ state.names.length ≠ Compose.maxBindings ∧ Compose.declarationStringTypeHidden text state = false ∧
      read.estimate.StringAccepted read.value.after read.value.value.term.term.nonliteral (state.names.length + 1)
  | .character =>
      let parts := Compose.characterDeclarationParts text state
      Compose.characterDeclarationRejected text state arguments {parts with value := read.nativeValue .character, following := read.following} = false ∧
        state.position < read.following

instance {read text state arguments kind} : Decidable (TextObjectRead.Accepted read text state arguments kind) := by
  cases kind <;> unfold TextObjectRead.Accepted <;> infer_instance

def TextReading.estimate (reading : TextReading) (text : Silver.Source) (state : Compose.ParserState) (before : Facts)
    (ctx : EntryContext) (s : Scope) : Option TextEstimate :=
  let caller := s.caller ctx before
  let scope := s.withEntries (componentEntries reading.components)
  reading.term.check (TextNames.ofBindings state.names) caller (scope.checker ctx caller)
    (initializerFlow state (Compose.declarationFirst text state) (Compose.declarationAfter text state) before.cells)

def readTextObject (file : OriginalFile) (arguments : Bool) (state : Compose.ParserState) (before : Facts)
    (ctx : EntryContext) (s : Scope) (kind : TextKind) (integers : ArrayOperandGrammar file.prefixBytes IntegerOperand) : Option TextObjectRead := do
  let text := file.prefixBytes
  let g := textGrammar (textObjectContext text state) (textObjectIntegers state integers) kind
  let value ← g.read (kind.valueFirst text state)
  let estimate ← value.value.term.estimate text state before ctx s
  let read := TextObjectRead.mk value estimate (Compose.fixedAfter text value.after ";" false) (textObjectReads text state s.catalog value)
  if read.Accepted text state arguments kind then some read else none

structure TextObjectSourceAt (file : OriginalFile) (arguments : Bool) (state : Compose.ParserState) (before : Facts)
    (ctx : EntryContext) (s : Scope) (kind : TextKind) (integers : ArrayOperandGrammar file.prefixBytes IntegerOperand) (read : TextObjectRead) : Prop where
  parsed : (textGrammar (textObjectContext file.prefixBytes state) (textObjectIntegers state integers) kind).read
    (kind.valueFirst file.prefixBytes state) = some read.value
  checked : read.value.value.term.estimate file.prefixBytes state before ctx s = some read.estimate
  originalReads : read.reads = textObjectReads file.prefixBytes state s.catalog read.value
  semicolon : read.following = Compose.fixedAfter file.prefixBytes read.value.after ";" false
  accepted : read.Accepted file.prefixBytes state arguments kind

theorem readTextObject_iff {file arguments state before ctx s kind integers read} :
    readTextObject file arguments state before ctx s kind integers = some read ↔
      TextObjectSourceAt file arguments state before ctx s kind integers read := by
  constructor
  · intro found
    obtain ⟨value, parsed, next⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨estimate, checked, result⟩ := Option.bind_eq_some_iff.mp next
    dsimp only at result
    split at result
    · rename_i accepted
      cases result
      exact ⟨parsed, checked, rfl, rfl, accepted⟩
    · contradiction
  · rintro ⟨parsed, checked, originalReads, semicolon, accepted⟩
    apply Option.bind_eq_some_iff.mpr
    refine ⟨read.value, parsed, Option.bind_eq_some_iff.mpr ⟨read.estimate, checked, ?_⟩⟩
    cases read with
    | mk value estimate next reads =>
      dsimp only at semicolon originalReads
      subst next reads
      exact ite_eq_left accepted

private theorem textName_start {text ctx p after target info} (name : TextNameAt text ctx p after target info) : p ≠ 0 := by
  intro zero; subst p
  exact (Compose.lookupName_found (name.selected ▸ name.positive)).1 rfl

theorem TextSyntax.start {text ctx g kind p after reading} (source : TextSyntax text ctx g kind p after reading) : p ≠ 0 := by
  induction source with
  | stringLiteral present _ _ => intro zero; subst_vars; exact present rfl
  | characterLiteral literal => intro zero; subst_vars; exact literal.positive rfl
  | stringName name _ _ | characterName name _ | element name _ _ _ _ _ _ | slice name _ _ _ _ _ _ _ _ => exact textName_start name
  | image head => intro zero; subst_vars; exact head.typed.1 rfl
  | grouped opened _ _ _ => intro zero; subst_vars; exact opened.1 rfl
  | concatenate _ _ _ ih _ => exact ih

theorem TextKind.valueFirst_bound (text : Silver.Source) (state : Compose.ParserState) (kind : TextKind) :
    kind.valueFirst text state ≤ text.length + 1 := by cases kind <;> exact Compose.fixedAfter_result_bound text _ ":=" false (by decide)

private theorem native_type_extent {text : Silver.Source} {p : Nat} {spelling : String} {word : Bool}
    (nonempty : 0 < spelling.toList.length) (present : Compose.fixedAfter text p spelling word ≠ 0) :
    Compose.skipAt text p < Compose.fixedAfter text p spelling word := by
  have positive := Compose.fixedAfter_nonzero present
  simp only [Compose.fixedAfter, Compose.skipAt, positive, ↓reduceIte] at present ⊢
  split at present
  · rename_i found; rw [ite_eq_left found]; omega
  · contradiction

theorem TextKind.valueFirst_after {text : Silver.Source} {state : Compose.ParserState} (kind : TextKind)
    (bound : state.position ≤ text.length + 1) (name : Compose.declarationFirst text state < Compose.declarationAfter text state)
    (positive : kind.valueFirst text state ≠ 0) : state.position < kind.valueFirst text state := by
  let base := if Compose.declarationConstantAfter text state ≠ 0 then Compose.declarationConstantAfter text state else Compose.declarationColonAfter text state
  let typeFirst := Compose.scalarDeclarationTypeFirst text state
  have next (spelling : String) (pos : Nat) (nonempty : 0 < spelling.toList.length)
      (real : Compose.fixedAfter text (Compose.fixedAfter text pos spelling true) ":=" false ≠ 0) :
      Compose.skipAt text pos < Compose.fixedAfter text (Compose.fixedAfter text pos spelling true) ":=" false :=
    Nat.lt_trans (native_type_extent nonempty (Compose.fixedAfter_nonzero real))
      (Compose.Expressions.model_fixed_advances text _ ":=" false (Compose.fixedAfter_result_bound text pos spelling true nonempty) (by decide) real)
  cases kind with
  | string =>
    change Compose.fixedAfter text (Compose.fixedAfter text base "string" true) ":=" false ≠ 0 at positive
    have typed := next "string" base (by decide) positive
    have nonzero : typeFirst ≠ 0 := by
      intro zero
      have t := Compose.fixedAfter_nonzero positive
      change Compose.skipAt text base = 0 at zero
      have b := Compose.fixedAfter_nonzero t
      have baseBound : base ≤ text.length + 1 := by
        dsimp only [base]; split
        · exact Compose.fixedAfter_result_bound text _ "constant" true (by decide)
        · exact Compose.fixedAfter_result_bound text _ ":" false (by decide)
      have within : base ≤ Compose.skipAt text base := (ScalarExpression.skip_bounds text base baseBound).1
      omega
    exact Nat.lt_trans (declarationType_extent bound name nonzero).1 typed
  | character =>
    have header : (Compose.characterDeclarationParts text state).typeAfter = Compose.fixedAfter text typeFirst "character" true := by
      unfold Compose.characterDeclarationParts; rfl
    change Compose.fixedAfter text (Compose.characterDeclarationParts text state).typeAfter ":=" false ≠ 0 at positive
    rw [header] at positive
    have nonzero := Compose.fixedAfter_nonzero (Compose.fixedAfter_nonzero positive)
    have start := declarationType_extent bound name nonzero
    have skipped := (ScalarExpression.skip_bounds text typeFirst start.2).1
    change state.position < Compose.fixedAfter text (Compose.characterDeclarationParts text state).typeAfter ":=" false
    rw [header]
    exact Nat.lt_trans start.1 (Nat.lt_of_le_of_lt skipped (next "character" typeFirst (by decide) positive))

end Silver.ScalarFunctions.Initializers
