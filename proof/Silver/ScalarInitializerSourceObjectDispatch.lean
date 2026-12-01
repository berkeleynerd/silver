module

public import Silver.ScalarInitializerSourceTextStores
public import Silver.PredicateScalarHeaderReady

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages Integer

structure StoredReaders (file : OriginalFile) where
  integers : ArrayOperandGrammar file.prefixBytes IntegerOperand
  booleans : ArrayOperandGrammar file.prefixBytes BooleanOperand

inductive StoredRegion | main | closedLocal

inductive StoredObject
  | integer (value : IntegerDeclarationRead)
  | array (value : ArrayReading)
  | boolean (value : BooleanDeclarationRead)
  | text (kind : TextKind) (value : TextObjectRead)

def StoredObject.ReadBy (file : OriginalFile) (arguments : Bool) (state : Compose.ParserState) (before : Facts)
    (ctx : EntryContext) (s : Scope) (g : StoredReaders file) : StoredObject → Prop
  | .integer r => readIntegerDeclaration file arguments state before ctx s g.integers = some r
  | .array r => readArrayDeclaration file arguments state before ctx s g.integers g.booleans = some r
  | .boolean r => readBooleanDeclaration file arguments state before ctx s g.booleans = some r
  | .text k r => readTextObject file arguments state before ctx s k g.integers = some r

/-- Declaration_At reaches this object branch after the callable, array-type and
subtype alternatives. Function_Local_At selects only the two scalar alternatives. -/
def readStoredObject (region : StoredRegion) (file : OriginalFile) (arguments : Bool) (state : Compose.ParserState)
    (before : Facts) (ctx : EntryContext) (s : Scope) (g : StoredReaders file) :
    Option {r : StoredObject // r.ReadBy file arguments state before ctx s g} :=
  let text (k : TextKind) : Option {r : StoredObject // r.ReadBy file arguments state before ctx s g} :=
    match h : readTextObject file arguments state before ctx s k g.integers with
    | some r => some ⟨.text k r, h⟩
    | none => none
  let booleanOrText (_ : Unit) : Option {r : StoredObject // r.ReadBy file arguments state before ctx s g} :=
    match h : readBooleanDeclaration file arguments state before ctx s g.booleans with
    | some r => some ⟨.boolean r, h⟩
    | none => match region with
      | .closedLocal => none
      | .main => (text .character).orElse fun _ => text .string
  match h : readIntegerDeclaration file arguments state before ctx s g.integers with
  | some r => some ⟨.integer r, h⟩
  | none => match region with
    | .closedLocal => booleanOrText ()
    | .main => match h : readArrayDeclaration file arguments state before ctx s g.integers g.booleans with
      | some r => some ⟨.array r, h⟩
      | none => booleanOrText ()

def StoredObject.row (file : OriginalFile) (state : Compose.ParserState) (s : Scope) : StoredObject → Declaration
  | .integer r => r.row file state s
  | .array r => r.row file state s
  | .boolean r => r.row file state s
  | .text k r => r.row file state s k

def StoredObject.captured (file : OriginalFile) (state : Compose.ParserState) (s : Scope) : (r : StoredObject) → (r.row file state s).target.Abstract
  | .integer r => r.value.bounds
  | .array r => r.captured file state s
  | .boolean _ | .text .. => ()

def StoredObject.control (file : OriginalFile) (state : Compose.ParserState) (caller : Caller) : StoredObject → Compose.ParserState
  | .integer r => r.nextState caller state
  | .array r => r.nextControl file state
  | .boolean r => r.nextState file state
  | .text k r => r.nextState file.prefixBytes state k

def StoredObject.after (file : OriginalFile) (state : Compose.ParserState) (s : Scope) (ctx : EntryContext) (before : Facts) (r : StoredObject) :=
  (r.row file state s).next ctx before (r.captured file state s)

def StoredObject.Original (file : OriginalFile) (state : Compose.ParserState) (caller : Caller) (g : StoredReaders file) : StoredObject → Prop
  | .integer r => (r.head.grammar state g.integers).Original caller ExpressionActual.integer
  | .array _ => (arrayComponentGrammar state (Compose.arrayDeclarationParts file.prefixBytes state) g.integers).Original caller ExpressionActual.integer ∧
      (arrayComponentGrammar state (Compose.arrayDeclarationParts file.prefixBytes state) g.booleans).Original caller ExpressionActual.boolean
  | .boolean _ => (booleanDeclarationGrammar state g.booleans).Original caller ExpressionActual.boolean
  | .text .. => (textObjectIntegers state g.integers).Original caller ExpressionActual.integer

/-- These properties are established by the original declaration sequence
and are needed when its RHS calls recursively enter a reached reader. -/
structure StoredReaderContext (ctx : EntryContext) (state : Compose.ParserState) : Prop where
  arguments : decide (state.dynamicFirst ≠ 0) = ctx.hasArguments
  scalars : Predicate.ScalarMetadata.HeaderReady state.scalarNames
  sizes : ∀ info ∈ state.names, info.staticLength ≤ maxSourceLength

private theorem IntegerSourceAt.readerContext {file arguments state before ctx s integers read}
    (source : IntegerSourceAt file arguments state before ctx s integers read) (ready : StoredReaderContext ctx state) :
    StoredReaderContext ctx (read.nextState (s.caller ctx before) state) := by
  obtain ⟨nonempty, inside⟩ := Bool.and_eq_true_iff.mp source.included
  have inhab : read.value.bounds.isEmpty = false := by simpa only [Bool.not_eq_true'] using nonempty
  simp only [Integer.Interval.included, inhab, Bool.false_or, decide_eq_true_eq] at inside
  exact ⟨ready.arguments, ready.scalars.append (item := read.head.binding (s.caller ctx before) read.value) inhab (fun _ => inside), ready.sizes⟩

private theorem TextObjectSourceAt.readerContext {file arguments state before ctx s kind integers read}
    (source : TextObjectSourceAt file arguments state before ctx s kind integers read) (ready : StoredReaderContext ctx state) :
    StoredReaderContext ctx (read.nextState file.prefixBytes state kind) := by
  refine ⟨ready.arguments, ready.scalars, ?_⟩
  intro info member
  rcases List.mem_append.mp member with old | fresh
  · exact ready.sizes info old
  · obtain rfl := List.mem_singleton.mp fresh
    cases kind with
    | character => exact (show 1 ≤ maxSourceLength by decide)
    | string =>
      obtain ⟨bounded, nonempty, _, _⟩ := source.accepted.2.2.2.2
      have fits := (decide_eq_true_eq.mp bounded).2.resolve_left (by simp [nonempty])
      exact Nat.le_trans (Nat.le_add_right _ _) fits

structure StoredPrefix (file : OriginalFile) (ctx : EntryContext) (state : Compose.ParserState) (before : Facts) : Prop where
  scalars : StoredScalarPrefix state before
  bits : StoredBooleanPrefix state before
  arrays : StoredArrayPrefix file.prefixBytes state before
  texts : StoredTextPrefix state before
  subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes state.subtypeNames
  path : ctx.path = (Compose.booleanDeclarationFacts state).path
  reader : StoredReaderContext ctx state

/-- These fields support the following original declaration in the same
runtime execution. Correspondence does not assume an arbitrary successor. -/
structure StoredStep (file : OriginalFile) (state : Compose.ParserState) (before : Facts) (ctx : EntryContext) (s : Scope) (r : StoredObject) : Prop where
  span : file.Contains ⟨state.position, (r.control file state (s.caller ctx before)).position⟩
  form : (r.row file state s).Form ctx before
  admitted : (r.row file state s).admit ctx before = some (r.captured file state s)
  nextPrefix : ∀ {args stores} {v : (r.row file state s).target.Concrete}, Facts.Fits before args stores →
    (r.row file state s).target.Matches args.input (r.captured file state s) v →
    StoredPrefix file ctx (r.control file state (s.caller ctx before)) (r.after file state s ctx before)

theorem StoredObject.site (file : OriginalFile) (state : Compose.ParserState) (s : Scope) (caller : Caller) (r : StoredObject) :
    (r.row file state s).site = file.site ⟨state.position, (r.control file state caller).position⟩ := by
  cases r with
  | integer | boolean | text => rfl
  | array r => cases r <;> rfl

theorem StoredObject.step {file arguments state before ctx s g r}
    (read : StoredObject.ReadBy file arguments state before ctx s g r)
    (first : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1)
    (p : StoredPrefix file ctx state before) (layout : s.layout = localLayout)
    (original : r.Original file state (s.caller ctx before) g) (earlier : EarlierBodiesReady ctx.schema s.earlier) :
    StoredStep file state before ctx s r := by
  cases r with
  | integer r =>
    have src := readIntegerDeclaration_iff.mp read
    obtain ⟨_, _, form, admitted⟩ := src.row first bound p.scalars layout p.path original earlier
    have span : file.Contains ⟨state.position, r.following⟩ :=
      ⟨first, src.advances, src.semicolon ▸ Compose.fixedAfter_result_bound _ _ ";" false (by decide)⟩
    refine ⟨span, form, admitted, ?_⟩
    intro args stores v fit matched
    exact ⟨p.scalars.integer src, ⟨p.bits.count, p.bits.analysis⟩, ⟨p.arrays.used, p.arrays.environment⟩,
      ⟨p.texts.names, p.texts.count, p.texts.metadata⟩, p.subtypes, p.path, src.readerContext p.reader⟩
  | boolean r =>
    have src := readBooleanDeclaration_iff.mp read
    obtain ⟨_, form, admitted⟩ := src.row first bound p.scalars p.bits layout p.path original earlier
    have span : file.Contains ⟨state.position, r.following⟩ :=
      ⟨first, src.advances, src.semicolon ▸ Compose.fixedAfter_result_bound _ _ ";" false (by decide)⟩
    refine ⟨span, form, admitted, ?_⟩
    intro args stores v fit matched
    obtain ⟨scalars, bits⟩ := src.prefix p.scalars p.bits
    exact ⟨scalars, bits, ⟨p.arrays.used, p.arrays.environment⟩, ⟨p.texts.names, p.texts.count, p.texts.metadata⟩, p.subtypes, p.path, ⟨p.reader.arguments, p.reader.scalars, p.reader.sizes⟩⟩
  | array r =>
    have position := (Compose.Expressions.model_arrayParts_valid _ _ bound p.subtypes p.arrays.environment.1.1).position
    have src := (readArrayDeclaration_iff position).mp read
    obtain ⟨form, admitted⟩ := src.row first bound p.scalars p.bits p.arrays p.subtypes layout p.path original.1 original.2 earlier
    have extent : file.Contains ⟨state.position, (r.nextControl file state).position⟩ := by
      cases r <;> exact ⟨first, src.2.2, Compose.fixedAfter_result_bound _ _ ";" false (by decide)⟩
    refine ⟨extent, form, admitted, ?_⟩
    intro args stores v fit matched
    have head := src.header bound p.arrays.environment.1 p.subtypes
    obtain ⟨_, sc, bi, ar⟩ := r.prefix head p.scalars p.bits p.arrays fit form matched
    cases r <;> exact ⟨sc, bi, ar, ⟨p.texts.names, p.texts.count, p.texts.metadata⟩, p.subtypes, p.path, ⟨p.reader.arguments, p.reader.scalars, p.reader.sizes⟩⟩
  | text k r =>
    have src := readTextObject_iff.mp read
    obtain ⟨span, form, admitted⟩ := src.row first bound p.scalars p.texts layout p.path original earlier
    refine ⟨span, form, admitted, ?_⟩
    intro args stores v fit matched
    obtain ⟨sc, bi, ar, tx⟩ := src.prefix p.scalars p.bits p.arrays p.texts matched
    exact ⟨sc, bi, ar, tx, p.subtypes, p.path, src.readerContext p.reader⟩

end Silver.ScalarFunctions.Initializers
