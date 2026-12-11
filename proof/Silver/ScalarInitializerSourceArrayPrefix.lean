module

public import Silver.ScalarInitializerSourceArrayStores

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages Integer ArrayBindings ArrayBindings.InitializerCells

attribute [local irreducible] Compose.arrayDeclarationParts

def ArrayReading.isBoolean : ArrayReading → Bool
  | .integers _ => false
  | .booleans _ => true

def ArrayReading.following (text : Silver.Source) : ArrayReading → Nat
  | .integers out => arrayFollowing text out.after
  | .booleans out => arrayFollowing text out.after

/-- The control record supplies the following token and the complete name
table. Physical initializer storage is the separate interval-valued field
of the native environment. -/
def ArrayReading.nextControl (file : OriginalFile) (state : Compose.ParserState) (read : ArrayReading) : Compose.ParserState :=
  let parts := Compose.arrayDeclarationParts file.prefixBytes state
  { state with
    position := read.following file.prefixBytes
    directUses := Compose.bindingUses state.directUses read.queriesValidity
    directCallees := read.effects.foldl DeclarationEffects.accumulate state.directCallees
    arrayNames := { state.arrayNames with
      names := state.arrayNames.names ++ [parts.binding state]
      used := state.arrayNames.used + parts.length } }

def ArrayReading.cellsAfter (file : OriginalFile) (state : Compose.ParserState) (before : Storage) : ArrayReading → Storage
  | .integers out => install before state.arrayNames.used (out.rows.map Prod.snd)
  | .booleans _ => install before state.arrayNames.used
      (List.replicate (Compose.arrayDeclarationParts file.prefixBytes state).length (.singleton 0))

def ArrayReading.exitEnvironment (file : OriginalFile) (state : Compose.ParserState) (before : Storage) (read : ArrayReading) :
    ArrayBindings.Native.CellEnvironment :=
  let control := read.nextControl file state
  ⟨control.arrayNames.table, control.arrayNames.used, read.cellsAfter file state before⟩

structure ArrayExitHeader (file : OriginalFile) (state : Compose.ParserState) (read : ArrayReading) : Prop where
  room : state.arrayNames.names.length < maxBindings
  name : let parts := Compose.arrayDeclarationParts file.prefixBytes state
    NameSpan file.prefixBytes parts.first parts.after
  shape : ValidNativeBinding ((Compose.arrayDeclarationParts file.prefixBytes state).binding state)
  coherent : TypeCoherent state.arrayNames.types ((Compose.arrayDeclarationParts file.prefixBytes state).binding state)
  kind : (Compose.arrayDeclarationParts file.prefixBytes state).isBoolean = read.isBoolean

theorem ArrayReading.Source.header {file arguments state before ctx s integers booleans read}
    (source : ArrayReading.Source file arguments state before ctx s integers booleans read)
    (bound : state.position ≤ file.prefixBytes.length + 1) (table : ValidTable file.prefixBytes state.arrayNames.table)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes state.subtypeNames) :
    ArrayExitHeader file state read := by
  let parts := Compose.arrayDeclarationParts file.prefixBytes state
  let item := parts.binding state
  have partBounds := Compose.Expressions.model_arrayParts_valid file.prefixBytes state bound subtypes table.1
  have finish (selected : ArrayReading) (name : Compose.newNameAllowed file.prefixBytes state parts.first parts.after arguments = true)
      (space : state.arrayNames.names.length ≠ maxBindings) (valid : ValidBinding item)
      (coherent : TypeCoherent state.arrayNames.types item) (nominal : parts.typeId ≠ 0 → parts.isBoolean = false)
      (kind : parts.isBoolean = selected.isBoolean) : ArrayExitHeader file state selected := by
    obtain ⟨positive, ordered⟩ := Compose.newNameAllowed_span _ _ _ _ _ name
    have room : state.arrayNames.names.length < maxBindings := Nat.lt_of_le_of_ne table.2.1 space
    have shape : ValidNativeBinding item :=
      ⟨valid, Nat.le_trans coherent.1 table.1.1, Nat.zero_le _, nominal, fun impossible => False.elim (impossible rfl)⟩
    exact ⟨room, ⟨positive, ordered, partBounds.after⟩, shape, coherent, kind⟩
  cases read with
  | integers out =>
    obtain ⟨ready, _, _⟩ := source
    change Compose.ArrayDeclarationReady file.prefixBytes state arguments parts at ready
    have kind := ready.integer
    have header := Compose.arrayParts_integer_header rfl kind ready.2.2.2.2.2.1 ready.2.2.2.2.2.2.1 ready.2.2.2.1
    have coherent : TypeCoherent state.arrayNames.types item := by
      dsimp only [TypeCoherent, item, Compose.ArrayDeclarationParts.binding]
      exact header.coherent
    exact finish (.integers out) ready.1 ready.2.2.2.2.1 (Compose.array_declaration_binding_valid ready header table.1 subtypes)
      coherent (fun _ => kind) kind
  | booleans out =>
    obtain ⟨ready, _, _⟩ := source
    change Compose.BooleanArrayDeclarationReady file.prefixBytes state arguments parts at ready
    have anonymous := Compose.arrayParts_boolean_anonymous ready.kind
    obtain ⟨_, _, low, high⟩ := arrayIndexSources parts rfl anonymous ready.2.2.2.2.2.1 ready.2.2.2.2.2.2.1
    have id : item.typeId = 0 := anonymous
    have coherent : TypeCoherent state.arrayNames.types item :=
      ⟨by rw [id]; exact Nat.zero_le _, fun impossible => False.elim (impossible id)⟩
    exact finish (.booleans out) ready.1 ready.2.2.2.2.1 (Compose.boolean_array_declaration_binding_valid rfl ready low high)
      coherent (fun impossible => False.elim (impossible anonymous)) ready.kind

theorem ArrayReading.valid_exit {file state before} (read : ArrayReading) (header : ArrayExitHeader file state read)
    (scalars : StoredScalarPrefix state before) (allocation : StoredArrayPrefix file.prefixBytes state before) :
    (read.exitEnvironment file state before.cells).Valid file.prefixBytes := by
  let parts := Compose.arrayDeclarationParts file.prefixBytes state
  let item := parts.binding state
  have stored : item.viewSlot = 0 := rfl
  change ValidTable file.prefixBytes {state.arrayNames.table with items := state.arrayNames.names ++ [item]} ∧ _
  constructor
  · apply allocation.environment.1.append header.room header.name header.shape header.coherent
    · intro impossible; exact False.elim (impossible stored)
    · intro positive
      have member := binding_mem positive (Nat.le_refl state.arrayNames.names.length)
      have previous := scalars.mode _ member
      have allocated := allocation.environment.2 _ member previous
      exact ⟨⟨fun _ => previous, fun _ => stored⟩, fun _ => allocated⟩
  · intro old member oldStored
    change old ∈ state.arrayNames.names ++ [item] at member
    change old.offset + old.length ≤ state.arrayNames.used + parts.length
    rcases List.mem_append.mp member with prior | last
    · exact Nat.le_trans (allocation.environment.2 _ prior oldStored) (Nat.le_add_right ..)
    · cases List.mem_singleton.mp last
      exact Nat.le_refl _

/-- After each reached aggregate, the next reader sees the updated physical
interval pool, written name and used count. Both kinds preserve the scalar
prefix and all earlier declared Boolean cells. -/
theorem ArrayReading.prefix {file state s ctx before args stores} (read : ArrayReading) (header : ArrayExitHeader file state read)
    (scalars : StoredScalarPrefix state before) (bits : StoredBooleanPrefix state before)
    (allocation : StoredArrayPrefix file.prefixBytes state before) (fit : Facts.Fits before args stores)
    (form : (read.row file state s).Form ctx before) {v : (read.row file state s).target.Concrete}
    (matched : (read.row file state s).target.Matches args.input (read.captured file state s) v) :
    let control := read.nextControl file state
    let final := (read.row file state s).next ctx before (read.captured file state s)
    final.cells = (read.exitEnvironment file state before.cells).values ∧
      StoredScalarPrefix control final ∧ StoredBooleanPrefix control final ∧ StoredArrayPrefix file.prefixBytes control final := by
  let parts := Compose.arrayDeclarationParts file.prefixBytes state
  let item := parts.binding state
  let d := read.row file state s
  have stored : d.target.StoredScalarSlot := by cases read <;> trivial
  have captured := scalars.captured.step fit (d.scope.caller ctx before) d.target d.rhs (read.captured file state s) v
    form.placed stored matched
  have valid := read.valid_exit header scalars allocation
  have mode : ∀ old ∈ state.arrayNames.names ++ [item], old.viewSlot = 0 := by
    intro old member
    rcases List.mem_append.mp member with prior | last
    · exact scalars.mode _ prior
    · cases List.mem_singleton.mp last
      rfl
  cases read with
  | integers out =>
    have kind : item.isBoolean = false := by
      simpa only [item, parts, Compose.ArrayDeclarationParts.binding, ArrayReading.isBoolean] using header.kind
    refine ⟨rfl, ⟨captured, mode, ?_, scalars.count, ?_, scalars.flags⟩, ⟨bits.count, ?_⟩, ⟨rfl, valid⟩⟩
    · change integerNames (state.arrayNames.names ++ [item]) = before.integerArrays ++ [item]
      rw [integerNames_append_integer _ kind, scalars.arrays]
    · intro i low
      change ScalarExpression.ranges state.scalarNames i = installRanges before.captured item _ i
      have outside : ¬item.descriptor.base ≤ i := by change ¬scalarLimit + 1 + state.arrayNames.used ≤ i; omega
      simpa only [installRanges, outside, false_and, ↓reduceIte] using scalars.scalars i low
    · exact (booleanAnalysis_append_integer _ _ kind).trans bits.analysis
  | booleans out =>
    have kind : item.isBoolean = true := by
      simpa only [item, parts, Compose.ArrayDeclarationParts.binding, ArrayReading.isBoolean] using header.kind
    refine ⟨rfl, ⟨captured, mode, ?_, scalars.count, scalars.scalars, scalars.flags⟩, ⟨bits.count, ?_⟩, ⟨rfl, valid⟩⟩
    · exact (integerNames_append_boolean _ kind).trans scalars.arrays
    · have fresh := allocation.boolean_fresh scalars bits parts
      have old : ∀ i, item.booleanDescriptor.ContainsCell i →
          (booleanAnalysis state.arrayNames.names (BooleanBindings.analysis state.booleanNames)).initialized i = false := by
        rw [bits.analysis]; exact fresh
      change booleanAnalysis (state.arrayNames.names ++ [item]) (BooleanBindings.analysis state.booleanNames) =
        item.booleanDescriptor.initializeAnalysis before.booleans item.mutable
      rw [booleanAnalysis_append_fresh kind old, bits.analysis]

/-- One successful source read both executes the written values and produces
the native metadata and facts needed at the next declaration. -/
theorem readArrayDeclaration_step {file arguments state before ctx s integers booleans read}
    (checked : readArrayDeclaration file arguments state before ctx s integers booleans = some read)
    (first : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1)
    (scalars : StoredScalarPrefix state before) (bits : StoredBooleanPrefix state before)
    (allocation : StoredArrayPrefix file.prefixBytes state before)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes state.subtypeNames)
    (layout : s.layout = localLayout) (path : ctx.path = (Compose.booleanDeclarationFacts state).path)
    (io : (arrayComponentGrammar state (Compose.arrayDeclarationParts file.prefixBytes state) integers).Original
      (s.caller ctx before) ExpressionActual.integer)
    (bo : (arrayBooleanGrammar state (Compose.arrayDeclarationParts file.prefixBytes state) booleans).Original
      (s.caller ctx before) ExpressionActual.boolean)
    (earlier : EarlierBodiesReady ctx.schema s.earlier) {args stores}
    (entry : Inputs.Fits args ctx) (fit : Facts.Fits before args stores) :
    let d := read.row file state s
    let a := read.captured file state s
    let final := d.next ctx before a
    let control := read.nextControl file state
    ∃ v, read.values file state s ctx before args stores = some v ∧ d.target.Matches args.input a v ∧
      let out := d.target.installStores stores v
      executeDeclarations args stores [d] = some out ∧ read.Installed file state s out v ∧
        final.Fits args out ∧ Extends before stores final out ∧ Trace ctx args before stores [d] final out ∧
        final.cells = (read.exitEnvironment file state before.cells).values ∧ StoredScalarPrefix control final ∧
        StoredBooleanPrefix control final ∧ StoredArrayPrefix file.prefixBytes control final := by
  have position := (Compose.Expressions.model_arrayParts_valid _ _ bound subtypes allocation.environment.1.1).position
  have source := (readArrayDeclaration_iff position).mp checked
  have formed := (source.row first bound scalars bits allocation subtypes layout path io bo earlier).1
  obtain ⟨v, values, matched, ran, installed, fits, extension, trace⟩ :=
    source.execute first bound scalars bits allocation subtypes layout path io bo earlier entry fit
  have header := source.header bound allocation.environment.1 subtypes
  exact ⟨v, values, matched, ran, installed, fits, extension, trace,
    read.prefix header scalars bits allocation fit formed matched⟩

end Silver.ScalarFunctions.Initializers
