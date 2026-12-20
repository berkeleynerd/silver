module

public import Silver.FunctionDeclarationStateRecords
public import Silver.PositionMeaning

@[expose] public section

/-! Generalize only position fields in FunctionDeclarationRecordTypes.
    Keep scalar, table, index and payload bounds. -/
namespace Silver.FunctionBindings.Native.Relative
variable (limit : Nat)

def FormalType (item : Formal) : Prop :=
  item.first ≤ limit + 1 ∧ item.after ≤ limit + 1 ∧ item.bounds.Bounded ∧ item.typeId ≤ ArrayBindings.maxTypes

def SignatureType (item : Signature) : Prop :=
  item.first ≤ limit + 1 ∧ item.after ≤ limit + 1 ∧ item.formalFirst ≤ maxFormals ∧
    item.count ≤ maxFormals ∧ item.resultBounds.Bounded

def MetadataType (functions : Metadata) : Prop :=
  functions.items.length ≤ maxFunctions ∧ functions.parameters.length ≤ maxFormals ∧
    (∀ item ∈ functions.parameters, FormalType limit item) ∧
    (∀ item ∈ functions.items, SignatureType limit item)

end Silver.FunctionBindings.Native.Relative

namespace Silver.ArrayBindings.Native.Relative
variable (limit : Nat)

def TypesType (types : TypeEnvironment) : Prop :=
  types.length ≤ maxTypes ∧ ∀ item ∈ types,
    item.first ≤ limit + 1 ∧ item.after ≤ limit + 1 ∧ ArrayTypeType item

end Silver.ArrayBindings.Native.Relative

namespace Silver.Compose.FunctionDeclarationNative.Relative
variable (limit : Nat)

abbrev CursorType (position : Nat) : Prop := position ≤ limit + 1

def StringBindingType (item : BindingInfo) : Prop :=
  CursorType limit item.first ∧ CursorType limit item.after ∧ CursorType limit item.valueFirst ∧
    item.staticLength ≤ maxSourceLength ∧ Integer.InRange item.firstIndex ∧ Integer.InRange item.lastIndex

def ScalarBindingType (item : ScalarExpression.Binding) : Prop :=
  CursorType limit item.first ∧ CursorType limit item.after ∧ item.bounds.Bounded ∧ item.declaredBounds.Bounded

def BooleanBindingType (item : BooleanBindings.Binding) : Prop :=
  CursorType limit item.first ∧ CursorType limit item.after

def SubtypeBindingType (item : IntegerSubtypes.Binding) : Prop :=
  CursorType limit item.first ∧ CursorType limit item.after ∧ item.bounds.Bounded

def ArrayBindingType (item : ArrayBindings.Binding) : Prop :=
  CursorType limit item.first ∧ CursorType limit item.after ∧ item.bounds.Bounded ∧
    item.offset ≤ ArrayBindings.maxElements ∧ item.length ≤ ArrayBindings.maxElements ∧ item.componentBounds.Bounded ∧
    item.typeId ≤ ArrayBindings.maxTypes ∧ item.viewSlot ≤ ArrayBindings.maxBindings

def StringEnvironmentType (names : BindingEnvironment) : Prop :=
  names.length ≤ maxBindings ∧ ∀ item ∈ names, StringBindingType limit item

def ScalarEnvironmentType (names : ScalarExpression.Environment) : Prop :=
  names.length ≤ ScalarExpression.maxBindings ∧ ∀ item ∈ names, ScalarBindingType limit item

def BooleanEnvironmentType (names : BooleanBindings.Environment) : Prop :=
  names.length ≤ BooleanBindings.maxBindings ∧ ∀ item ∈ names, BooleanBindingType limit item

def SubtypeEnvironmentType (names : IntegerSubtypes.Environment) : Prop :=
  names.items.length ≤ IntegerSubtypes.maxBindings ∧ ∀ item ∈ names.items, SubtypeBindingType limit item

def ArrayEnvironmentType (arrays : ArrayBindings.Env) : Prop :=
  arrays.names.length ≤ ArrayBindings.maxBindings ∧
    (∀ item ∈ arrays.names, ArrayBindingType limit item) ∧ arrays.used ≤ ArrayBindings.maxElements ∧
    arrays.values.length ≤ ArrayBindings.maxElements ∧ ∀ value ∈ arrays.values, Integer.InRange value

structure StateRecord (state : ParserState) : Prop where
  position : CursorType limit state.position
  functions : FunctionBindings.Native.Relative.MetadataType limit state.functions
  firstParameter : state.firstParameter ≤ FunctionBindings.maxFormals
  names : StringEnvironmentType limit state.names
  scalars : ScalarEnvironmentType limit state.scalarNames
  arrays : ArrayEnvironmentType limit state.arrayNames
  subtypes : SubtypeEnvironmentType limit state.subtypeNames
  booleans : BooleanEnvironmentType limit state.booleanNames
  dynamicFirst : CursorType limit state.dynamicFirst
  dynamicAfter : CursorType limit state.dynamicAfter
  target : state.target ≤ maxBindings
  capacity : state.capacity ≤ maxSourceLength
  procedures : ProcedureBindings.Native.Relative.MetadataType limit state.procedures
  firstProcedureParameter : state.firstProcedureParameter ≤ ProcedureBindings.maxFormals
  arrayTypes : ArrayBindings.Native.Relative.TypesType limit state.arrayNames.types

abbrev StateInput (text : Source) (state : ParserState) : Prop :=
  StateRecord limit state ∧ NativeValidState text state

variable {limit : Nat}

private theorem cursor_type (text : Source) (tv : ProcedureBindings.Native.Relative.ValidText limit text)
    (position : Nat) (bound : position ≤ text.length + 1) : CursorType limit position := by
  have size := tv.2
  unfold CursorType
  omega

private theorem span_types (text : Source) (tv : ProcedureBindings.Native.Relative.ValidText limit text)
    (first after : Nat) (span : FunctionBindings.NameSpan text first after) : CursorType limit first ∧ CursorType limit after :=
  ⟨cursor_type text tv first (by have a := span.2.1; have b := span.2.2; omega), cursor_type text tv after span.2.2⟩

/-- The native Valid_State representation already contains every active
record bound. This removes an otherwise redundant record premise for callers
that enter through the existing complete native state domain. -/
theorem native_state_record (text : Source) (tv : ProcedureBindings.Native.Relative.ValidText limit text)
    (state : ParserState) (valid : NativeValidState text state) : StateRecord limit state := by
  rcases valid.base with ⟨position, names, dynamic, target, capacity, scalars, arrays,
    subtypes, booleans, metadata, firstParameter, parameterCapacity, procedureMetadata, procedureFirst, procedureCapacity, _⟩
  refine ⟨cursor_type text tv _ position, ?_, parameterCapacity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, capacity, ?_, procedureCapacity, ?_⟩
  · refine ⟨metadata.1, metadata.2.1, ?_, ?_⟩
    · intro item member
      have itemValid := metadata.2.2.1 item member
      have name := span_types text tv item.first item.after itemValid.1
      exact ⟨name.1, name.2, itemValid.2.1, itemValid.2.2.2.2⟩
    · intro item member
      rcases metadata.2.2.2 item member with ⟨span, countPositive, firstPositive, firstBound, countBound, resultBounds, _⟩
      have name := span_types text tv item.first item.after span
      have count := metadata.2.1
      exact ⟨name.1, name.2, by omega, by omega, resultBounds⟩
  · refine ⟨names.1, ?_⟩
    intro item member
    have info := names.2 item member
    have name := span_types text tv item.first item.after info.1
    obtain ⟨index, within, atIndex⟩ := List.mem_iff_getElem.mp member
    have found : Bindings.BindingEnvironment.get state.names (index + 1) = some item := by
      simp only [Bindings.BindingEnvironment.get, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, List.getElem?_eq_getElem within, atIndex]
    have indices := valid.bounds (index + 1) item found
    exact ⟨name.1, name.2, cursor_type text tv _ info.2.1, info.2.2, indices.1, indices.2.1⟩
  · refine ⟨scalars.1, ?_⟩
    intro item member
    rcases scalars.2 item member with ⟨positive, ordered, bound, valueBounds, declaredBounds, _⟩
    have name := span_types text tv item.first item.after ⟨positive, ordered, bound⟩
    exact ⟨name.1, name.2, valueBounds, declaredBounds⟩
  · refine ⟨arrays.1.2.1, ?_, arrays.2.1, arrays.2.2.1.1, arrays.2.2.1.2⟩
    intro item member
    have data := arrays.1.member_valid member
    have name := span_types text tv item.first item.after data.1
    have bounds := data.2.1.1.1
    have extent := data.2.1.1.2.2.2.1
    exact ⟨name.1, name.2, bounds, by omega, by omega, data.2.1.1.2.2.2.2.2.1,
      data.2.1.2.1, data.2.1.2.2.1⟩
  · refine ⟨subtypes.1, ?_⟩
    intro item member
    rcases subtypes.2 item member with ⟨positive, ordered, bound, bounds, _⟩
    have name := span_types text tv item.first item.after ⟨positive, ordered, bound⟩
    exact ⟨name.1, name.2, bounds⟩
  · refine ⟨booleans.1, ?_⟩
    intro item member
    have span := booleans.2 item member
    exact span_types text tv item.first item.after ⟨span.1, span.2.1, span.2.2.1⟩
  · rcases dynamic with empty | span
    · change state.dynamicFirst = 0 ∧ state.dynamicAfter = 0 at empty
      rw [empty.1]
      exact Nat.zero_le _
    · exact (span_types text tv _ _ span).1
  · rcases dynamic with empty | span
    · change state.dynamicFirst = 0 ∧ state.dynamicAfter = 0 at empty
      rw [empty.2]
      exact Nat.zero_le _
    · exact (span_types text tv _ _ span).2
  · exact Nat.le_trans target names.1
  · exact ProcedureBindings.Native.Relative.typed_of_valid tv procedureMetadata
  · refine ⟨arrays.1.1.1, ?_⟩
    intro item member
    have data := arrays.1.1.2 item member
    have name := span_types text tv item.first item.after data.1
    exact ⟨name.1, name.2, data.2.1, data.2.2.2.1⟩

theorem input_iff {text state} (tv : ProcedureBindings.Native.Relative.ValidText limit text) :
    StateInput limit text state ↔ StateTypeBounds state ∧ StateClauses text state :=
  ⟨fun h => (nativeValidState_iff ..).mp h.2, fun h =>
    let valid := (nativeValidState_iff ..).mpr h
    ⟨native_state_record text tv state valid, valid⟩⟩

theorem current (text : Source) (state : ParserState) :
    StateInput 4096 text state ↔ FunctionDeclarationNative.StateInput text state := by
  constructor <;> rintro ⟨⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩, valid⟩ <;>
    exact ⟨⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩, valid⟩

/-- Context, package and embedded qualifiers are carried in the semantic
    part of StateInput. Their positions also fit the wider native types. -/
theorem other_cursors {text state} (tv : ProcedureBindings.Native.Relative.ValidText limit text)
    (ok : StateInput limit text state) :
    1 ≤ state.contextFirst ∧ CursorType limit state.contextFirst ∧
    (CursorType limit state.packageFirst ∧ CursorType limit state.packageAfter) ∧
    (∀ x ∈ state.scalarNames, CursorType limit x.qualifierFirst ∧ CursorType limit x.qualifierAfter) ∧
    (∀ x ∈ state.subtypeNames.items, CursorType limit x.qualifierFirst ∧ CursorType limit x.qualifierAfter) ∧
    (∀ x ∈ state.booleanNames, CursorType limit x.qualifierFirst ∧ CursorType limit x.qualifierAfter) := by
  obtain ⟨types, clauses⟩ := (input_iff tv).mp ok
  have pair : ∀ a b, QualifiedNames.ValidSpan text a b → CursorType limit a ∧ CursorType limit b := by
    rintro a b (empty | span)
    · rw [empty.1, empty.2]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    · exact span_types text tv a b span
  exact ⟨types.contextFirst, cursor_type text tv _ clauses.contextFirst,
    pair _ _ clauses.packageName, fun x mem => pair _ _ (clauses.scalars.2 x mem).2.2.2.2.2,
    fun x mem => pair _ _ (clauses.subtypes.2 x mem).2.2.2.2.2,
    fun x mem => pair _ _ (clauses.booleans.2 x mem).2.2.2⟩

end Silver.Compose.FunctionDeclarationNative.Relative
