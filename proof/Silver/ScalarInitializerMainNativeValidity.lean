module

public import Silver.ScalarInitializerMainPhysicalScan
public import Silver.ScalarInitializerClosedFrameValidity

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Occurrence Occurrence.Mixed Compose Predicate MainWalk MainDispatch ExpressionFunctions

private theorem validTextObject {file arguments state before ctx s kind integers read}
    (source : TextObjectSourceAt file arguments state before ctx s kind integers read)
    (valid : Expressions.ValidState file.prefixBytes state)
    (next : StoredReaderContext ctx (read.nextState file.prefixBytes state kind)) :
    Expressions.ValidState file.prefixBytes (read.nextState file.prefixBytes state kind) := by
  let text := file.prefixBytes
  let added := read.binding text state kind
  have member : added ∈ (read.nextState text state kind).names := List.mem_append_right _ (List.mem_singleton_self _)
  have size := next.sizes added member
  have span := newNameAllowed_span text state _ _ arguments source.header.1
  have last : declarationAfter text state ≤ text.length + 1 := Expressions.model_name_valid _ _
  have value : added.valueFirst ≤ text.length + 1 := by cases kind <;> exact Nat.zero_le _
  have names := valid.2.1
  have nextNames : Expressions.ValidNames text (read.nextState text state kind).names := by
    refine ⟨?_, ?_⟩
    · change (state.names ++ [added]).length ≤ maxBindings
      simp only [List.length_append, List.length_singleton]
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne names.1 source.header.2.1)
    · intro info present
      rcases List.mem_append.mp present with prior | fresh
      · exact names.2 info prior
      · obtain rfl := List.mem_singleton.mp fresh
        exact ⟨⟨span.1, span.2, last⟩, value, size⟩
  have cursor : read.following ≤ text.length + 1 := source.semicolon ▸ fixedAfter_result_bound _ _ ";" false (by decide)
  refine ⟨cursor, nextNames, valid.2.2.1, ?_, valid.2.2.2.2⟩
  change state.target ≤ (state.names ++ [added]).length
  simpa only [List.length_append, List.length_singleton] using Nat.le_succ_of_le valid.2.2.2.1

private theorem validObject {file arguments state before ctx s readers r}
    (read : StoredObject.ReadBy file arguments state before ctx s readers r)
    (valid : Expressions.ValidState file.prefixBytes state)
    (prior : StoredPrefix file ctx state before)
    (next : StoredPrefix file ctx (r.control file state (s.caller ctx before)) (r.after file state s ctx before))
    (last : (r.control file state (s.caller ctx before)).position ≤ file.prefixBytes.length + 1) :
    Expressions.ValidState file.prefixBytes (r.control file state (s.caller ctx before)) := by
  cases r with
  | integer row => exact ((readIntegerDeclaration_iff.mp read).nextValid valid prior.reader.scalars).1
  | boolean row => exact (readBooleanDeclaration_iff.mp read).nextValid valid
  | text kind row => exact validTextObject (readTextObject_iff.mp read) valid next.reader
  | array row =>
    have room := (Expressions.model_arrayParts_valid _ _ valid.1 prior.subtypes prior.arrays.environment.1.1).position
    have source := (readArrayDeclaration_iff room).mp read
    have header := source.header valid.1 prior.arrays.environment.1 prior.subtypes
    have arrays : ArrayBindings.ValidNativeEnvironment file.prefixBytes (row.nextControl file state).arrayNames :=
      ⟨next.arrays.environment.1, header.shape.1.2.2.2.1, valid.arrays.2.2.1, next.arrays.environment.2⟩
    exact ⟨last, valid.2.1, valid.2.2.1, valid.2.2.2.1, valid.2.2.2.2.1, valid.2.2.2.2.2.1,
      arrays, valid.2.2.2.2.2.2.2⟩

private theorem validType {text arguments state kind next} (selected : readMainType text arguments state = some (kind, next))
    (valid : Expressions.ValidState text state) : Expressions.ValidState text next := by
  dsimp only [readMainType] at selected
  split at selected
  · cases selected
    exact Expressions.model_array_type_declaration_valid text state arguments valid
  · split at selected
    · cases selected
      exact Expressions.model_subtype_declaration_valid text state arguments valid
    · contradiction

private theorem finishedFunctionValid {text outer arguments} (valid : Expressions.ValidState text outer)
    (header : FunctionHeaderReady text outer arguments) (following : Nat) (last : following ≤ text.length + 1) :
    Expressions.ValidState text (finishLocal text outer arguments following) := by
  rcases valid with ⟨_, names, dynamic, target, capacity, scalars, arrays, subtypes, booleans, _, param, rest⟩
  have growth := header.grows
  exact ⟨last, names, dynamic, target, capacity, scalars, arrays, subtypes, booleans,
    FunctionBindings.append_valid header.valid.functions header.room header.signature,
    Nat.le_trans param (Nat.succ_le_succ (Nat.le_of_lt growth)), rest⟩

/-- The installed footer preserves the incoming native fields and extends only
its verified procedure pool. Keeping the actual ending abstract avoids reducing
the complete statement interpreter while proving these record projections. -/
private theorem installedProcedureValid (input : ProcedureBodyNative.Input) (ending : ProcedureBodyNative.Ending)
    (valid : Expressions.ValidState input.text input.outer)
    (metadata : ProcedureBindings.ValidMetadata input.text input.frame.procedures)
    (space : input.frame.procedures.items.length < ProcedureBindings.maxProcedures)
    (signature : ProcedureBindings.ValidSignature input.text input.frame.procedures
      (procedureSourceEntry input.frame input.first input.after))
    (preserved : input.outer.procedures.parameters.length ≤ input.frame.procedures.parameters.length)
    (last : (ending.install input).position ≤ input.text.length + 1) :
    Expressions.ValidState input.text (ending.install input) := by
  rcases valid with ⟨_, names, dynamic, target, capacity, scalars, arrays, subtypes, booleans, functions,
    first, room, _, proc, rest⟩
  exact ⟨last, names, dynamic, target, capacity, scalars, arrays, subtypes, booleans, functions, first, room,
    ProcedureBindings.append_valid metadata space signature,
    Nat.le_trans proc (Nat.succ_le_succ preserved), rest⟩

private theorem enteredProcedureValid {text state arguments calls} (valid : Expressions.ValidState text state)
    (ok : (ProcedureBodyNative.declaration calls text state arguments).position ≠ 0)
    (last : (ProcedureBodyNative.declaration calls text state arguments).position ≤ text.length + 1) :
    Expressions.ValidState text (ProcedureBodyNative.declaration calls text state arguments) := by
  have header := (ProcedureBodyNative.declaration_header valid ok).1
  obtain ⟨allowed, params, _, entered⟩ := ProcedureBodyNative.declaration_stages ok
  let h := procedureHeaderFrame text state arguments
  have info := procedureHeader_pool valid.procedures valid.2.2.2.2.2.2.2.1 valid.arrayTypes params
  have space : h.procedures.items.length < ProcedureBindings.maxProcedures := by
    change (procedureHeaderParameters text state arguments).procedures.items.length < _
    rw [info.items]
    change state.procedures.items.length < _
    exact Nat.lt_of_le_of_ne valid.procedures.1 (fun full => allowed (.inr (.inr (.inr (.inl full)))))
  obtain ⟨more, suffix, _⟩ := info.extension
  have preserved : state.procedures.parameters.length ≤ h.procedures.parameters.length := by
    change _ ≤ (procedureHeaderParameters text state arguments).procedures.parameters.length
    rw [suffix, List.length_append]
    omega
  have done := ProcedureBodyNative.accepted (entered ▸ ok)
  rw [entered, done.2.2.2.2] at last ⊢
  let input := ProcedureBodyNative.inputAt text state arguments
  let ending := ((ProcedureBodyNative.Frame.initial calls input).bindInputs.prepare calls).ending calls
  exact installedProcedureValid input ending valid header.valid.procedures space header.signature preserved last

/-- Carry the native Valid_State facts through every selected declaration.
The stored reader facts alone do not constrain unused parameter metadata. -/
theorem stepValid {p : MainWalk.Program} {s next row checks} (parsed : Step p s next row checks)
    (valid : Expressions.ValidState p.file.prefixBytes s.parser) (ready : Ready p s) (following : Ready p next)
    (bound : next.parser.position ≤ p.file.prefixBytes.length + 1) :
    Expressions.ValidState p.file.prefixBytes next.parser := by
  cases parsed with
  | object r _ => exact validObject r.property valid ready.objects following.objects bound
  | typeDecl selected => exact validType (MainDispatch.choose_source selected) valid
  | @ordinary next d lengths after unit selected orig observed =>
    obtain ⟨rfl, ok⟩ := MainDispatch.choose_source selected
    rw [← unit] at ok valid bound ⊢
    have header := (FunctionBodyNative.declaration_header valid ok).1
    have finish := (observed.installed orig ok).2.2.2.2.2.2.2.2
    rw [finish] at bound ⊢
    have check := finishedFunctionValid valid header _ bound
    simpa only [Ordinary.LocalFunction.installed, orig.resultRead, finishLocal, functionSourceEntry,
      Expressions.ValidState] using check
  | @procedure next d lengths after unit selected original observed =>
    obtain ⟨rfl, ok⟩ := MainDispatch.choose_source selected
    exact enteredProcedureValid valid ok bound
  | @expression body next source selected =>
    obtain ⟨rfl, ok⟩ := MainDispatch.choose_source selected
    have header := (FunctionBodyNative.declaration_header valid ok).1
    rw [source.installed] at bound ⊢
    exact finishedFunctionValid valid header _ bound

end Silver.ScalarFunctions.Initializers.MainPhysical
