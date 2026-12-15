module

public import Silver.ScalarCallSourceInputs
public import Silver.ScalarCallOriginalSpans

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open PackageBindings

def readArguments (text : Text) (catalog : Visibility.Catalog) (callee : Callee)
    (read : FunctionBindings.Formal → Nat → Option (ParsedInput α)) (nameAfter : Nat) : CallOpening → Option (Inputs α)
  | .bare => some ⟨[], nameAfter⟩
  | .inputs cursor first count =>
    readInputList text catalog callee read first (first + count - 1) (List.range' first count)
      cursor false ScalarAssociations.noFormals

inductive ArgumentsAt (text : Text) (catalog : Visibility.Catalog) (callee : Callee) (g : InputGrammar text.bytes α)
    (nameAfter : Nat) : CallOpening → Inputs α → Prop
  | bare : ArgumentsAt text catalog callee g nameAfter .bare ⟨[], nameAfter⟩
  | inputs {cursor first count args} :
      InputsAt text catalog callee g first (first + count - 1) (List.range' first count)
        cursor false ScalarAssociations.noFormals args →
      ArgumentsAt text catalog callee g nameAfter (.inputs cursor first count) args

private theorem range_window {first count} : ∀ i ∈ List.range' first count, first ≤ i ∧ i ≤ first + count - 1 := by
  intro i member
  obtain ⟨offset, below, rfl⟩ := List.mem_range'.mp member
  exact ⟨by omega, by omega⟩

theorem readArguments_iff {text : Text} {catalog callee} {g : InputGrammar text.bytes α}
    {position nameAfter opening args} (opened : OpeningAt text.bytes catalog callee position nameAfter opening)
    (bounded : nameAfter ≤ text.bytes.length + 1) :
    readArguments text catalog callee g.read nameAfter opening = some args ↔
      ArgumentsAt text catalog callee g nameAfter opening args := by
  have extent := opened.bounds bounded
  cases opening with
  | bare =>
    constructor
    · rintro ⟨⟩
      exact .bare
    · rintro ⟨⟩
      rfl
  | inputs cursor first count =>
    rw [readArguments, readInputList_iff extent.2.1 range_window]
    exact ⟨ArgumentsAt.inputs, fun h => by cases h; assumption⟩

structure WrittenCall (α : Type) where
  header : Header
  args : Inputs α

def readWrittenCall (text : Text) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (read : FunctionBindings.Formal → Nat → Option (ParsedInput α))
    (position : Nat) (kind : FunctionBindings.ScalarKind) : Option (WrittenCall α) := do
  let header ← readHeader text ctx catalog mask position kind
  let args ← readArguments text catalog header.callee read header.nameAfter header.opening
  some ⟨header, args⟩

structure WrittenCallAt (text : Text) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (g : InputGrammar text.bytes α) (position : Nat) (kind : FunctionBindings.ScalarKind)
    (call : WrittenCall α) : Prop where
  header : HeaderAt text ctx catalog mask position kind call.header
  args : ArgumentsAt text catalog call.header.callee g call.header.nameAfter call.header.opening call.args

theorem readWrittenCall_iff {text : Text} {ctx catalog mask} {g : InputGrammar text.bytes α} {position kind call}
    (bounded : position ≤ text.bytes.length + 1) :
    readWrittenCall text ctx catalog mask g.read position kind = some call ↔
      WrittenCallAt text ctx catalog mask g position kind call := by
  constructor
  · intro success
    obtain ⟨header, found, tail⟩ := Option.bind_eq_some_iff.mp success
    obtain ⟨args, parsed, finish⟩ := Option.bind_eq_some_iff.mp tail
    cases finish
    have declared := (readHeader_iff bounded).mp found
    exact ⟨declared, (readArguments_iff declared.opening (head_bounds bounded declared.head).2).mp parsed⟩
  · intro original
    obtain ⟨declared, inputs⟩ := original
    have head := (readHeader_iff bounded).mpr declared
    have args := (readArguments_iff declared.opening (head_bounds bounded declared.head).2).mpr inputs
    simp only [readWrittenCall, head, Option.bind_eq_bind, Option.bind_some, args]

theorem WrittenCallAt.unique {text : Text} {ctx catalog mask} {g : InputGrammar text.bytes α} {position kind left right}
    (bounded : position ≤ text.bytes.length + 1)
    (first : WrittenCallAt text ctx catalog mask g position kind left) (second : WrittenCallAt text ctx catalog mask g position kind right) :
    left = right :=
  Option.some.inj (((readWrittenCall_iff bounded).mpr first).symm.trans ((readWrittenCall_iff bounded).mpr second))

theorem head_first {text : Text} {ctx catalog mask position callee after}
    (bounded : position ≤ text.bytes.length + 1) (head : Visibility.HeadAt text ctx catalog mask position callee after) :
    position ≤ Compose.skipAt text.bytes position ∧ Compose.skipAt text.bytes position < after := by
  obtain ⟨ref, _, original, visible, _, rfl⟩ := head
  have skip := QualifiedNames.skip_bounds text.bytes position bounded
  have read := (QualifiedNames.read_skipped text.bytes position).trans (QualifiedNames.read_complete original)
  have span := QualifiedNames.read_success text.bytes _ skip.2 (read ▸ visible.1)
  rw [read] at span
  exact ⟨skip.1, span.2.2.1⟩

theorem InputsAt.all_payloads {text catalog callee} {g : InputGrammar text.bytes α} {first last ordinals position named seen args}
    (original : InputsAt text catalog callee g first last ordinals position named seen args) :
    ∀ arg ∈ args.written, g.At (sourceFormal catalog callee arg.selection.formal) arg.selection.payloadFirst arg.input := by
  induction original with
  | nil => simp
  | cons step _ ih =>
    intro arg member
    rcases List.mem_cons.mp member with rfl | later
    · exact step.payload
    · exact ih arg later

theorem WrittenCallAt.payloads {text : Text} {ctx catalog mask} {g : InputGrammar text.bytes α} {position kind call}
    (source : WrittenCallAt text ctx catalog mask g position kind call) :
    ∀ arg ∈ call.args.written, g.At (sourceFormal catalog call.header.callee arg.selection.formal)
      arg.selection.payloadFirst arg.input := by
  rcases call with ⟨⟨callee, after, opening⟩, args⟩
  have parsed := source.args
  dsimp only at parsed ⊢
  cases parsed with
  | bare => simp
  | inputs list => exact list.all_payloads

private theorem OpeningAt.signature {text catalog callee position after opening}
    (original : OpeningAt text catalog callee position after opening) :
    match opening with
    | .bare => (sourceSignature catalog callee).count = 0
    | .inputs _ first count =>
      (sourceSignature catalog callee).formalFirst = first ∧ (sourceSignature catalog callee).count = count := by
  cases original with
  | bare zero _ => exact zero
  | inputs => exact ⟨rfl, rfl⟩

theorem arguments_from_head {text : Text} {catalog} {g : InputGrammar text.bytes α}
    {position cursor} {header : Header} {args} (start : cursor < header.nameAfter)
    (stop : header.nameAfter ≤ text.bytes.length + 1)
    (opened : OpeningAt text.bytes catalog header.callee position header.nameAfter header.opening)
    (parsed : ArgumentsAt text catalog header.callee g header.nameAfter header.opening args) :
    (args.written.map fun arg => arg.selection.formal).Perm
        (List.range' (sourceSignature catalog header.callee).formalFirst (sourceSignature catalog header.callee).count) ∧
      cursor < args.after ∧ args.after ≤ text.bytes.length + 1 ∧
      ∀ arg ∈ args.written, cursor < arg.selection.payloadFirst ∧
        arg.selection.payloadFirst < arg.input.after ∧ arg.input.after < args.after := by
  rcases header with ⟨callee, after, opening⟩
  dsimp only at parsed ⊢
  have shape := opened.signature
  have extent := opened.bounds stop
  cases parsed with
  | bare =>
    change (sourceSignature catalog callee).count = 0 at shape
    exact ⟨by simp [shape], start, stop, by simp⟩
  | inputs list =>
    obtain ⟨first, count⟩ := shape
    obtain ⟨advanced, cursorBound, _, countPositive, _⟩ := extent
    have fromArgs := list.extents cursorBound range_window
    rw [first, count]
    refine ⟨list.permutation countPositive cursorBound, by omega, fromArgs.2.1, ?_⟩
    intro arg member
    have item := (fromArgs.2.2 arg member).2.2
    exact ⟨by omega, item.2⟩

private theorem arguments_properties {text : Text} {ctx catalog mask} {g : InputGrammar text.bytes α}
    {position kind header args} (bounded : position ≤ text.bytes.length + 1)
    (declared : HeaderAt text ctx catalog mask position kind header)
    (parsed : ArgumentsAt text catalog header.callee g header.nameAfter header.opening args) :
    (args.written.map fun arg => arg.selection.formal).Perm
        (List.range' (sourceSignature catalog header.callee).formalFirst (sourceSignature catalog header.callee).count) ∧
      Compose.skipAt text.bytes position < args.after ∧ args.after ≤ text.bytes.length + 1 ∧
      ∀ arg ∈ args.written, Compose.skipAt text.bytes position < arg.selection.payloadFirst ∧
        arg.selection.payloadFirst < arg.input.after ∧ arg.input.after < args.after :=
  arguments_from_head (head_first bounded declared.head).2 (head_bounds bounded declared.head).2 declared.opening parsed

def OriginalFile.text (file : OriginalFile) : Text := ⟨1, file.prefixBytes⟩

theorem WrittenCallAt.bounds {text : Text} {ctx catalog mask} {g : InputGrammar text.bytes α}
    {position kind call} (source : WrittenCallAt text ctx catalog mask g position kind call)
    (bounded : position ≤ text.bytes.length + 1) : position < call.args.after ∧ call.args.after ≤ text.bytes.length + 1 := by
  have head := (head_first bounded source.header.head).1
  have args := arguments_properties bounded source.header source.args
  exact ⟨Nat.lt_of_le_of_lt head args.2.1, args.2.2.1⟩

theorem WrittenCallAt.payload_range {text : Text} {ctx catalog mask} {g : InputGrammar text.bytes α}
    {position kind call} (source : WrittenCallAt text ctx catalog mask g position kind call)
    (bounded : position ≤ text.bytes.length + 1) {arg} (member : arg ∈ call.args.written) :
    position < arg.selection.payloadFirst ∧ arg.selection.payloadFirst < arg.input.after ∧
      arg.input.after < call.args.after ∧ call.args.after ≤ text.bytes.length + 1 := by
  have head := (head_first bounded source.header.head).1
  have args := arguments_properties bounded source.header source.args
  have item := args.2.2.2 arg member
  exact ⟨Nat.lt_of_le_of_lt head item.1, item.2.1, item.2.2, args.2.2.1⟩

private theorem InputsAt.with_payloads {text catalog callee} {first last ordinals p named seen args}
    {left right : InputGrammar text.bytes α}
    (source : InputsAt text catalog callee left first last ordinals p named seen args)
    (inputs : ∀ arg ∈ args.written, right.At (sourceFormal catalog callee arg.selection.formal) arg.selection.payloadFirst arg.input) :
    InputsAt text catalog callee right first last ordinals p named seen args := by
  induction source with
  | nil => exact .nil
  | cons step _ ih =>
    exact .cons ⟨step.selected, step.fresh, inputs _ List.mem_cons_self, step.delimiter⟩
      (ih (fun arg m => inputs arg (List.mem_cons_of_mem _ m)))

theorem WrittenCallAt.with_payloads {text : Text} {ctx catalog mask p kind call} {left right : InputGrammar text.bytes α}
    (source : WrittenCallAt text ctx catalog mask left p kind call)
    (inputs : ∀ arg ∈ call.args.written, right.At (sourceFormal catalog call.header.callee arg.selection.formal)
      arg.selection.payloadFirst arg.input) : WrittenCallAt text ctx catalog mask right p kind call := by
  rcases call with ⟨⟨callee, nameAfter, opening⟩, args⟩
  obtain ⟨header, original⟩ := source
  refine ⟨header, ?_⟩
  dsimp only at original inputs ⊢
  cases original with
  | bare => exact .bare
  | inputs list => exact .inputs (list.with_payloads inputs)

def WrittenCall.entry (call : WrittenCall α) (file : OriginalFile) (position : Nat)
    (kind : FunctionBindings.ScalarKind) (meaning : α → β) : Entry β :=
  let site := file.site ⟨Compose.skipAt file.prefixBytes position, call.args.after⟩
  ⟨⟨site, kind, call.header.callee⟩, call.args.written.map fun arg =>
    let payload := file.site ⟨arg.selection.payloadFirst, arg.input.after⟩
    (arg.selection.formal, ⟨payload.span, meaning arg.input.value⟩)⟩

theorem WrittenCallAt.entry_bounds {file : OriginalFile} {ctx catalog mask} {g : InputGrammar file.prefixBytes α}
    {position kind call} (source : WrittenCallAt file.text ctx catalog mask g position kind call)
    (started : file.first ≤ position) (bounded : position ≤ file.prefixBytes.length + 1) (valid : file.Valid) (meaning : α → β) :
    let entry := call.entry file position kind meaning
    0 < entry.key.site.span.first ∧ entry.key.site.span.first < entry.key.site.span.after ∧
      entry.key.site.span.after ≤ file.source.length + 1 ∧
      (entry.written.map Prod.fst).Perm
        (List.range' (sourceSignature catalog call.header.callee).formalFirst (sourceSignature catalog call.header.callee).count) ∧
      ∀ arg ∈ entry.written, entry.key.site.span.first < arg.2.span.first ∧
        arg.2.span.first < arg.2.span.after ∧ arg.2.span.after < entry.key.site.span.after := by
  obtain ⟨permutation, ordered, finished, payloads⟩ := arguments_properties bounded source.header source.args
  have start := (head_first bounded source.header.head).1
  have inside : file.Contains ⟨Compose.skipAt file.prefixBytes position, call.args.after⟩ :=
    ⟨Nat.le_trans started start, ordered, finished⟩
  have span := file.site_bounds valid inside
  refine ⟨span.1, span.2.1, span.2.2, ?_, ?_⟩
  · simpa only [WrittenCall.entry, List.map_map, Function.comp_def] using permutation
  · intro pair member
    obtain ⟨arg, present, rfl⟩ := List.mem_map.mp member
    obtain ⟨starts, progress, ends⟩ := payloads arg present
    dsimp only [WrittenCall.entry, OriginalFile.site]
    have lower := inside.1
    change Compose.skipAt file.prefixBytes position < arg.selection.payloadFirst at starts
    change file.first ≤ Compose.skipAt file.prefixBytes position at lower
    omega

end Silver.ScalarFunctions.Occurrence
