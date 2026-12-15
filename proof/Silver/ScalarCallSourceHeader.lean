module

public import Silver.ScalarCallMixedGroupMarks
public import Silver.ScalarCallSourceFormals

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open PackageBindings

/-- A punctuation token occupies consecutive source bytes after trivia. -/
def PunctuationAt (text : Source) (position : Nat) (spelling : String) (after : Nat) : Prop :=
  let first := Cursor.triviaPosition text position
  let bytes := spelling.toList.map Char.toNat
  position ≠ 0 ∧ bytes.length ≤ text.length + 1 - first ∧
    (∀ i : Fin bytes.length, lowercase (Cursor.byteAt text (first + i.val)) = bytes[i.val]) ∧
    after = first + spelling.toList.length

theorem punctuation_iff {text : Source} {position after : Nat} {spelling : String}
    (nonempty : 0 < spelling.toList.length) :
    PunctuationAt text position spelling after ↔
      Compose.fixedAfter text position spelling false = after ∧ after ≠ 0 := by
  unfold PunctuationAt Compose.fixedAfter Compose.fixedAt
  dsimp only
  by_cases zero : position = 0
  · simp [zero, eq_comm]
  · simp only [zero, ↓reduceIte, Bool.not_false, Bool.true_or, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq]
    split
    · rename_i matched
      constructor
      · rintro ⟨_, _, _, rfl⟩
        exact ⟨rfl, by omega⟩
      · rintro ⟨rfl, _⟩
        exact ⟨zero, matched.1, matched.2, rfl⟩
    · rename_i missing
      constructor
      · rintro ⟨_, fits, bytes, _⟩
        exact False.elim (missing ⟨fits, bytes⟩)
      · rintro ⟨rfl, present⟩
        contradiction

theorem no_punctuation_iff {text : Source} {position : Nat} {spelling : String}
    (nonempty : 0 < spelling.toList.length) :
    (¬ ∃ after, PunctuationAt text position spelling after) ↔
      Compose.fixedAfter text position spelling false = 0 := by
  constructor
  · intro missing
    apply Classical.byContradiction
    intro present
    exact missing ⟨_, (punctuation_iff nonempty).mpr ⟨rfl, present⟩⟩
  · intro missing ⟨after, written⟩
    have found := (punctuation_iff nonempty).mp written
    exact found.2 (found.1.symm.trans missing)

def functionEffectsAllowed (catalog : Visibility.Catalog) : Callee → Bool
  | .localFunction _ => true
  | .packageFunction id =>
    let routine := catalog.library.routineAt id
    decide (routine.mayWrite = emptyStateSet) && within routine.mayRead catalog.library.states.length

def inputModes (catalog : Visibility.Catalog) (callee : Callee) (first count : Nat) : Bool :=
  match callee with
  | .localFunction _ => true
  | .packageFunction _ =>
    (List.range' first count).all fun i => decide ((catalog.library.parameterAt i).mode = .input)

theorem packageInputModes_iff {catalog : Visibility.Catalog} {id first count : Nat} :
    inputModes catalog (.packageFunction id) first count = true ↔
      ∀ i, first ≤ i → i < first + count → (catalog.library.parameterAt i).mode = .input := by
  simp only [inputModes, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro allInputs i lower upper
    exact allInputs i (List.mem_range'.mpr ⟨i - first, by omega, by omega⟩)
  · intro allInputs i inside
    obtain ⟨offset, bound, rfl⟩ := List.mem_range'.mp inside
    exact allInputs _ (by omega) (by omega)

def ResultAllowed (catalog : Visibility.Catalog) (callee : Callee) (kind : FunctionBindings.ScalarKind) : Prop :=
  (sourceSignature catalog callee).resultKind = kind ∧
    (sourceSignature catalog callee).resultBounds.isEmpty = false ∧ functionEffectsAllowed catalog callee = true

instance (catalog callee kind) : Decidable (ResultAllowed catalog callee kind) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The native formal-pool window for a nonempty argument list. -/
def ValidWindow (catalog : Visibility.Catalog) (callee : Callee) : Prop :=
  let item := sourceSignature catalog callee
  let limit := inputLimit catalog callee
  0 < item.formalFirst ∧ item.formalFirst ≤ limit ∧ item.count ≤ limit - item.formalFirst + 1 ∧
    inputModes catalog callee item.formalFirst item.count = true

instance (catalog callee) : Decidable (ValidWindow catalog callee) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

inductive CallOpening
  | bare
  | inputs (cursor first count : Nat)
  deriving DecidableEq, Repr

inductive OpeningAt (text : Source) (catalog : Visibility.Catalog) (callee : Callee)
    (position nameAfter : Nat) : CallOpening → Prop
  | bare : (sourceSignature catalog callee).count = 0 →
      (¬ ∃ after, PunctuationAt text nameAfter "(" after) → OpeningAt text catalog callee position nameAfter .bare
  | inputs {cursor} : (sourceSignature catalog callee).count ≠ 0 →
      PunctuationAt text nameAfter "(" cursor → position < cursor → ValidWindow catalog callee →
      Mixed.GroupScan.contains text cursor .matchingClose = true →
      OpeningAt text catalog callee position nameAfter
        (.inputs cursor (sourceSignature catalog callee).formalFirst (sourceSignature catalog callee).count)

def readOpening (text : Source) (catalog : Visibility.Catalog) (callee : Callee)
    (position nameAfter : Nat) : Option CallOpening :=
  let cursor := Compose.fixedAfter text nameAfter "(" false
  let item := sourceSignature catalog callee
  if item.count = 0 then
    if cursor = 0 then some .bare else none
  else if position < cursor ∧ ValidWindow catalog callee ∧ Mixed.GroupScan.contains text cursor .matchingClose then
    some (.inputs cursor item.formalFirst item.count)
  else none

theorem readOpening_iff {text catalog callee position nameAfter opening} :
    readOpening text catalog callee position nameAfter = some opening ↔
      OpeningAt text catalog callee position nameAfter opening := by
  constructor
  · intro read
    unfold readOpening at read
    dsimp only at read
    split at read
    · rename_i zero
      split at read
      · rename_i bare
        cases read
        exact .bare zero ((no_punctuation_iff (by decide)).mpr bare)
      · contradiction
    · rename_i positive
      split at read
      · rename_i valid
        cases read
        exact .inputs positive ((punctuation_iff (by decide)).mpr ⟨rfl, Nat.ne_of_gt (Nat.zero_lt_of_lt valid.1)⟩)
          valid.1 valid.2.1 valid.2.2
      · contradiction
  · intro written
    cases written with
    | bare zero absent =>
      simp [readOpening, zero, (no_punctuation_iff (by decide)).mp absent]
    | inputs positive written advanced valid matched =>
      have token := (punctuation_iff (by decide)).mp written
      simp [readOpening, positive, token.1, advanced, valid, matched]

structure Header where
  callee : Callee
  nameAfter : Nat
  opening : CallOpening
  deriving DecidableEq, Repr

/-- Resolves the original head and its argument opening. The payload reader
accounts for each comma and the matching closing parenthesis. -/
def readHeader (text : Text) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (position : Nat) (kind : FunctionBindings.ScalarKind) : Option Header :=
  (Visibility.readHead text ctx catalog mask position).bind fun (callee, after) =>
    if ResultAllowed catalog callee kind then
      (readOpening text.bytes catalog callee position after).map fun opening => ⟨callee, after, opening⟩
    else none

structure HeaderAt (text : Text) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (position : Nat) (kind : FunctionBindings.ScalarKind) (header : Header) : Prop where
  head : Visibility.HeadAt text ctx catalog mask position header.callee header.nameAfter
  result : ResultAllowed catalog header.callee kind
  opening : OpeningAt text.bytes catalog header.callee position header.nameAfter header.opening

theorem readHeader_iff {text : Text} {ctx catalog mask position kind header}
    (bounded : position ≤ text.bytes.length + 1) :
    readHeader text ctx catalog mask position kind = some header ↔
      HeaderAt text ctx catalog mask position kind header := by
  constructor
  · intro read
    obtain ⟨⟨callee, after⟩, head, rest⟩ := Option.bind_eq_some_iff.mp read
    change (if ResultAllowed catalog callee kind then _ else none) = some header at rest
    split at rest
    · rename_i allowed
      obtain ⟨opening, parsed, rfl⟩ := Option.map_eq_some_iff.mp rest
      exact ⟨(Visibility.readHead_iff bounded).mp head, allowed, readOpening_iff.mp parsed⟩
    · contradiction
  · intro written
    cases header with
    | mk callee nameAfter opening =>
      have head := (Visibility.readHead_iff bounded).mpr written.head
      have opened := readOpening_iff.mpr written.opening
      simp only [readHeader, head, Option.bind_some, written.result, ↓reduceIte, opened, Option.map_some]

theorem HeaderAt.unique {text : Text} {ctx catalog mask position kind first second}
    (bounded : position ≤ text.bytes.length + 1)
    (left : HeaderAt text ctx catalog mask position kind first) (right : HeaderAt text ctx catalog mask position kind second) :
    first = second :=
  Option.some.inj (((readHeader_iff bounded).mpr left).symm.trans ((readHeader_iff bounded).mpr right))

theorem HeaderAt.result_type {text ctx catalog mask position kind header}
    (source : HeaderAt text ctx catalog mask position kind header) :
    Predicate.resultType (sourceSignature catalog header.callee) =
      match kind with
      | .integer => .integer (sourceSignature catalog header.callee).resultBounds
      | .boolean => .boolean := by
  cases kind <;> simp only [Predicate.resultType, source.result.1]

theorem head_bounds {text : Text} {ctx catalog mask position callee after}
    (bounded : position ≤ text.bytes.length + 1) (head : Visibility.HeadAt text ctx catalog mask position callee after) :
    position < after ∧ after ≤ text.bytes.length + 1 := by
  obtain ⟨ref, _, original, visible, _, rfl⟩ := head
  have read := QualifiedNames.read_complete original
  have found := QualifiedNames.read_success text.bytes position bounded (read ▸ visible.1)
  rw [read] at found
  exact found.2.2

theorem OpeningAt.bounds {text catalog callee position after opening} (bounded : after ≤ text.length + 1)
    (source : OpeningAt text catalog callee position after opening) :
    match opening with
    | .bare => True
    | .inputs cursor first count => after < cursor ∧ cursor ≤ text.length + 1 ∧
      0 < first ∧ 0 < count ∧ first + count - 1 ≤ inputLimit catalog callee := by
  cases source with
  | bare => trivial
  | inputs positive written _ window _ =>
    obtain ⟨token, found⟩ := (punctuation_iff (by decide)).mp written
    have advanced := Compose.Expressions.model_fixed_advances text after "(" false bounded
      (by decide) (token ▸ found)
    have boundary := Compose.Expressions.model_fixed_valid text after "(" false bounded
    rw [token] at advanced boundary
    obtain ⟨start, active, size, _⟩ := window
    exact ⟨advanced, boundary, start, Nat.pos_of_ne_zero positive, by omega⟩

theorem head_active {text ctx catalog mask position callee after}
    (head : Visibility.HeadAt text ctx catalog mask position callee after) :
    match callee with
    | .localFunction id => 0 < id ∧ id ≤ catalog.locals.items.length
    | .packageFunction id => 0 < id ∧ id ≤ catalog.library.completed ∧ (catalog.library.routineAt id).kind = .function := by
  obtain ⟨ref, pre, _, _, selected, _⟩ := head
  cases callee <;> cases pre <;> first
    | exact False.elim selected
    | exact ⟨selected.positive, selected.active⟩
    | exact ⟨selected.1.positive, selected.1.active, selected.2.2⟩

theorem bare_package {text ctx catalog mask position kind callee after}
    (locals : FunctionBindings.ValidMetadata text.bytes catalog.locals)
    (source : HeaderAt text ctx catalog mask position kind ⟨callee, after, .bare⟩) :
    ∃ id, callee = .packageFunction id ∧ (catalog.library.routineAt id).count = 0 := by
  have zero : (sourceSignature catalog callee).count = 0 := by
    cases source.opening with | bare h _ => exact h
  have active := head_active source.head
  cases callee with
  | packageFunction id => exact ⟨id, rfl, zero⟩
  | localFunction id =>
    have present := FunctionBindings.signature_mem active.1 active.2
    have nonempty := (locals.2.2.2 _ present).2.1
    exact False.elim ((Nat.ne_of_gt nonempty) zero)

end Silver.ScalarFunctions.Occurrence
