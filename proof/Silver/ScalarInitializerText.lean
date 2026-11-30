module

public import Silver.ScalarInitializerCapture
public import Silver.ComposeBindingBounds
public import Silver.PathBounds
public import Silver.StringLengths
public import Silver.StringObjectBounds

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Integer Compose StringObjectBounds

/-- A dynamic object keeps its actual bounds as well as its bytes. Only fixed
objects expose their bounds to indexed reads. Null slices keep both endpoints. -/
inductive TextDomain
  | fixed (bounds : Bounds)
  | argument

def TextDomain.lengthBound : TextDomain → Bindings.Bound
  | .fixed bounds => .fixed bounds.length
  | .argument => .argument

structure TextCell where
  domain : TextDomain
  mutable : Bool

abbrev TextNames := Nat → Option TextCell

def TextNames.shape (names : TextNames) : Bindings.Shape := fun i =>
  (names i).map fun c => ⟨c.domain.lengthBound, c.mutable⟩

def TextNames.fixed (names : TextNames) (index : Nat) : Option Bounds := do
  let cell ← names index
  let .fixed bounds := cell.domain | none
  some bounds

structure TextValue where
  bytes : Source
  bounds : Bounds

def TextValue.canonical (bytes : Source) : TextValue := ⟨bytes, .canonical bytes.length⟩

structure TextValue.Valid (v : TextValue) : Prop where
  printable : Bindings.Printable v.bytes
  length : v.bytes.length = v.bounds.length
  bounds : v.bounds.Valid

def TextValue.Fits (v : TextValue) (input : Source) (domain : TextDomain) : Prop :=
  v.Valid ∧ match domain with
  | .fixed bounds => v.bounds = bounds
  | .argument => v.bytes.length = input.length

abbrev TextStore := Nat → TextValue

def TextNames.Fits (names : TextNames) (input : Source) (store : TextStore) : Prop :=
  ∀ i cell, names i = some cell → (store i).Fits input cell.domain

theorem TextNames.Fits.shape {names : TextNames} {input : Source} {store : TextStore}
    (fits : names.Fits input store) : Bindings.Fits names.shape input (fun i => (store i).bytes) := by
  intro i info found
  obtain ⟨cell, member, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨valid, domain⟩ := fits i cell member
  refine ⟨?_, valid.printable⟩
  cases eq : cell.domain with
  | fixed b => simp only [eq] at domain ⊢; exact valid.length.trans (congrArg Bounds.length domain)
  | argument => simp only [eq] at domain ⊢; exact domain

theorem TextNames.Fits.fixed {names : TextNames} {input : Source} {store : TextStore} {i : Nat} {b : Bounds}
    (fits : names.Fits input store) (found : names.fixed i = some b) :
    (store i).Valid ∧ (store i).bounds = b := by
  obtain ⟨cell, member, rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨valid, domain⟩ := fits i cell member
  cases eq : cell.domain <;> simp only [eq] at rest domain
  · cases rest; exact ⟨valid, domain⟩
  · contradiction

structure TextEstimate where
  length : LengthSummary
  first : Interval
  last : Interval

def TextEstimate.Fits (e : TextEstimate) (input : Source) (v : TextValue) : Prop :=
  v.Valid ∧ e.length.Contains input.length v.bytes.length ∧
    e.first.Contains v.bounds.first ∧ e.last.Contains v.bounds.last

def TextEstimate.fixed (b : Bounds) : TextEstimate :=
  ⟨.ofExact (.fixed b.length : Bindings.Bound).summary, .singleton b.first, .singleton b.last⟩

def TextEstimate.dynamic : TextEstimate := ⟨.ofExact Bindings.Bound.argument.summary, .full, .full⟩

def TextDomain.estimate : TextDomain → TextEstimate
  | .fixed b => .fixed b
  | .argument => .dynamic

theorem TextDomain.estimate_fits {domain : TextDomain} {input : Source} {v : TextValue}
    (fits : v.Fits input domain) : domain.estimate.Fits input v := by
  obtain ⟨valid, matching⟩ := fits
  cases domain with
  | fixed b =>
    change v.bounds = b at matching
    cases matching
    exact ⟨valid, (LengthSummary.ofExact_contains ..).mpr (by simpa [Bindings.Bound.summary, Bindings.Summary.length] using valid.length),
      (Interval.singleton_contains ..).mpr rfl, (Interval.singleton_contains ..).mpr rfl⟩
  | argument =>
    exact ⟨valid, (LengthSummary.ofExact_contains ..).mpr (by simpa [Bindings.Bound.summary, Bindings.Summary.length] using matching),
      valid.bounds.1, valid.bounds.2.1⟩

def TextEstimate.accepts (e : TextEstimate) (domain : TextDomain) : Bool :=
  decide (e.length.exact = some domain.lengthBound.summary) &&
    match domain with
    | .argument => true
    | .fixed b => decide (e.first = .singleton b.first ∧ e.last = .singleton b.last)

theorem TextEstimate.accepts_sound {e : TextEstimate} {domain : TextDomain} {input : Source} {v : TextValue}
    (checked : e.accepts domain = true) (fits : e.Fits input v) : v.Fits input domain := by
  obtain ⟨exactLength, ends⟩ := Bool.and_eq_true_iff.mp checked
  refine ⟨fits.1, ?_⟩
  cases domain with
  | fixed b =>
    obtain ⟨a, z⟩ := of_decide_eq_true ends
    have first := (Interval.singleton_contains ..).mp (a ▸ fits.2.2.1)
    have last := (Interval.singleton_contains ..).mp (z ▸ fits.2.2.2)
    cases h : v.bounds; cases b; simp_all
  | argument =>
    have length := (LengthSummary.exact_contains (of_decide_eq_true exactLength) ..).mp fits.2.1
    simpa [TextDomain.lengthBound, Bindings.Bound.summary, Bindings.Summary.length] using length

private theorem canonical_valid (bytes : Source) (printable : Bindings.Printable bytes)
    (bound : bytes.length ≤ maxSourceLength) : (TextValue.canonical bytes).Valid := by
  refine ⟨printable, (Bounds.canonical_length _).symm, ?_⟩
  simp only [TextValue.canonical, Bounds.Valid, Bounds.canonical, InRange, minValue, maxValue, maxSourceLength] at *
  omega

private theorem length_limits {s : LengthSummary} {n len : Nat} (fits : s.Contains n len) (cap : n ≤ maxSourceLength) :
    s.minimumLength ≤ len ∧ len ≤ s.upper.length maxSourceLength := by
  have lo := fits.2.1
  have hi := fits.2.2
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) lo,
    Nat.le_trans hi (Nat.add_le_add_left (Nat.mul_le_mul_left _ cap) _)⟩

/-- The sum uses the actual first bound of the left object when it is nonnull.
If it is null, the right operand supplies both original endpoints. -/
def TextEstimate.concatenate (left right : TextEstimate) : Option TextEstimate :=
  let length := left.length.add right.length
  let low := left.last.lower + right.length.minimumLength
  let high := left.last.upper + right.length.upper.length maxSourceLength
  let extended : Interval := ⟨low, high⟩
  if length.upper.length maxSourceLength > maxSourceLength then none
  else if left.length.upper.length maxSourceLength = 0 then some ⟨length, right.first, right.last⟩
  else if high > maxValue then none
  else if left.length.minimumLength = 0 then some ⟨length, left.first.join right.first, extended.join right.last⟩
  else some ⟨length, left.first, extended⟩

def TextValue.concatenate (a b : TextValue) : Option TextValue :=
  if a.bounds.canConcatenate b.bounds && decide ((a.bytes ++ b.bytes).length ≤ maxSourceLength)
  then some ⟨a.bytes ++ b.bytes, a.bounds.concatenate b.bounds⟩ else none

theorem TextEstimate.concatenate_sound {a b c : TextEstimate} {l r : TextValue} {input : Source}
    (left : a.Fits input l) (right : b.Fits input r) (cap : input.length ≤ maxSourceLength)
    (accepted : a.concatenate b = some c) :
    ∃ v, l.concatenate r = some v ∧ c.Fits input v := by
  have len := LengthSummary.add_contains left.2.1 right.2.1
  have limits := length_limits len cap
  have lhs := length_limits left.2.1 cap
  have rhs := length_limits right.2.1 cap
  have ordered := left.2.2.2
  have ext : (Interval.mk (a.last.lower + b.length.minimumLength)
      (a.last.upper + b.length.upper.length maxSourceLength)).Contains (l.bounds.last + r.bounds.length) := by
    rw [← right.1.length]
    simp only [Interval.Contains] at *; omega
  have result (ok : l.bounds.canConcatenate r.bounds = true)
      (size : (a.length.add b.length).upper.length maxSourceLength ≤ maxSourceLength) :
      let v : TextValue := ⟨l.bytes ++ r.bytes, l.bounds.concatenate r.bounds⟩
      l.concatenate r = some v ∧ v.Valid := by
    have bound := Nat.le_trans limits.2 size
    refine ⟨by simp [TextValue.concatenate, ok, bound], ?_, ?_, ?_⟩
    · intro x h
      exact (List.mem_append.mp h).elim (left.1.printable x) (right.1.printable x)
    · simp [Bounds.concatenate_length, left.1.length, right.1.length]
    · exact Bounds.concatenate_valid _ _ left.1.bounds right.1.bounds ok
  unfold concatenate at accepted
  dsimp only at accepted
  split at accepted
  · contradiction
  · rename_i size
    split at accepted
    · rename_i zero
      have null := (Bounds.null_iff_length_zero _).mpr (by rw [← left.1.length]; omega)
      have ok : l.bounds.canConcatenate r.bounds = true := by simp [Bounds.canConcatenate, null]
      cases accepted
      obtain ⟨run, valid⟩ := result ok (Nat.le_of_not_gt size)
      exact ⟨_, run, valid, by simpa using len,
        by simpa only [Bounds.concatenate_null_left _ _ null] using right.2.2.1,
        by simpa only [Bounds.concatenate_null_left _ _ null] using right.2.2.2⟩
    · split at accepted
      · contradiction
      · rename_i safe
        have ok : l.bounds.canConcatenate r.bounds = true := by
          unfold Bounds.canConcatenate
          have bound : l.bounds.last + (r.bounds.length : Int) ≤ a.last.upper + b.length.upper.length maxSourceLength := ext.2
          have limit : l.bounds.last + (r.bounds.length : Int) ≤ maxValue := by omega
          simp [limit]
        obtain ⟨run, valid⟩ := result ok (Nat.le_of_not_gt size)
        split at accepted
        · cases accepted
          refine ⟨_, run, valid, by simpa using len, ?_, ?_⟩
          · by_cases null : l.bounds.isNull = true
            · simpa only [Bounds.concatenate_null_left _ _ null] using Interval.join_right (left := a.first) right.2.2.1
            · simpa only [Bounds.concatenate, null, Bool.false_eq_true, ↓reduceIte] using Interval.join_left (right := b.first) left.2.2.1
          · by_cases null : l.bounds.isNull = true
            · simpa only [Bounds.concatenate_null_left _ _ null] using Interval.join_right (left := (⟨_, _⟩ : Interval)) right.2.2.2
            · simpa only [Bounds.concatenate, null, Bool.false_eq_true, ↓reduceIte] using Interval.join_left (right := b.last) ext
        · rename_i positive
          cases accepted
          have null : l.bounds.isNull ≠ true := by
            intro h
            have zero := (Bounds.null_iff_length_zero _).mp h
            rw [← left.1.length] at zero
            omega
          exact ⟨_, run, valid, by simpa using len,
            by simpa only [Bounds.concatenate, null, Bool.false_eq_true, ↓reduceIte] using left.2.2.1,
            by simpa only [Bounds.concatenate, null, Bool.false_eq_true, ↓reduceIte] using ext⟩

/-- Leaves are resolved operands of the original initializer. Character
literals and references use their one-byte object and the indexed form reads
the selected byte. Grouping determines the binary concatenation tree. -/
inductive TextTerm
  | literal (bytes : Source)
  | reference (index : Nat)
  | argument
  | image (term : IntegerOperand)
  | slice (target : Nat) (lower upper : IntegerOperand)
  | characterAt (target : Nat) (index : IntegerOperand)
  | concatenate (left right : TextTerm)

def TextTerm.integerOperands : TextTerm → List IntegerOperand
  | .literal _ | .reference _ | .argument => []
  | .image value | .characterAt _ value => [value]
  | .slice _ lower upper => [lower, upper]
  | .concatenate left right => left.integerOperands ++ right.integerOperands

def TextTerm.calls (term : TextTerm) : List Key :=
  term.integerOperands.flatMap IntegerOperand.calls

/-- Named_Seen in the String scanner, and Nonliteral_Seen in Character_At,
come from the original operands, including an Image or fixed subscript. -/
def TextTerm.nonliteral : TextTerm → Bool
  | .literal _ => false
  | .concatenate left right => left.nonliteral || right.nonliteral
  | _ => true

/-- The argument-library initializer is a header production. Subsequent
source operands read that value through its declared name. -/
def TextTerm.usesArgument : TextTerm → Bool
  | .argument => true
  | .concatenate l r => l.usesArgument || r.usesArgument
  | _ => false

def TextTerm.check (names : TextNames) (caller : Caller) (checker : Checker) (flow : Predicate.Flow) :
    TextTerm → Option TextEstimate
  | .literal bytes =>
      if bytes.all Output.printable && decide (bytes.length ≤ maxSourceLength) then some (.fixed (.canonical bytes.length)) else none
  | .reference i => (names i).map fun cell => cell.domain.estimate
  | .argument => if caller.hasArguments then some .dynamic else none
  | .image term => do
      let bounds ← captureInteger checker flow .full term
      let lengths := Image.lengthBounds bounds
      some ⟨.ofImage bounds, .singleton 1, ⟨lengths.1, lengths.2⟩⟩
  | .slice target lower upper => do
      let base ← names.fixed target
      let a ← captureInteger checker flow .full lower
      let b ← captureInteger checker flow .full upper
      if StringIndexing.sliceCheck base.first base.length a b
      then some ⟨⟨StringIndexing.sliceMinimum a b, StringIndexing.sliceMaximum a b, 0, false⟩, a, b⟩ else none
  | .characterAt target index => do
      let base ← names.fixed target
      let indices ← captureInteger checker flow .full index
      if StringIndexing.indexCheck base.first base.length indices then some (.fixed (.canonical 1)) else none
  | .concatenate left right => do
      let a ← left.check names caller checker flow
      let b ← right.check names caller checker flow
      a.concatenate b

def TextTerm.evaluate (store : TextStore) (evaluator : Evaluator) (state : State) : TextTerm → Option TextValue
  | .literal bytes => some (.canonical bytes)
  | .reference i => some (store i)
  | .argument => some (.canonical state.input)
  | .image term => (term.evaluate evaluator state).map fun value => .canonical (Image.bytes value)
  | .slice target lower upper => do
      let a ← lower.evaluate evaluator state
      let b ← upper.evaluate evaluator state
      let base := store target
      if StringIndexing.sliceValid base.bounds.first base.bytes.length a b
      then some ⟨StringIndexing.slice base.bytes base.bounds.first a b, ⟨a, b⟩⟩ else none
  | .characterAt target index => do
      let i ← index.evaluate evaluator state
      let base := store target
      if StringIndexing.indexValid base.bounds.first base.bytes.length i
      then some (.canonical [StringIndexing.read base.bytes base.bounds.first i]) else none
  | .concatenate left right => do
      let a ← left.evaluate store evaluator state
      let b ← right.evaluate store evaluator state
      a.concatenate b

private theorem within_full {cell : Interval} {value : Int} (bounded : ArrayBindings.InitializerCells.WithinComponent cell .full)
    (contained : cell.Contains value) : InRange value :=
  ⟨Int.le_trans bounded.2.1 contained.1, Int.le_trans contained.2 bounded.2.2⟩

private theorem slice_valid_bounds {base : Bounds} {a b : Int} (original : base.Valid)
    (inside : StringIndexing.sliceValid base.first base.length a b) (lo : InRange a) (hi : InRange b) :
    (Bounds.mk a b).Valid := by
  refine ⟨lo, hi, ?_⟩
  rcases inside with null | nonnull
  · exact Or.inl null
  · obtain null | positive := original.2.2
    · have empty : base.length = 0 := (Bounds.null_iff_length_zero _).mp (decide_eq_true null)
      simp only [empty, Int.ofNat_zero, Int.add_zero] at nonnull
      exact Or.inl (show b < a by omega)
    · exact Or.inr (Int.le_trans positive nonnull.1)

theorem TextTerm.sound_of_argument {names : TextNames} {store : TextStore} {caller : Caller} {checker : Checker}
    {evaluator : Evaluator} {flow : Predicate.Flow} {state : State}
    (calls : Agrees caller.Allows checker evaluator) (allowed : caller.Allows flow state)
    (strings : names.Fits state.input store) (cap : state.input.length ≤ maxSourceLength)
    (term : TextTerm) (input : term.usesArgument = true → Bindings.Printable state.input) {e : TextEstimate}
    (checked : term.check names caller checker flow = some e) :
    ∃ v, term.evaluate store evaluator state = some v ∧ e.Fits state.input v := by
  induction term generalizing e with
  | literal bytes =>
    simp only [check] at checked
    split at checked
    · rename_i accepted
      cases checked
      obtain ⟨printable, size⟩ := Bool.and_eq_true_iff.mp accepted
      exact ⟨_, rfl, TextDomain.estimate_fits (domain := .fixed _) ⟨canonical_valid _ (List.all_eq_true.mp printable)
        (of_decide_eq_true size), rfl⟩⟩
    · contradiction
  | reference i =>
    obtain ⟨cell, found, rfl⟩ := Option.map_eq_some_iff.mp checked
    exact ⟨_, rfl, cell.domain.estimate_fits (strings _ _ found)⟩
  | argument =>
    simp only [check] at checked
    split at checked
    · cases checked; exact ⟨_, rfl, TextDomain.estimate_fits (domain := .argument) ⟨canonical_valid _ (input rfl) cap, rfl⟩⟩
    · contradiction
  | image term =>
    obtain ⟨cell, found, result⟩ := Option.bind_eq_some_iff.mp checked
    cases result
    obtain ⟨bounded, value, run, inside⟩ := captureInteger_sound calls allowed found
    have size := (Image.length_bounded value (within_full bounded inside)).2
    have lohi := Image.length_interval cell value inside
    refine ⟨_, by simp [evaluate, run], canonical_valid _ (image_printable _) (Nat.le_trans size (by decide)), ?_,
      (Interval.singleton_contains ..).mpr rfl, ?_⟩
    · exact LengthSummary.image_contains cell value inside _
    · exact ⟨Int.ofNat_le.mpr lohi.1, Int.ofNat_le.mpr lohi.2⟩
  | slice target lower upper =>
    obtain ⟨base, found, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨a, lo, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨b, hi, selected⟩ := Option.bind_eq_some_iff.mp tail
    split at selected
    · rename_i guard
      cases selected
      obtain ⟨original, eq⟩ := strings.fixed found
      obtain ⟨ab, x, rx, ax⟩ := captureInteger_sound calls allowed lo
      obtain ⟨bb, y, ry, by'⟩ := captureInteger_sound calls allowed hi
      have valid := StringIndexing.sliceCheck_sound guard ax by'
      have safe : StringIndexing.sliceValid (store target).bounds.first (store target).bytes.length x y := by
        rwa [original.length, eq]
      have len := StringIndexing.slice_length (store target).bytes safe
      have interval := StringIndexing.sliceLength_bounds ax by'
      refine ⟨⟨StringIndexing.slice (store target).bytes (store target).bounds.first x y, ⟨x, y⟩⟩, by simp [evaluate, rx, ry, safe], ⟨fun _ h => original.printable _ (StringIndexing.slice_member h),
        len, slice_valid_bounds (eq ▸ original.bounds) valid (within_full ab ax) (within_full bb by')⟩, ?_, ax, by'⟩
      simpa [LengthSummary.Contains, LengthSummary.lower, LengthSummary.upper, Bindings.Summary.length, len] using interval
    · contradiction
  | characterAt target index =>
    obtain ⟨base, found, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨indices, checkedIndex, selected⟩ := Option.bind_eq_some_iff.mp tail
    split at selected
    · rename_i guard
      cases selected
      obtain ⟨original, eq⟩ := strings.fixed found
      obtain ⟨_, i, run, inside⟩ := captureInteger_sound calls allowed checkedIndex
      have safe : StringIndexing.indexValid (store target).bounds.first (store target).bytes.length i := by
        rw [original.length, eq]; exact StringIndexing.indexCheck_sound guard inside
      have printable := StringIndexing.read_printable original.printable (base := (store target).bounds.first) (index := i)
      exact ⟨.canonical [StringIndexing.read (store target).bytes (store target).bounds.first i], by simp [evaluate, run, safe], TextDomain.estimate_fits (domain := .fixed (.canonical 1))
        ⟨canonical_valid _ (by simpa [Bindings.Printable] using printable) (show 1 ≤ maxSourceLength by decide), rfl⟩⟩
    · contradiction
  | concatenate left right ihl ihr =>
    obtain ⟨a, ca, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, cb, combined⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨l, rl, fl⟩ := ihl (fun used => input (by simp [usesArgument, used])) ca
    obtain ⟨r, rr, fr⟩ := ihr (fun used => input (by simp [usesArgument, used])) cb
    obtain ⟨v, run, fits⟩ := TextEstimate.concatenate_sound fl fr cap combined
    exact ⟨v, by simp [evaluate, rl, rr, run], fits⟩

theorem TextTerm.sound {names : TextNames} {store : TextStore} {caller : Caller} {checker : Checker}
    {evaluator : Evaluator} {flow : Predicate.Flow} {state : State}
    (calls : Agrees caller.Allows checker evaluator) (allowed : caller.Allows flow state)
    (strings : names.Fits state.input store) (input : Bindings.Printable state.input)
    (cap : state.input.length ≤ maxSourceLength) (term : TextTerm) {e : TextEstimate}
    (checked : term.check names caller checker flow = some e) :
    ∃ v, term.evaluate store evaluator state = some v ∧ e.Fits state.input v :=
  term.sound_of_argument calls allowed strings cap (fun _ => input) checked

/-- Original fixed bounds accompany the reached byte store, including null
String slices. Dynamic objects cannot be indexed and have the input length. -/
def TextNames.byteStore (names : TextNames) (values : Bindings.Values) : TextStore := fun i =>
  ⟨values i, (names.fixed i).getD (.canonical (values i).length)⟩

structure TextNames.Describes (names : TextNames) (shape : Bindings.Shape) : Prop where
  shape_eq : names.shape = shape
  fixed : ∀ i b, names.fixed i = some b → b.Valid

theorem TextNames.Describes.fits {names : TextNames} {shape : Bindings.Shape}
    (describes : names.Describes shape) {input : Source} {values : Bindings.Values}
    (fitting : Bindings.Fits shape input values) (cap : input.length ≤ maxSourceLength) :
    names.Fits input (names.byteStore values) := by
  intro i cell found
  have entry := fitting i ⟨cell.domain.lengthBound, cell.mutable⟩
    (by rw [← describes.shape_eq]; simp only [TextNames.shape, found, Option.map_some])
  cases domain : cell.domain with
  | fixed b =>
    have fixed : names.fixed i = some b := by simp [TextNames.fixed, found, domain]
    have len : (values i).length = b.length := by simpa only [domain, TextDomain.lengthBound, Bindings.Bound.length] using entry.1
    simpa only [TextValue.Fits, byteStore, fixed, Option.getD_some, domain] using
      (show (TextValue.mk (values i) b).Valid ∧ b = b from ⟨⟨entry.2, len, describes.fixed i b fixed⟩, rfl⟩)
  | argument =>
    have len : (values i).length = input.length := by simpa only [domain, TextDomain.lengthBound, Bindings.Bound.length] using entry.1
    have missing : names.fixed i = none := by simp [TextNames.fixed, found, domain]
    simpa only [TextValue.Fits, byteStore, missing, Option.getD_none, domain, TextValue.canonical] using
      And.intro (canonical_valid _ entry.2 (len ▸ cap)) len

def TextNames.ofBindings (source : Bindings.BindingEnvironment) : TextNames := fun i =>
  (source.get i).map fun cell => ⟨if cell.dynamic then .argument else .fixed (BindingInfo.objectBounds cell), cell.mutable⟩

theorem TextNames.ofBindings_describes {source : Bindings.BindingEnvironment} (valid : NamesBoundsValid source) :
    (ofBindings source).Describes source.shape := by
  constructor
  · funext i
    cases found : source.get i with
    | none => simp [ofBindings, shape, Bindings.BindingEnvironment.shape, found]
    | some cell =>
      cases mode : cell.dynamic with
      | true => simp [ofBindings, shape, Bindings.BindingEnvironment.shape, found, mode, Bindings.BindingInfo.cell,
          Bindings.BindingInfo.bound, TextDomain.lengthBound]
      | false => simp [ofBindings, shape, Bindings.BindingEnvironment.shape, found, mode, Bindings.BindingInfo.cell,
          Bindings.BindingInfo.bound, TextDomain.lengthBound, BindingInfo.boundsValid_length (valid i cell found) mode]
  · intro i b chosen
    cases found : source.get i with
    | none => simp [ofBindings, fixed, found] at chosen
    | some cell =>
      cases mode : cell.dynamic with
      | true => simp [ofBindings, fixed, found, mode] at chosen
      | false =>
        simp [TextNames.fixed, ofBindings, found, mode] at chosen
        exact chosen ▸ BindingInfo.boundsValid_valid (valid i cell found) mode

theorem TextTerm.byteStore_sound {names : TextNames} {caller : Caller} {checker : Checker}
    {evaluator : Evaluator} {flow : Predicate.Flow} {state : State} (describes : names.Describes caller.shape)
    (calls : Agrees caller.Allows checker evaluator) (allowed : caller.Allows flow state)
    (bounded : flow.path.Bounded) (term : TextTerm) (written : term.usesArgument = false) {e : TextEstimate}
    (checked : term.check names caller checker flow = some e) :
    ∃ value, term.evaluate (names.byteStore state.values) evaluator state = some value ∧ e.Fits state.input value := by
  obtain ⟨_, within, _⟩ := allowed.2.2
  have cap := PathFacts.Context.input_bound bounded within
  exact term.sound_of_argument calls allowed (describes.fits allowed.2.1 cap) cap (by simp [written]) checked

/-- String comparisons use the affine length summary at the reached path. Its
dynamic occurrences each contribute the actual input length. An empty Image
domain is retained so its static siblings are still charged by the scanner. -/
def TextTerm.inferLength (names : TextNames) (caller : Caller) (checker : Checker) (flow : Predicate.Flow) :
    TextTerm → Option LengthSummary
  | .concatenate left right => do
    let a ← left.inferLength names caller checker flow
    let b ← right.inferLength names caller checker flow
    some (a.add b)
  | .image operand => (operand.infer checker flow).map LengthSummary.ofImage
  | atom => (atom.check names caller checker flow).map TextEstimate.length

def TextTerm.evaluateBytes (store : TextStore) (evaluator : Evaluator) (state : State) : TextTerm → Option Source
  | .concatenate left right => do
    let a ← left.evaluateBytes store evaluator state
    let b ← right.evaluateBytes store evaluator state
    some (a ++ b)
  | atom => (atom.evaluate store evaluator state).map TextValue.bytes

theorem TextTerm.length_sound {names : TextNames} {caller : Caller} {checker : Checker}
    {evaluator : Evaluator} {flow : Predicate.Flow} {state : State} (describes : names.Describes caller.shape)
    (calls : Agrees caller.Allows checker evaluator) (allowed : caller.Allows flow state)
    (bounded : flow.path.Bounded) (term : TextTerm) {summary : LengthSummary}
    (written : term.usesArgument = false) (checked : term.inferLength names caller checker flow = some summary) :
    ∃ bytes, term.evaluateBytes (names.byteStore state.values) evaluator state = some bytes ∧
      Bindings.Printable bytes ∧ summary.Contains state.input.length bytes.length := by
  have atom (t : TextTerm) {s : LengthSummary} (ordinary : t.usesArgument = false)
      (inferred : (t.check names caller checker flow).map TextEstimate.length = some s) :
      ∃ bytes, (t.evaluate (names.byteStore state.values) evaluator state).map TextValue.bytes = some bytes ∧
        Bindings.Printable bytes ∧ s.Contains state.input.length bytes.length := by
    obtain ⟨estimate, found, rfl⟩ := Option.map_eq_some_iff.mp inferred
    obtain ⟨value, reached, fit⟩ := t.byteStore_sound describes calls allowed bounded ordinary found
    exact ⟨value.bytes, by rw [reached]; rfl, fit.1.printable, fit.2.1⟩
  induction term generalizing summary with
  | literal | reference | argument | slice | characterAt => exact atom _ written checked
  | image operand =>
    obtain ⟨interval, found, rfl⟩ := Option.map_eq_some_iff.mp checked
    obtain ⟨i, reached, member⟩ := operand.sound calls allowed found
    exact ⟨Image.bytes i, by simp [evaluateBytes, evaluate, reached, TextValue.canonical],
      image_printable _, LengthSummary.image_contains interval i member _⟩
  | concatenate left right ihl ihr =>
    obtain ⟨a, lhs, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, rhs, done⟩ := Option.bind_eq_some_iff.mp tail
    cases done
    obtain ⟨l, r⟩ := Bool.or_eq_false_iff.mp written
    obtain ⟨x, runX, printX, lenX⟩ := ihl l lhs
    obtain ⟨y, runY, printY, lenY⟩ := ihr r rhs
    exact ⟨x ++ y, by simp [evaluateBytes, runX, runY], fun byte h => (List.mem_append.mp h).elim (printX byte) (printY byte),
      by simpa only [List.length_append] using LengthSummary.add_contains lenX lenY⟩

end Silver.ScalarFunctions.Initializers
