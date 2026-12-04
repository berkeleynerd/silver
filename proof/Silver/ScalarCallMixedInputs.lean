module

public import Silver.ScalarCallMixedComponents

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open PackageBindings
open ScalarExpression (ArrayReadMode)

def integerFormal (f : FunctionBindings.Formal) : Prop := f.typeId = 0 ∧ f.kind = .integer

instance (f : FunctionBindings.Formal) : Decidable (integerFormal f) := by unfold integerFormal; infer_instance

def integerInputs {text : Source} (g : Grammar text IntegerOperand) (other : InputGrammar text ReadExpression) :
    InputGrammar text ReadExpression where
  read := fun f p => if integerFormal f then (g.read p).map (Parsed.input ExpressionActual.integer) else other.read f p
  At := fun f p v => if integerFormal f then ∃ r, g.At p r ∧ r.input ExpressionActual.integer = v else other.At f p v
  recognizes := by
    intro f p v bounded
    by_cases which : integerFormal f
    · simp only [which, ↓reduceIte, Option.map_eq_some_iff, g.recognizes bounded]
    · simpa only [which, ↓reduceIte] using other.recognizes f p v bounded
  bounds := by
    intro f p v bounded source
    split at source
    · obtain ⟨r, parsed, rfl⟩ := source
      exact g.bounds bounded parsed
    · exact other.bounds bounded source

theorem integerInputs_original {file : OriginalFile} {caller g other}
    (first : g.Original caller ExpressionActual.integer) (others : InputsOriginal file caller other) :
    InputsOriginal file caller (integerInputs g other) := by
  intro f p v started bounded source
  change (if integerFormal f then _ else _) at source
  split at source
  · obtain ⟨r, parsed, rfl⟩ := source
    exact first started bounded parsed
  · exact others started bounded source

theorem integerInputs_include {text : Source} {a b : Grammar text IntegerOperand} {x y lower}
    (ints : a.IncludesFrom b lower) (other : InputsIncludeFrom x y lower) :
    InputsIncludeFrom (integerInputs a x) (integerInputs b y) lower := by
  intro f p v first bound source
  by_cases which : integerFormal f
  · simp only [integerInputs, which, ↓reduceIte] at source ⊢
    obtain ⟨r, parsed, rfl⟩ := source
    exact ⟨r, ints first bound parsed, rfl⟩
  · simp only [integerInputs, which, ↓reduceIte] at source ⊢
    exact other first bound source

structure Readers (text : Source) where
  input : ArrayReadMode → InputGrammar text ReadExpression
  integer : ArrayReadMode → Grammar text IntegerOperand

def emptyGrammar (text : Source) : Grammar text α where
  read := fun _ => none
  At := fun _ _ => False
  recognizes := by simp
  bounds := by simp

def emptyReaders (text : Source) : Readers text := ⟨fun _ => noInputs text, fun _ => emptyGrammar text⟩

def integerLevel (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan)
    (names : ScalarExpression.Environment) (previous : Readers file.prefixBytes) (mode : ArrayReadMode) :
    Grammar file.prefixBytes IntegerOperand :=
  let contextMask : NameSpan := ⟨ctx.maskFirst, ctx.maskAfter⟩
  let plain := unmasked contextMask (objects file.prefixBytes names ctx.arrayTable mask)
  let indexed := elements names ctx.arrayTable mask contextMask mode plain (previous.integer .noElements)
  let selectCall := integerCallGuard file ctx catalog mask names
  let atom := primaries file ctx catalog mask selectCall (previous.input mode) .integer indexed
  integers (groups atom (previous.integer mode) (IntegerOperand.unary .grouped)) true

def readerLevel (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan)
    (names : ScalarExpression.Environment) (base : ArrayReadMode → InputGrammar file.prefixBytes ReadExpression)
    (previous : Readers file.prefixBytes) : Readers file.prefixBytes :=
  let eligible := integerLevel file ctx catalog mask names previous
  ⟨fun mode => integerInputs (eligible mode) (nestedStep file ctx catalog mask (base mode) (previous.input mode)), eligible⟩

def depth (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan)
    (names : ScalarExpression.Environment) (base : ArrayReadMode → InputGrammar file.prefixBytes ReadExpression) : Nat → Readers file.prefixBytes
  | 0 => emptyReaders file.prefixBytes
  | n + 1 => readerLevel file ctx catalog mask names base (depth file ctx catalog mask names base n)

def Readers.Original {file : OriginalFile} (r : Readers file.prefixBytes) (caller : Caller) : Prop :=
  (∀ mode, InputsOriginal file caller (r.input mode)) ∧ ∀ mode, (r.integer mode).Original caller ExpressionActual.integer

def Readers.IncludesFrom {text : Source} (old new : Readers text) (lower : Nat) : Prop :=
  (∀ mode, InputsIncludeFrom (old.input mode) (new.input mode) lower) ∧ ∀ mode, (old.integer mode).IncludesFrom (new.integer mode) lower

theorem integerLevel_original {file : OriginalFile} {caller ctx catalog mask names previous mode}
    (valid : file.Valid) (children : previous.Original caller) :
    (integerLevel file ctx catalog mask names previous mode).Original caller ExpressionActual.integer := by
  apply integers_original
  apply groups_original
  · intro p v started bounded original
    exact primaries_original (kind := .integer) valid
      (elements_original (unmasked_original objects_original) (children.2 .noElements)) (children.1 mode) started bounded original
  · exact children.2 mode
  · exact fun _ _ => trivial
  · exact fun _ _ h => h

theorem nestedStep_original {file : OriginalFile} {caller ctx catalog mask base previous} (valid : file.Valid)
    (leaves : InputsOriginal file caller base) (children : InputsOriginal file caller previous) :
    InputsOriginal file caller (nestedStep file ctx catalog mask base previous) := by
  intro f p v started bounded source
  cases source with
  | leaf _ found => exact leaves started bounded found
  | call _ original =>
    exact original.materialize_in_unit started bounded valid
      (fun _ _ _ later limit arg => children (Nat.le_trans started (Nat.le_of_lt later)) limit arg)

theorem depth_original {file : OriginalFile} {caller ctx catalog mask names base} (valid : file.Valid)
    (leaves : ∀ mode, InputsOriginal file caller (base mode)) (n : Nat) :
    (depth file ctx catalog mask names base n).Original caller := by
  induction n with
  | zero =>
    constructor
    · intro mode f p v start bound source; contradiction
    · intro mode p v start bound source; contradiction
  | succ n ih =>
    refine ⟨?_, fun _ => integerLevel_original valid ih⟩
    intro mode
    exact integerInputs_original (integerLevel_original valid ih) (nestedStep_original valid (leaves mode) (ih.1 mode))

theorem integerLevel_include {file : OriginalFile} {ctx catalog mask names a b mode lower}
    (child : a.IncludesFrom b (lower + 1)) :
    (integerLevel file ctx catalog mask names a mode).IncludesFrom (integerLevel file ctx catalog mask names b mode) lower := by
  apply integers_include
  intro p v start bound original
  apply groups_include (group := IntegerOperand.unary .grouped) _ (child.2 mode) start bound original
  intro q r first bounded source
  exact primaries_include (kind := .integer) (child.1 mode) (elements_include (child.2 .noElements)) first bounded source

theorem readerLevel_include {file : OriginalFile} {ctx catalog mask names base a b lower}
    (child : a.IncludesFrom b (lower + 1)) :
    (readerLevel file ctx catalog mask names base a).IncludesFrom (readerLevel file ctx catalog mask names base b) lower := by
  refine ⟨?_, fun _ => integerLevel_include child⟩
  intro mode
  exact integerInputs_include (integerLevel_include child) (nestedStep_includes (child.1 mode))

/-- Every finite original derivation fits the source cursor budget, across
groups, component subscripts, nested calls and their typed argument lists. -/
theorem depth_complete {file : OriginalFile} {ctx catalog mask names base} (fuel n lower : Nat)
    (enough : file.prefixBytes.length + 1 - lower < fuel) :
    (depth file ctx catalog mask names base n).IncludesFrom (depth file ctx catalog mask names base fuel) lower := by
  induction fuel generalizing lower n with
  | zero => omega
  | succ fuel ih =>
    by_cases last : file.prefixBytes.length + 1 ≤ lower
    · constructor
      · intro mode f p v first bounded source
        have range := ((depth file ctx catalog mask names base n).input mode).bounds bounded source
        omega
      · intro mode p v first bounded source
        have range := ((depth file ctx catalog mask names base n).integer mode).bounds bounded source
        omega
    · cases n with
      | zero =>
        constructor
        · intro mode f p v start bound source; contradiction
        · intro mode p v start bound source; contradiction
      | succ n => exact readerLevel_include (ih n (lower + 1) (by omega))

def sourceReaders (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan)
    (names : ScalarExpression.Environment) (base : ArrayReadMode → InputGrammar file.prefixBytes ReadExpression) : Readers file.prefixBytes :=
  depth file ctx catalog mask names base (file.prefixBytes.length + 2)

theorem sourceInteger_iff {file : OriginalFile} {ctx catalog mask names base mode p v} (bounded : p ≤ file.prefixBytes.length + 1) :
    ((sourceReaders file ctx catalog mask names base).integer mode).read p = some v ↔
      ∃ n, ((depth file ctx catalog mask names base n).integer mode).At p v := by
  rw [((sourceReaders file ctx catalog mask names base).integer mode).recognizes bounded]
  exact ⟨fun original => ⟨_, original⟩, fun ⟨n, original⟩ =>
    (depth_complete (file := file) _ n p (by omega)).2 mode (Nat.le_refl _) bounded original⟩

theorem sourceInput_iff {file : OriginalFile} {ctx catalog mask names base mode f p v} (bounded : p ≤ file.prefixBytes.length + 1) :
    ((sourceReaders file ctx catalog mask names base).input mode).read f p = some v ↔
      ∃ n, ((depth file ctx catalog mask names base n).input mode).At f p v := by
  rw [((sourceReaders file ctx catalog mask names base).input mode).recognizes _ _ _ bounded]
  exact ⟨fun original => ⟨_, original⟩, fun ⟨n, original⟩ =>
    (depth_complete (file := file) _ n p (by omega)).1 mode (Nat.le_refl _) bounded original⟩

theorem inherited_source_original {file : OriginalFile} {ctx catalog mask facts}
    (valid : file.Valid) (tv : Compose.Expressions.ValidText file.prefixBytes)
    (nv : Compose.Expressions.ValidNames file.prefixBytes ctx.names) (normal : Compose.NamesNormal ctx.names)
    (base : Predicate.ScalarMetadata.ContextReady ctx.scalarNames ctx.declarationCount ctx.elaborating)
    (arrays : ctx.ArraysReady file.prefixBytes) (compatible : Predicate.ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (path : facts.path.Bounded) :
    (sourceReaders file ctx catalog mask (ctx.readingNames facts) (fun _ => inheritedGrammar file.prefixBytes ctx facts tv nv)).Original (callerAt ctx) :=
  depth_original valid (fun _ {_ _ _} _ _ leaf => InheritedAt.facts leaf normal nv base arrays compatible path) _

end Silver.ScalarFunctions.Occurrence.Mixed
