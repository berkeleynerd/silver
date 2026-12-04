module

public import Silver.ScalarCallInheritedInputs
public import Silver.ScalarCallSummaryExecution

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open PackageBindings

def scalarHead (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (formal : FunctionBindings.Formal) (p : Nat) : Bool :=
  decide (formal.typeId = 0) && (Visibility.readHead file.text ctx catalog mask p).isSome

def ScalarHeadAt (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (formal : FunctionBindings.Formal) (p : Nat) : Prop :=
  formal.typeId = 0 ∧ ∃ callee after, Visibility.HeadAt file.text ctx catalog mask p callee after

theorem scalarHead_iff {file ctx catalog mask formal p} (bound : p ≤ file.prefixBytes.length + 1) :
    scalarHead file ctx catalog mask formal p = true ↔ ScalarHeadAt file ctx catalog mask formal p := by
  simp only [scalarHead, ScalarHeadAt, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨scalar, found⟩
    obtain ⟨⟨callee, after⟩, selected⟩ := Option.isSome_iff_exists.mp found
    exact ⟨scalar, callee, after, (Visibility.readHead_iff bound).mp selected⟩
  · rintro ⟨scalar, callee, after, written⟩
    exact ⟨scalar, Option.isSome_iff_exists.mpr ⟨_, (Visibility.readHead_iff bound).mpr written⟩⟩

def WrittenCall.asInput (call : WrittenCall ReadExpression) (file : OriginalFile) (p : Nat)
    (kind : FunctionBindings.ScalarKind) : ParsedInput ReadExpression :=
  ⟨call.args.after, call.materialize file p kind⟩

/-- A call at the current primary is selected by its visible declaration.
Parsing its actuals uses the same caller environment. A wrong result type
or an invalid actual cannot send a visible call back to the leaf reader. -/
inductive NestedInputAt (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (base child : InputGrammar file.prefixBytes ReadExpression)
    (formal : FunctionBindings.Formal) (p : Nat) : ParsedInput ReadExpression → Prop
  | leaf {input} : ¬ ScalarHeadAt file ctx catalog mask formal p → base.At formal p input →
      NestedInputAt file ctx catalog mask base child formal p input
  | call {original} : formal.typeId = 0 → WrittenCallAt file.text ctx catalog mask child p formal.kind original →
      NestedInputAt file ctx catalog mask base child formal p (original.asInput file p formal.kind)

def readNestedStep (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan)
    (base child : InputGrammar file.prefixBytes ReadExpression) (formal : FunctionBindings.Formal) (p : Nat) :
    Option (ParsedInput ReadExpression) :=
  if scalarHead file ctx catalog mask formal p then
    (readWrittenCall file.text ctx catalog mask child.read p formal.kind).map (fun call => call.asInput file p formal.kind)
  else base.read formal p

theorem readNestedStep_iff {file ctx catalog mask base child formal p input} (bounded : p ≤ file.prefixBytes.length + 1) :
    readNestedStep file ctx catalog mask base child formal p = some input ↔
      NestedInputAt file ctx catalog mask base child formal p input := by
  constructor
  · intro parsed
    unfold readNestedStep at parsed
    split at parsed
    · rename_i visible
      obtain ⟨call, found, rfl⟩ := Option.map_eq_some_iff.mp parsed
      exact .call ((scalarHead_iff bounded).mp visible).1 ((readWrittenCall_iff bounded).mp found)
    · rename_i hiddenName
      exact .leaf (fun head => hiddenName ((scalarHead_iff bounded).mpr head)) ((base.recognizes _ _ _ bounded).mp parsed)
  · intro source
    cases source with
    | leaf absent payload =>
      exact (ite_eq_right (fun present => absent ((scalarHead_iff bounded).mp present))).trans
        ((base.recognizes _ _ _ bounded).mpr payload)
    | call scalar source =>
      have visible := (scalarHead_iff bounded).mpr ⟨scalar, _, _, source.header.head⟩
      simp only [readNestedStep, visible, ↓reduceIte, (readWrittenCall_iff bounded).mpr source, Option.map_some]

def noInputs (text : Source) : InputGrammar text ReadExpression where
  read := fun _ _ => none
  At := fun _ _ _ => False
  recognizes := by simp
  bounds := by simp

def nestedStep (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan)
    (base child : InputGrammar file.prefixBytes ReadExpression) : InputGrammar file.prefixBytes ReadExpression where
  read := readNestedStep file ctx catalog mask base child
  At := NestedInputAt file ctx catalog mask base child
  recognizes := fun _ _ _ bounded => readNestedStep_iff bounded
  bounds := by
    intro formal p input bound source
    cases source with
    | leaf _ payload => exact base.bounds bound payload
    | call _ call => exact call.bounds bound

def nestedDepth (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan)
    (base : InputGrammar file.prefixBytes ReadExpression) : Nat → InputGrammar file.prefixBytes ReadExpression
  | 0 => noInputs file.prefixBytes
  | depth + 1 => nestedStep file ctx catalog mask base (nestedDepth file ctx catalog mask base depth)

/-- Finite source derivations of nested call primaries at any depth fit the
canonical cursor fuel, including the last byte of a packed original unit. -/
theorem nestedDepth_complete {file ctx catalog mask base} (fuel : Nat) :
    ∀ {depth formal p input}, p ≤ file.prefixBytes.length + 1 → file.prefixBytes.length + 1 - p < fuel →
      (nestedDepth file ctx catalog mask base depth).At formal p input →
      (nestedDepth file ctx catalog mask base fuel).At formal p input := by
  induction fuel with
  | zero => intros; omega
  | succ fuel ih =>
    intro depth formal p input bounded enough source
    cases depth with
    | zero => contradiction
    | succ depth =>
      cases source with
      | leaf absent payload => exact .leaf absent payload
      | call scalar original =>
        apply NestedInputAt.call scalar
        apply original.with_payloads
        intro arg member
        have span := original.payload_range bounded member
        apply ih (depth := depth) _ _ (original.payloads arg member)
        · change arg.selection.payloadFirst ≤ file.text.bytes.length + 1
          omega
        · change file.text.bytes.length + 1 - arg.selection.payloadFirst < fuel
          change file.text.bytes.length + 1 - p < fuel + 1 at enough
          omega

def nestedInputs (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan)
    (base : InputGrammar file.prefixBytes ReadExpression) : InputGrammar file.prefixBytes ReadExpression :=
  nestedDepth file ctx catalog mask base (file.prefixBytes.length + 2)

theorem nestedInputs_iff {file ctx catalog mask base p formal input} (bound : p ≤ file.prefixBytes.length + 1) :
    (nestedInputs file ctx catalog mask base).read formal p = some input ↔
      ∃ depth, (nestedDepth file ctx catalog mask base depth).At formal p input := by
  rw [(nestedInputs file ctx catalog mask base).recognizes _ _ _ bound]
  exact ⟨fun source => ⟨_, source⟩, fun ⟨_, source⟩ => nestedDepth_complete _ bound (by omega) source⟩

theorem nestedDepth_facts {file ctx catalog mask caller} {base : InputGrammar file.prefixBytes ReadExpression}
    (valid : file.Valid) (leaves : ∀ f p v, file.first ≤ p → p ≤ file.prefixBytes.length + 1 →
      base.At f p v → PayloadFacts file caller p v) (depth : Nat) :
    ∀ {formal p v}, file.first ≤ p → p ≤ file.prefixBytes.length + 1 →
      (nestedDepth file ctx catalog mask base depth).At formal p v → PayloadFacts file caller p v := by
  induction depth with
  | zero => intros; contradiction
  | succ depth ih =>
    intro f p v started bounded source
    cases source with
    | leaf _ payload => exact leaves _ _ _ started bounded payload
    | call _ written =>
      exact written.materialize_in_unit started bounded valid (fun _ _ _ later limit child =>
        ih (Nat.le_trans started (Nat.le_of_lt later)) limit child)

theorem inheritedNested_facts {file : OriginalFile} {ctx catalog mask facts formal p input}
    (valid : file.Valid) (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1)
    (tv : Compose.Expressions.ValidText file.prefixBytes) (nv : Compose.Expressions.ValidNames file.prefixBytes ctx.names)
    (normal : Compose.NamesNormal ctx.names)
    (base : Predicate.ScalarMetadata.ContextReady ctx.scalarNames ctx.declarationCount ctx.elaborating)
    (arrays : ctx.ArraysReady file.prefixBytes)
    (compatible : Predicate.ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (path : facts.path.Bounded)
    (inputAt : (nestedInputs file ctx catalog mask (inheritedGrammar file.prefixBytes ctx facts tv nv)).At formal p input) :
    PayloadFacts file (callerAt ctx) p input :=
  nestedDepth_facts valid (fun _ _ _ _ _ leaf => InheritedAt.facts leaf normal nv base arrays compatible path)
    _ started bounded inputAt

end Silver.ScalarFunctions.Occurrence
