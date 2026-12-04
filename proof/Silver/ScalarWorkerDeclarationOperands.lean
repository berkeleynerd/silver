module

public import Silver.ScalarWorkerScannerCalls

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached

/-- The native header supplies the dynamic argument span that `ParseContext`
erases. Each initializer supplies its own self mask and actual interval store. -/
def context (state : ParserState) (c : ParseContext) : Predicate.Native.Context :=
  {Adapter.contextOf ⟨state, false, false⟩ with
    scalarNames := state.scalarNames, elaborating := true, maskFirst := c.maskFirst, maskAfter := c.maskAfter}

def inputs (text : Source) (state : ParserState) (c : ParseContext) (cells : ArrayBindings.InitializerCells.Storage)
    (catalog : Visibility.Catalog) (mask : PackageBindings.NameSpan) : Workers.Inputs :=
  ⟨text, context state c, cells, catalog, {mask}⟩

def integer (w : PhysicalWorkers) (state : ParserState) : NativeInteger.Reader :=
  fun text p _ first after _ cells _ facts _ c catalog =>
    w.integerAt (inputs text state c cells catalog ⟨first, after⟩) facts p

def condition (w : PhysicalWorkers) (state : ParserState) : NativeBoolean.Reader :=
  fun text c p facts count cells catalog =>
    let r := w.out.read .condition (inputs text state c cells catalog ⟨0, 0⟩) p facts count
    (r.value, r.reads)

def conditionModel (w : PhysicalWorkers) (state : ParserState) : NativeArrayReads.ModelReader :=
  fun text c p facts cells catalog => condition w state text c p facts facts.count cells catalog

/-- A reached declaration supports the masked input domain even when a failed
token lookup supplies zero. Positive cursor comparisons come from the original
file's header-reader theorem. -/
structure Operands (lib : PhysicalLibrary) (file : OriginalFile) (state : ParserState)
    (cells : ArrayBindings.InitializerCells.Storage) (catalog : Visibility.Catalog) : Prop where
  readers : HeaderReaders lib.toPhysicalWorkers file state cells catalog
  domain : ∀ first after, let c := initializationContext state first after
    (⟨c.maskFirst, c.maskAfter⟩ : Named.NameState).Valid file.prefixBytes →
    ∀ (mask : PackageBindings.NameSpan), (⟨mask.first, mask.after⟩ : Named.NameState).Valid file.prefixBytes →
      let a := inputs file.prefixBytes state c cells catalog mask
      let f := booleanDeclarationFacts state
      a.outputDomain 0 f f.count

/-- The default header calls use the same declared scalar/array tables as
the masked initializer. Their representation facts hold before any guard. -/
theorem Operands.staticDomain {lib file state cells catalog}
    (h : Operands lib file state cells catalog) :
    ScalarExpression.Native.ValidText file.prefixBytes ∧
      ScalarExpression.ValidEnvironment file.prefixBytes state.scalarNames ∧
      ArrayBindings.ValidTable file.prefixBytes state.arrayNames.table ∧
      ArrayBindings.Native.StorageType cells := by
  obtain ⟨legal, valid, _, _, _, _, typed, _, _, _⟩ :=
    (h.domain 0 0 (Or.inl ⟨rfl, rfl⟩) ⟨0, 0⟩ (Or.inl ⟨rfl, rfl⟩)).1
  exact ⟨legal, valid.2.2.1, valid.arrays, typed⟩

theorem selfMask (text : Source) (state : ParserState) (first after : Nat)
    (bound : after ≤ text.length + 1) :
    let c := initializationContext state first after
    (⟨c.maskFirst, c.maskAfter⟩ : Named.NameState).Valid text := by
  by_cases span : 0 < first ∧ first < after
  · right
    simpa only [initializationContext, ite_eq_left span] using
      (And.intro span.1 (And.intro span.2 bound))
  · left
    simp only [initializationContext, ite_eq_right span, and_self]

private theorem ownFile (file : OriginalFile) : CatalogOperands.fileAt file file.prefixBytes = file :=
  ite_eq_left rfl

attribute [local irreducible] CatalogOperands.calls integerHeader booleanDeclarationParts

theorem integerAt {lib file state cells catalog} (h : Operands lib file state cells catalog)
    (first after p : Nat) (nameBound : after ≤ file.prefixBytes.length + 1)
    (start : p = 0 ∨ file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) :
    NativeInteger.initializer (integer lib.toPhysicalWorkers state) file.prefixBytes state cells p first after catalog =
      NativeInteger.initializer (CatalogOperands.integer file) file.prefixBytes state cells p first after catalog := by
  let c := initializationContext state first after
  let mask : PackageBindings.NameSpan := ⟨c.maskFirst, c.maskAfter⟩
  let a := inputs file.prefixBytes state c cells catalog mask
  let f := booleanDeclarationFacts state
  have self := selfMask file.prefixBytes state first after nameBound
  change lib.integerAt a f p =
    (CatalogOperands.calls (CatalogOperands.fileAt file file.prefixBytes) c catalog mask f cells).integer p
  rw [ownFile]
  obtain rfl | reached := start
  · have d := h.domain first after self mask self
    exact (integer_zero lib a f d.1 d.2.2.1).trans (by
      unfold CatalogOperands.calls
      rfl)
  · exact (h.readers first after self mask self p reached bound).1

theorem booleanAt {lib file state cells catalog} (h : Operands lib file state cells catalog)
    (first after p : Nat) (nameBound : after ≤ file.prefixBytes.length + 1)
    (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) :
    let c := initializationContext state first after
    let f := booleanDeclarationFacts state
    conditionModel lib.toPhysicalWorkers state file.prefixBytes c p f cells catalog =
      CatalogOperands.condition file file.prefixBytes c p f cells catalog := by
  let self := selfMask file.prefixBytes state first after nameBound
  have empty : (⟨0, 0⟩ : Named.NameState).Valid file.prefixBytes := Or.inl ⟨rfl, rfl⟩
  simp only [CatalogOperands.condition, ownFile]
  exact (h.readers first after self ⟨0, 0⟩ empty p start bound).2.1

/-- Every positive assignment cursor follows the written name, type and optional
range, even when an independent declaration guard rejects the object. -/
private theorem valuePositionAdvances {text : Source} {state : ParserState}
    (bound : state.position ≤ text.length + 1) (present : scalarDeclarationValuePosition text state ≠ 0) :
    state.position < scalarDeclarationValuePosition text state := by
  let typeFirst := scalarDeclarationTypeFirst text state
  let mark := scalarTypeAt text state typeFirst
  let constraint := scalarConstraintAt text mark.after state.scalarNames mark.bounds state.arrayNames.table
  change fixedAfter text constraint.after ":=" false ≠ 0 at present
  have constrained : constraint.after ≠ 0 := fixedAfter_nonzero present
  have typed : mark.after ≠ 0 := by
    intro zero
    apply constrained
    change (scalarConstraintAt text mark.after state.scalarNames mark.bounds state.arrayNames.table).after = 0
    rw [zero]
    simp only [scalarConstraintAt, show fixedAfter text 0 "range" true = 0 from rfl, ↓reduceIte]
  have reference := (scalarTypeAt_after text state typeFirst).resolve_left typed
  have found : (QualifiedNames.read text typeFirst).after ≠ 0 := fun zero => typed (reference.trans zero)
  have typePositive : typeFirst ≠ 0 := by
    intro zero
    rw [zero] at found
    exact found rfl
  have named : declarationAfter text state ≠ 0 := by
    intro zero
    apply typePositive
    have colon : declarationColonAfter text state = 0 :=
      (congrArg (fun p => fixedAfter text p ":" false) zero).trans rfl
    have constant : declarationConstantAfter text state = 0 :=
      (congrArg (fun p => fixedAfter text p "constant" true) colon).trans rfl
    simp [typeFirst, scalarDeclarationTypeFirst, constant, colon, skipAt]
  have name := Expressions.model_name_advances text (declarationFirst text state) named
  have start := declarationType_extent bound name.2 typePositive
  have typeEnd : typeFirst < mark.after := by
    rw [show mark.after = _ from reference]
    exact (QualifiedNames.read_success text typeFirst start.2 found).2.2.1
  have typeBound := scalarTypeAt_position_valid text state typeFirst
  have scan := scalarConstraintAt_sound text mark.after state.scalarNames (baseBounds := mark.bounds)
    (arrays := state.arrayNames.table) typeBound constrained
  have span {p result} {names : ScalarExpression.Environment} {base : Integer.Interval} {arrays : ArrayBindings.Table}
      (parsed : ScalarConstraintAt (arrays := arrays) text names p base result) : p ≤ result.after := by
    cases parsed with
    | absent => exact Nat.le_refl _
    | present range low delimiter high _ _ _ _ _ _ _ =>
      have rangeToken := ApplicationPackageObjectRows.fixed_window (by decide) range
      have middle := ApplicationPackageObjectRows.fixed_window (by decide) delimiter
      exact Nat.le_of_lt (Nat.lt_trans rangeToken.1 (Nat.lt_trans low.cursorBounds.2.1 (Nat.lt_trans middle.1 high.cursorBounds.2.1)))
  have constraintBound := scalarConstraintAt_position_valid text mark.after state.scalarNames
    (baseBounds := mark.bounds) (arrays := state.arrayNames.table) typeBound
  have finish := Expressions.model_fixed_advances text constraint.after ":=" false constraintBound (by decide) present
  exact Nat.lt_trans start.1 (Nat.lt_trans typeEnd (Nat.lt_of_le_of_lt (span scan) finish))

/-- Scalar_Declaration_At evaluates Integer_Initializer at the header's actual
cursor before testing its guards. Preserve the full return on every attempt. -/
theorem integerInitializer {lib file state cells catalog} (h : Operands lib file state cells catalog)
    (entered : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1) :
    let head := integerHeader file.prefixBytes state
    NativeInteger.initializer (integer lib.toPhysicalWorkers state) file.prefixBytes state cells
        head.valueFirst head.name.first head.name.after catalog =
      NativeInteger.initializer (CatalogOperands.integer file) file.prefixBytes state cells
        head.valueFirst head.name.first head.name.after catalog := by
  let head := integerHeader file.prefixBytes state
  have nameBound : head.name.after ≤ file.prefixBytes.length + 1 := by
    simpa only [head, integerHeader, declarationAfter, Expressions.ValidCursor] using
      Expressions.model_name_valid file.prefixBytes (declarationFirst file.prefixBytes state)
  have cursor : head.valueFirst = scalarDeclarationValuePosition file.prefixBytes state := by
    simp only [head, integerHeader, scalarDeclarationValuePosition, scalarDeclarationTypeAfter]
  apply integerAt h head.name.first head.name.after head.valueFirst nameBound
  · rw [cursor]
    by_cases zero : scalarDeclarationValuePosition file.prefixBytes state = 0
    · exact Or.inl zero
    · exact Or.inr (Nat.le_trans entered (Nat.le_of_lt (valuePositionAdvances bound zero)))
  · rw [cursor]
    exact scalarDeclarationValuePosition_valid file.prefixBytes state

theorem integerDeclaration {lib file state cells catalog} (h : Operands lib file state cells catalog)
    (entered : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1) (arguments : Bool) :
    NativeInteger.declaration (integer lib.toPhysicalWorkers state) file.prefixBytes state cells arguments catalog =
      NativeInteger.declaration (CatalogOperands.integer file) file.prefixBytes state cells arguments catalog := by
  exact congrArg (fun v : ScalarExpression.Native.FullResult =>
    (NativeInteger.Frame.mk file.prefixBytes state arguments (integerHeader file.prefixBytes state)
      ⟨v.after, v.bounds, v.isStatic⟩).run) (integerInitializer h entered bound)


/-- The Boolean command observes the returned cursor after its complete
header guard. Its result discriminant is the pre-declaration scalar count. -/
theorem booleanDeclaration {lib file state cells catalog} (h : Operands lib file state cells catalog)
    (entered : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1) (arguments : Bool) :
    NativeBoolean.run (condition lib.toPhysicalWorkers state) file.prefixBytes state cells arguments catalog =
      NativeBoolean.run (fun text c p f _ values visible => CatalogOperands.condition file text c p f values visible)
        file.prefixBytes state cells arguments catalog := by
  rw [NativeBoolean.run_eq, NativeBoolean.run_eq]
  apply NativeBoolean.finish_congr
  intro ready
  let b := booleanDeclarationParts file.prefixBytes state
  have name : newNameAllowed file.prefixBytes state b.first b.after arguments = true := by
    simp only [booleanDeclarationReady, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at ready
    exact ready.1
  have nameBound : b.after ≤ file.prefixBytes.length + 1 := by
    simpa only [b, booleanDeclarationParts, Expressions.ValidCursor] using
      Expressions.model_name_valid file.prefixBytes (skipAt file.prefixBytes state.position)
  have extent := booleanHeader_extent bound ready
  have eq := booleanAt h b.first b.after b.valueFirst nameBound (Nat.le_trans entered (Nat.le_of_lt extent.1)) extent.2
  dsimp only at eq
  rw [initializationContext_boolean name] at eq
  have count : (booleanDeclarationFacts state).count = state.scalarNames.length := by
    simp only [booleanDeclarationFacts, ActiveFlow.initial_count]
  simpa only [conditionModel, count] using congrArg (fun v : ConditionResult × ScalarReadEffects.ReadEffect => v.1.after) eq

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
