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

/-- A rejected scalar header gives the same invalid state before inspecting
the operand. A missing assignment cursor reaches the physical zero reader. -/
theorem integerDeclaration {lib file state cells catalog} (h : Operands lib file state cells catalog)
    (entered : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1) (arguments : Bool) :
    NativeInteger.declaration (integer lib.toPhysicalWorkers state) file.prefixBytes state cells arguments catalog =
      NativeInteger.declaration (CatalogOperands.integer file) file.prefixBytes state cells arguments catalog := by
  let head := integerHeader file.prefixBytes state
  apply NativeInteger.Frame.run_congr
  intro allowed
  have nameBound : head.name.after ≤ file.prefixBytes.length + 1 := by
    simpa only [head, integerHeader, declarationAfter, Expressions.ValidCursor] using
      Expressions.model_name_valid file.prefixBytes (declarationFirst file.prefixBytes state)
  have whereAt : (head.valueFirst = 0 ∨ file.first ≤ head.valueFirst) ∧ head.valueFirst ≤ file.prefixBytes.length + 1 := by
    by_cases zero : head.valueFirst = 0
    · exact ⟨Or.inl zero, zero ▸ Nat.zero_le _⟩
    · have extent := IntegerHeader.value_extent bound allowed zero
      exact ⟨Or.inr (Nat.le_trans entered (Nat.le_of_lt extent.1)), extent.2⟩
  exact congrArg (fun v : ScalarExpression.Native.FullResult => (⟨v.after, v.bounds, v.isStatic⟩ : NativeInteger.Operand))
    (integerAt h head.name.first head.name.after head.valueFirst nameBound whereAt.1 whereAt.2)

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
