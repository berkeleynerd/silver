module

public import Silver.ScalarInitializerOperandReading

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.OperandReading
open Occurrence Occurrence.Mixed Predicate Compose

/-- Initializer expressions read the source arguments, text and Boolean
bindings and the scalar flags used by nested guards and static bounds. -/
structure SameReader (a b : Caller) : Prop where
  arguments : a.hasArguments = b.hasArguments
  names : a.shape = b.shape
  bits : a.booleans = b.booleans
  static : a.analysis.static = b.analysis.static
  refinable : a.analysis.refinable = b.analysis.refinable

private theorem stored_caller {file ctx before state} {s : Scope} (stored : StoredPrefix file ctx state before)
    (layout : s.layout = localLayout) (first after : Nat) :
    SameReader (callerAt (initializationContext state first after)) (s.caller ctx before) := by
  have flags := stored.scalars.flags.analysis state.arrayNames.names stored.scalars.count
  refine ⟨stored.reader.arguments, ?_, ?_, ?_, ?_⟩
  · change state.names.shape = before.texts.shape
    rw [stored.texts.names, (TextNames.ofBindings_describes stored.texts.metadata).shape_eq]
  · rw [Scope.caller, layout]
    exact stored.bits.analysis
  · rw [Scope.caller, layout]
    exact flags.1
  · rw [Scope.caller, layout]
    exact flags.2

private theorem SameReader.comparison {a b : Caller} (agree : SameReader a b)
    (ranges : Integer.Ranges) (op : Integer.Comparison) (l r : Integer.Expr) (truth : Bool) :
    Integer.refineComparison a.analysis ranges op l r truth = Integer.refineComparison b.analysis ranges op l r truth := by
  simp only [Integer.refineComparison, Integer.guardCandidate, agree.refinable, agree.static]

private theorem SameReader.refine {a b : Caller} (agree : SameReader a b) (shape : Bindings.Shape)
    (c : Condition) (f : Flow) : c.refine shape a.analysis f = c.refine shape b.analysis f := by
  funext truth
  induction c generalizing f truth <;>
    simp [Condition.refine, agree.comparison, *]

private theorem SameReader.bounds {a b : Caller} (agree : SameReader a b) (shape : Bindings.Shape)
    (bits : Boolean.Analysis) (c : Condition) (f : Flow) :
    c.checkBounds shape a.analysis f bits = c.checkBounds shape b.analysis f bits := by
  induction c generalizing f <;> simp [Condition.checkBounds, agree.refine, *]

private theorem SameReader.text {a b : Caller} (agree : SameReader a b)
    (n : TextNames) (check : Checker) (f : Flow) (t : TextTerm) :
    t.check n a check f = t.check n b check f := by
  induction t <;> simp [TextTerm.check, agree.arguments, *]

private theorem SameReader.length {a b : Caller} (agree : SameReader a b)
    (n : TextNames) (check : Checker) (f : Flow) (t : TextTerm) :
    t.inferLength n a check f = t.inferLength n b check f := by
  induction t <;> simp [TextTerm.inferLength, agree.text, *]

private theorem SameReader.boolean {a b : Caller} (agree : SameReader a b)
    (check : Checker) (f : Flow) (v : BooleanOperand) :
    v.analyze a check f = v.analyze b check f := by
  induction v generalizing f <;>
    simp [BooleanOperand.analyze, comparisonFlows, agree.comparison, TextRelation.analyze, agree.length,
      agree.bounds, agree.refine, agree.names, agree.bits, *]

private theorem SameReader.ops {a b : Caller} (agree : SameReader a b) : expressionActualOps a = expressionActualOps b := by
  unfold expressionActualOps
  congr 1
  funext check f domain v
  cases v <;> cases domain <;> simp [ExpressionActual.check, ScalarFunctions.Actual.check, agree.boolean]

theorem SameReader.integerResult {a b : Caller} {text : Source} (agree : SameReader a b)
    (g : Grammar text IntegerOperand) (bodies : Bodies) (p : Nat) (f : Flow) :
    NativeInteger.Operand.fromSource a (checkInteger g a bodies p f) =
      NativeInteger.Operand.fromSource b (checkInteger g b bodies p f) := by
  have checked : checkInteger g a bodies p f = checkInteger g b bodies p f := by simp only [checkInteger, agree.ops]
  rw [checked]
  cases checkInteger g b bodies p f <;> simp [NativeInteger.Operand.fromSource, agree.static]

theorem SameReader.booleanResult {a b : Caller} {text : Source} (agree : SameReader a b)
    (g : Grammar text BooleanOperand) (bodies : Bodies) (p : Nat) (f : Flow) :
    checkBoolean g a bodies p f = checkBoolean g b bodies p f := by simp only [checkBoolean, agree.ops, agree.boolean]

private theorem initializer_zero (s : ParserState) (first after : Nat) (cells : ArrayBindings.InitializerCells.Storage) :
    (initializerFlow s first after cells).scalars 0 = none := by
  rw [initializerFlow_eq]
  exact (ArrayBindings.InitializerCells.projectRanges_scalar _ _ _ _ (Nat.zero_le _)).trans rfl

attribute [local irreducible] reachedSource checkInteger checkBoolean NativeInput.callsAt

/-- The invocation reader and the stored declaration checker agree on the
four Integer result fields used by the native initializer. The current
frame supplies the actual mask, callable prefix and physical interval pool. -/
theorem storedInteger {file ctx state before} {s : Scope} (stored : StoredPrefix file ctx state before)
    (layout : s.layout = localLayout) (first after : Nat) (mask : PackageBindings.NameSpan)
    (p : Nat) (bound : p ≤ file.prefixBytes.length + 1) :
    let c := initializationContext state first after
    let facts := booleanDeclarationFacts state
    let model := fun f => ArrayBindings.InitializerCells.flow c f before.cells
    let bodies := s.earlier (Packages.initialState ctx.schema)
    fields ((NativeInput.callsAt file c s.catalog {mask := mask} facts model bodies (initializerLengths file.prefixBytes c)).integer p) =
      NativeInteger.Operand.fromSource (s.caller ctx before)
        (checkInteger ((storedReaders file ctx s state before).integers c mask) (s.caller ctx before)
          bodies p (initializerFlow state first after before.cells)) := by
  let c := initializationContext state first after
  let model := fun f => ArrayBindings.InitializerCells.flow c f before.cells
  let bodies := s.earlier (Packages.initialState ctx.schema)
  exact (integer (file := file) c s.catalog {mask := mask} (booleanDeclarationFacts state) model bodies
    (initializerLengths file.prefixBytes c) p bound (initializer_zero state first after before.cells)).trans
      ((stored_caller stored layout first after).integerResult
        ((storedReaders file ctx s state before).integers c mask) bodies p (initializerFlow state first after before.cells))

theorem storedBoolean {file : OriginalFile} {ctx state before} {s : Scope} (original : file.Valid) (stored : StoredPrefix file ctx state before)
    (layout : s.layout = localLayout) (first after : Nat) (mask : PackageBindings.NameSpan)
    (p : Nat) (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) :
    let c := initializationContext state first after
    let facts := booleanDeclarationFacts state
    let model := fun f => ArrayBindings.InitializerCells.flow c f before.cells
    let bodies := s.earlier (Packages.initialState ctx.schema)
    let checked := checkBoolean ((storedReaders file ctx s state before).booleans c mask)
      (s.caller ctx before) bodies p (initializerFlow state first after before.cells)
    NativeBoolean.observed ((NativeInput.callsAt file c s.catalog {mask := mask} facts model bodies
      (initializerLengths file.prefixBytes c)).boolean p) = (NativeBoolean.cursor checked, NativeBoolean.queries checked) := by
  let c := initializationContext state first after
  let model := fun f => ArrayBindings.InitializerCells.flow c f before.cells
  let bodies := s.earlier (Packages.initialState ctx.schema)
  have env := storedReachedContext original stored bodies first after
  have read := boolean (file := file) c s.catalog {mask := mask} (booleanDeclarationFacts state) model bodies
    (initializerLengths file.prefixBytes c) env (ScalarMetadata.initial_compatible ..)
    (boolean_declaration_facts_bounded state) p start bound
  exact read.trans (congrArg (fun checked => (NativeBoolean.cursor checked, NativeBoolean.queries checked))
    ((stored_caller stored layout first after).booleanResult
    ((storedReaders file ctx s state before).booleans c mask) bodies p (initializerFlow state first after before.cells)))

/-- The checker for a text declaration uses exactly the occurrence entries
of its reached Integer components and the state before this declaration. -/
theorem storedText {file : OriginalFile} {ctx state before} {s : Scope}
    (stored : StoredPrefix file ctx state before) (layout : s.layout = localLayout)
    (v : Occurrence.Mixed.Parsed TextReading) (entries : v.value.entries = componentEntries v.value.term.components) :
    let c := textObjectContext file.prefixBytes state
    let bodies := s.earlier (Packages.initialState ctx.schema)
    let flow := initializerFlow state (declarationFirst file.prefixBytes state) (declarationAfter file.prefixBytes state) before.cells
    v.value.term.term.check (TextNames.ofBindings state.names) (callerAt c)
      (checkAt (expressionActualOps (callerAt c)) v.value.entries bodies) flow =
        v.value.term.estimate file.prefixBytes state before ctx s := by
  let c := textObjectContext file.prefixBytes state
  have agree : SameReader (callerAt c) (s.caller ctx before) :=
    stored_caller stored layout (declarationFirst file.prefixBytes state) (declarationAfter file.prefixBytes state)
  dsimp only [TextReading.estimate, Scope.withEntries, Scope.checker]
  rw [entries, agree.ops]
  exact agree.text _ _ _ _

end Silver.ScalarFunctions.Initializers.OperandReading
