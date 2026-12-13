module

public import Silver.ScalarWorkerPackageGlobalAgreement
public import Silver.ScalarWorkerPackageGlobalBooleanRelation
public import Silver.ScalarWorkerPackageGlobalConditionChain

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
open Compose Compose.Expressions Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached
open BooleanElaboration.Native (closedReader closedReader_bounds closed_stage_equation ReaderStage)
open ArrayBindings.InitializerCells

private def physicalStage : ReaderStage → Workers.Stage
  | .primary => .primary | .factor => .booleanFactor | .relation => .relation | .condition => .condition

private def inheritedStage (stage : ReaderStage) (t : Source) (c : ParseContext) (p : Nat) (f : ActiveFlow) : ConditionResult :=
  match stage with
  | .primary => readPrimary t c p f
  | .factor => readBooleanFactor t c p f
  | .relation => readRelation t c p f
  | .condition => readCondition t c p f

private def ReadsAt (lib : PhysicalLibrary) (file : OriginalFile) (s : ParserState) (first last : Nat) (cells : Storage)
    (stage : ReaderStage) (p : Nat) : Prop :=
  let a := conditionInputs file s first last cells
  ∀ f : ActiveFlow, Predicate.Native.ValidFlow a.context f → InitialValues s f →
    (closedReader stage file.prefixBytes s p).after ≠ 0 →
    StageAgreement s (closedReader stage file.prefixBytes s p).after (lib.models.read (physicalStage stage) a.frame p f).value
      (inheritedStage stage file.prefixBytes a.context.model p f)

private def ChildReads (lib : PhysicalLibrary) (file : OriginalFile) (s : ParserState) (first last : Nat) (cells : Storage)
    (parent : ReaderStage) (p : Nat) : Prop :=
  ∀ child q, file.first ≤ q → 0 < q → q ≤ file.prefixBytes.length + 1 →
    child.measure file.prefixBytes q < parent.measure file.prefixBytes p → ReadsAt lib file s first last cells child q

private theorem fixed_paren {t : Source} {p n : Nat} {word : String} (within : p ≤ t.length + 1)
    (spelling : word.toList.map Char.toNat = [n]) (symbol : n < 65) (unchanged : lowercase n = n) :
    ScalarExpression.symbol t p n = fixedAfter t p word false := by
  by_cases absent : fixedAfter t p word false = 0
  · rw [absent]
    exact Classical.byContradiction fun hit => OutputStatement.no_symbol_of_fixed spelling unchanged absent
      ⟨_, ScalarExpression.symbolAt_iff.mpr ⟨rfl, hit⟩⟩
  · exact (ScalarExpression.symbolAt_iff.mp (OutputStatement.symbol_of_fixed spelling symbol within rfl absent)).1

private theorem primary_atom_static {t : Source} {s : ParserState} {p : Nat}
    (bound : p ≤ t.length + 1) (plain : fixedAfter t p "(" false = 0)
    (present : (closedReader .primary t s p).after ≠ 0) :
    (closedReader .primary t s p).after = (QualifiedNames.read t p).after := by
  have atName {c expression after} (atom : BooleanAtomAt t c p expression after) :
      after = (QualifiedNames.read t p).after := by
    cases atom with
    | name parsed _ | literal parsed _ _ _ => exact congrArg QualifiedNames.Reference.after (QualifiedNames.read_complete parsed).symm
  have primary {nested expression after} (source : BooleanElaboration.Native.PrimaryAt t s nested p expression after) :
      after = (QualifiedNames.read t p).after := by
    cases source with
    | atom found => exact atName found
    | grouped group _ _ => exact False.elim (group plain)
  obtain ⟨_, ⟨depth, derivation⟩, _⟩ := BooleanElaboration.Native.closedReader_source t s .primary p bound present
  cases depth with
  | zero => exact False.elim derivation
  | succ n => exact primary derivation

private theorem static_group_after (i : BooleanElaboration.Native.Imports) (nested : BooleanElaboration.Native.Reader)
    (t : Source) (s : ParserState) (p : Nat) (entry : p ≠ 0) (opened : i.take t p .leftParenthesis ≠ 0) :
    (BooleanElaboration.Native.primaryStep i nested t s p).after =
      i.take t (nested t s (i.take t p .leftParenthesis)).after .rightParenthesis := by
  simp only [BooleanElaboration.Native.primaryStep, ite_eq_right entry, ite_eq_left opened]

private theorem primary_reads {file s first last cells} (h : ConditionFrame file s first last cells)
    (lib : PhysicalLibrary) (p : Nat) (start : file.first ≤ p) (pos : 0 < p) (bound : p ≤ file.prefixBytes.length + 1)
    (rec : ChildReads lib file s first last cells .primary p) : ReadsAt lib file s first last cells .primary p := by
  intro f flow stored present
  let t := file.prefixBytes
  let c := initializationContext s first last
  let a := conditionInputs file s first last cells
  let openAt := fixedAfter t p "(" false
  change (closedReader .primary t s p).after ≠ 0 at present
  have entry := Nat.ne_of_gt pos
  have physical := lib.equations.primary a p f ⟨h.ready, bound, flow, rfl⟩
  have openSymbol : ScalarExpression.symbol t p 40 = openAt := fixed_paren bound (by decide) (by decide) (by decide)
  change StageAgreement s (closedReader .primary t s p).after (lib.models.read .primary a.frame p f).value (readPrimary t c p f)
  rw [physical, readPrimary]
  dsimp only [PrimaryBody.eval, primaryBody, ModelPosition.eval]
  change StageAgreement s _ (if p = 0 then _ else _ : ConditionNative.Result).value _
  simp only [entry, show a.frame.text = t from rfl, openSymbol, ↓reduceIte]
  by_cases grouped : openAt ≠ 0
  · have extent := model_fixed_valid t p "(" false bound
    have advanced := model_fixed_advances t p "(" false bound (by decide) grouped
    have decreas : remainingAt t openAt < remainingAt t p := Predicate.Native.remaining_lt extent advanced
    have outer : (closedReader .primary t s p).after = fixedAfter t (closedReader .condition t s openAt).after ")" false := by
      rw [closed_stage_equation t s .primary p bound]
      exact static_group_after BooleanElaboration.Native.modelImports (closedReader .condition) t s p entry grouped
    have closePresent := outer ▸ present
    have childPresent := model_fixed_input_nonzero t _ ")" false closePresent
    have child := rec .condition openAt (Nat.le_trans start (Nat.le_of_lt advanced)) (Nat.lt_trans pos advanced) extent
      (BooleanElaboration.Native.stage_forward _ _ advanced extent) f flow stored childPresent
    change StageAgreement s (closedReader .condition t s openAt).after (lib.models.read .condition a.frame openAt f).value (readCondition t c openAt f) at child
    have childBound := (closedReader_bounds t s .condition openAt extent childPresent).2
    simp only [show fixedAfter t p "(" false = openAt from rfl, ite_eq_left grouped, dite_eq_left decreas]
    cases child with
    | rejected l r =>
      have zero : fixedAfter t 0 ")" false = 0 := rfl
      have symZero : ScalarExpression.symbol t 0 41 = 0 := (fixed_paren (Nat.zero_le _) (word := ")") (by decide) (by decide) (by decide)).trans zero
      simp only [l, r, zero, symZero, ↓reduceIte]
      exact .rejected rfl rfl
    | accepted same cursor yes no =>
      have closeSymbol := fixed_paren (t := t) (p := (closedReader .condition t s openAt).after) (n := 41) (word := ")")
        childBound (by decide) (by decide) (by decide)
      rw [← same]
      simp only [cursor, closeSymbol, ite_eq_right closePresent]
      exact .accepted rfl outer.symm yes no
  · have plain : openAt = 0 := Classical.not_not.mp grouped
    have arrays : booleanArrayAfter t c p f = 0 := by
      simp [booleanArrayAfter, h.classified.arrays, ArrayBindings.lookup, ArrayBindings.lookupFrom, c, t]
    have disabled : c.argumentEffectsAllowed = false := by
      change (decide (s.dynamicFirst ≠ 0) || false) = false
      simp [h.dynamic]
    have leaf := h.leaf_cursor lib p f
    have stat := primary_atom_static bound (t := t) (s := s) plain present
    have atom {after cond} (source : BooleanAtomAt t c p cond after) : after = (QualifiedNames.read t p).after := by
      cases source with
      | name parsed _ | literal parsed _ _ _ => exact congrArg QualifiedNames.Reference.after (QualifiedNames.read_complete parsed).symm
    simp only [show fixedAfter t p "(" false = openAt from rfl, plain, ne_eq, not_true_eq_false, ↓reduceIte, maskedOperand_noName, arrays,
      show a.frame.context = c from rfl]
    change (booleanLeaf.eval _ a.frame p f).after = booleanAtomAfter t c p at leaf
    rw [leaf]
    by_cases used : booleanAtomAfter t c p ≠ 0
    · simp only [ite_eq_left used]
      exact .accepted (ite_eq_left used).symm ((atom (booleanAtom_sound used).1.choose_spec).trans stat.symm) stored stored
    · simp only [used, disabled, Bool.not_false, ↓reduceIte]
      exact .rejected rfl rfl

private theorem factor_reads {file s first last cells} (h : ConditionFrame file s first last cells)
    (lib : PhysicalLibrary) (p : Nat) (start : file.first ≤ p) (pos : 0 < p) (bound : p ≤ file.prefixBytes.length + 1)
    (rec : ChildReads lib file s first last cells .factor p) : ReadsAt lib file s first last cells .factor p := by
  intro f flow stored present
  let t := file.prefixBytes
  let c := initializationContext s first last
  let a := conditionInputs file s first last cells
  let mark := fixedAfter t p "not" true
  have physical := lib.equations.factor a p f ⟨h.ready, bound, flow, rfl⟩
  change StageAgreement s _ (lib.models.read .booleanFactor a.frame p f).value (readBooleanFactor t c p f)
  rw [physical, readBooleanFactor]
  dsimp only [FactorBody.eval, factorBody, ModelPosition.eval, BranchField.eval]
  have stat := closed_stage_equation t s .factor p bound
  change closedReader .factor t s p = BooleanElaboration.Native.factorStep _ _ _ _ _ at stat
  have statCursor := congrArg BooleanElaboration.Native.Result.after stat
  dsimp only [BooleanElaboration.Native.factorStep, BooleanElaboration.Native.modelImports] at statCursor
  by_cases zero : mark = 0
  · have eq : (closedReader .factor t s p).after = (closedReader .primary t s p).after := by
      simpa only [show fixedAfter t p "not" true = mark from rfl, zero, ne_eq, not_true_eq_false, ↓reduceIte] using statCursor
    simp only [show a.frame.text = t from rfl, show fixedAfter t p "not" true = mark from rfl, zero, ↓reduceIte]
    rw [eq]
    exact rec .primary p start pos bound (BooleanElaboration.Native.stage_lower (by decide) (Nat.le_refl _)) f flow stored (eq ▸ present)
  · have extent := model_fixed_valid t p "not" true bound
    have advanced := model_fixed_advances t p "not" true bound (by decide) zero
    have decreas : remainingAt t mark < remainingAt t p := Predicate.Native.remaining_lt extent advanced
    have eq : (closedReader .factor t s p).after = (closedReader .primary t s mark).after := by
      simpa only [show fixedAfter t p "not" true = mark from rfl, ite_eq_right zero, ite_eq_left zero] using statCursor
    have child := rec .primary mark (Nat.le_trans start (Nat.le_of_lt advanced)) (Nat.lt_trans pos advanced) extent
      (BooleanElaboration.Native.stage_forward _ _ advanced extent) f flow stored (eq ▸ present)
    change StageAgreement s _ (lib.models.read .primary a.frame mark f).value (readPrimary t c mark f) at child
    simp only [show a.frame.text = t from rfl, show fixedAfter t p "not" true = mark from rfl, zero, decreas, ↓reduceIte]
    cases child with
    | rejected l r => exact .rejected l r
    | accepted same cursor yes no =>
      exact .accepted (congrArg (fun v : ConditionResult => (⟨v.after, v.whenFalse, v.whenTrue⟩ : ConditionResult)) same) (cursor.trans eq.symm) no yes


private theorem agreement_at {file s first last cells} (h : ConditionFrame file s first last cells) (lib : PhysicalLibrary)
    (stage : ReaderStage) (p : Nat) (start : file.first ≤ p) (pos : 0 < p) (bound : p ≤ file.prefixBytes.length + 1) :
    ReadsAt lib file s first last cells stage p := by
  have child : ChildReads lib file s first last cells stage p := by
    intro smaller q inside positive bounded decreases
    exact agreement_at h lib smaller q inside positive bounded
  cases stage with
  | primary => exact primary_reads h lib p start pos bound child
  | factor => exact factor_reads h lib p start pos bound child
  | relation =>
    intro f flow stored present
    apply h.relation_stage lib p f pos bound flow stored present
    intro q later limit parsed
    exact child .factor q (Nat.le_trans start later) (Nat.lt_of_lt_of_le pos later) limit
      (BooleanElaboration.Native.stage_lower (by decide) later) f flow stored parsed
  | condition =>
    intro f flow stored present
    apply h.condition_stage lib p f pos bound flow stored present
    intro q later limit g checked values parsed
    exact child .relation q (Nat.le_trans start later) (Nat.lt_of_lt_of_le pos later) limit
      (BooleanElaboration.Native.stage_lower (by decide) later) g checked values parsed
termination_by stage.measure file.prefixBytes p
decreasing_by assumption

/-- The source frame, the declared mask and the backing cells form exactly
the native input domain at this object declaration. -/
private theorem declaration_frame {file : OriginalFile} (s : ParserState)
    (original : file.Valid) (size : ValidText file.prefixBytes) (framed : ApplicationPackageDeclarations.ReaderFrame file.prefixBytes s)
    (scope : PackageNoCalls.GlobalScope file.prefixBytes s) (cells : Storage) (typed : ArrayBindings.Native.StorageType cells)
    {first last : Nat} (declared : PackageNoCalls.DeclarationMask file.prefixBytes s first last) :
    ConditionFrame file s first last cells ∧ Predicate.Native.ValidFlow (initializerContext s first last) (booleanDeclarationFacts s) := by
  have mask : (⟨(initializationContext s first last).maskFirst, (initializationContext s first last).maskAfter⟩ :
      Named.NameState).Valid file.prefixBytes := by
    simp only [initializationContext, declared.span.1, declared.span.2.1, and_self, ↓reduceIte]
    exact Or.inr declared.span
  have cv := initializerContext_valid (state := s) (first := first) (after := last)
    ⟨framed.native.base, framed.native.ready, framed.native.bounds⟩ mask
  have catalog : PackageNoCalls.noFunctions.library.Typed := by
    simp [PackageNoCalls.noFunctions, PackageBindings.Metadata.Typed, PackageBindings.NameSpan.Typed]
  have ready : (conditionInputs file s first last cells).valid := ⟨size, cv, FunctionBindings.valid_empty _,
    IntegerSubtypes.valid_empty _, Nat.zero_le _, .inl ⟨rfl, rfl⟩, typed, catalog, Visibility.FormalNamesTyped.empty, True.intro⟩
  exact ⟨⟨original, ready, declared, scope.rows, scope.classifier declared, scope.arrays, scope.dynamic, scope.elaborated⟩,
    boolean_declaration_facts_bounded s, framed.native.ready.initial framed.native.base.2.2.2.2.2.1 _⟩

/-- The two Boolean readers agree on the object's static cursor and semicolon
test whenever the declaring name is absent in the actual initializer frame. -/
theorem observed_masked_condition (lib : PhysicalLibrary) {file : OriginalFile} (s : ParserState)
    (original : file.Valid) (size : ValidText file.prefixBytes) (framed : ApplicationPackageDeclarations.ReaderFrame file.prefixBytes s)
    (scope : PackageNoCalls.GlobalScope file.prefixBytes s) (cells : Storage) (typed : ArrayBindings.Native.StorageType cells)
    (p first last prior : Nat) (declared : PackageNoCalls.DeclarationMask file.prefixBytes s first last)
    (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) :
    let text := file.prefixBytes
    let pass := acceptsCursor text prior (closedReader .condition text s p).after
    pass (condition lib.toPhysicalWorkers text s cells p first last).value.after ↔
      pass (booleanInitializerAfter text s p first last) := by
  let t := file.prefixBytes
  let f := booleanDeclarationFacts s
  let a := conditionInputs file s first last cells
  let static := (closedReader .condition t s p).after
  by_cases none : static = 0
  · have rejected (n : Nat) : ¬ acceptsCursor t prior static n :=
      fun h => h.1 (h.2.1.symm.trans none)
    exact iff_of_false (rejected _) (rejected _)
  obtain ⟨h, flow⟩ := declaration_frame s original size framed scope cells typed declared
  have same := (agreement_at h lib .condition p start (Nat.lt_of_lt_of_le (OriginalFile.first_pos original) start)
    bound f flow (show InitialValues s f from rfl) none).cursor_eq
  change (lib.models.read .condition a.frame p f).value.after = (readCondition t a.context.model p f).after at same
  have count : s.scalarNames.length = f.count := (ActiveFlow.initial_count _ _).symm
  have output := (lib.contracts.condition.read .condition a p f s.scalarNames.length ⟨h.ready, bound, flow, count⟩).2.2.2.1
  have ctx : a.context.model = booleanInitializerContext s first last := by
    change initializationContext s first last = _
    simp only [initializationContext, declared.span.1, declared.span.2.1, and_self, ↓reduceIte]
    rfl
  have empty : s.arrayNames.values = [] := by rw [scope.arrays]
  change acceptsCursor t prior static (lib.out.read .condition a p f s.scalarNames.length).value.after ↔ _
  rw [output, same, ctx]
  simp only [booleanInitializerAfter, empty]
  rfl

/-- Ordinary package globals obtain both lookup misses from New_Name_Allowed. -/
theorem observed_condition (lib : PhysicalLibrary) : ConditionAgreement lib := by
  intro file s original size framed scope cells typed p first last prior fresh endBound start bound
  exact observed_masked_condition lib s original size framed scope cells typed p first last prior
    (.of_allowed fresh endBound) start bound

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
