module

public import Silver.ScalarWorkerPackageGlobalScalarFlow
public import Silver.ScalarWorkerPackageGlobalTables
public import Silver.ScalarWorkerPackageGlobalBooleanClassifier

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached
open ArrayBindings.InitializerCells

/-- The scalar cells of the active flow keep their original elaborated values.
The path may change when the two outcomes of a short-circuit chain are joined. -/
def InitialValues (s : ParserState) (f : ActiveFlow) : Prop :=
  f.values = s.scalarNames.map (·.bounds)

private theorem refine_singleton (b : Integer.Interval) (fixed : b.lower = b.upper)
    (op : Integer.Comparison) (threshold : Int) (truth : Bool) :
    b.refineOrKeep op threshold truth = b := by
  let r := b.refineOrKeep op threshold truth
  have original : b.isEmpty = false := by simp [Integer.Interval.isEmpty, fixed]
  have nonempty := Integer.Interval.refineOrKeep_nonempty original op threshold truth
  change r.isEmpty = false at nonempty
  have order : r.lower ≤ r.upper := by simpa [Integer.Interval.isEmpty] using nonempty
  have lo := Integer.Interval.refineOrKeep_subset b op threshold truth r.lower ⟨Int.le_refl _, order⟩
  have hi := Integer.Interval.refineOrKeep_subset b op threshold truth r.upper ⟨order, Int.le_refl _⟩
  change b.lower ≤ r.lower ∧ r.lower ≤ b.upper at lo
  change b.lower ≤ r.upper ∧ r.upper ≤ b.upper at hi
  change r = b
  have lower : r.lower = b.lower := by omega
  have upper : r.upper = b.upper := by omega
  change (⟨r.lower, r.upper⟩ : Integer.Interval) = ⟨b.lower, b.upper⟩
  rw [lower, upper]

theorem InitialValues.refine {s : ParserState} {f : ActiveFlow} (same : InitialValues s f)
    (exactBounds : ScalarExpression.ElaboratedEnvironment s.scalarNames)
    (i : Nat) (op : Integer.Comparison) (threshold : Int) (truth : Bool) :
    f.refine i op threshold truth = f := by
  unfold ActiveFlow.refine
  cases h : ActiveFlow.ranges f.values i with
  | none => rfl
  | some b =>
    have slot : f.values[i - 1]? = some b := by
      unfold ActiveFlow.ranges at h
      split at h
      · contradiction
      · exact h
    have row : b ∈ f.values := List.mem_of_getElem? slot
    rw [same] at row
    obtain ⟨item, member, eq⟩ := List.mem_map.mp row
    change f.replace i (b.refineOrKeep op threshold truth) = f
    rw [refine_singleton b (eq ▸ exactBounds item member), ActiveFlow.replace]
    split
    · rfl
    · obtain ⟨inside, saved⟩ := List.getElem?_eq_some_iff.mp slot
      rw [← saved, List.set_getElem_self inside]

theorem InitialValues.join {s : ParserState} {a b : ActiveFlow} (l : InitialValues s a) (r : InitialValues s b)
    (exactBounds : ScalarExpression.ElaboratedEnvironment s.scalarNames) : InitialValues s (a.join b) := by
  change List.zipWith Integer.Interval.join a.values b.values = _
  rw [l, r]
  generalize s.scalarNames = names at *
  induction names with
  | nil => rfl
  | cons item rest ih =>
    have eq := exactBounds item List.mem_cons_self
    have ok : item.bounds.isEmpty = false := by simp [Integer.Interval.isEmpty, eq]
    simp only [List.map_cons, List.zipWith_cons_cons, Integer.Interval.join, ok, Bool.false_eq_true,
      ↓reduceIte, Int.min_self, Int.max_self]
    rw [ih (fun row member => exactBounds row (List.mem_cons_of_mem _ member))]

/-- Once both condition readers have accepted a static expression, their
complete outcomes agree. Either reader can also reject a nested XOR. -/
inductive StageAgreement (s : ParserState) (after : Nat) (physical inherited : ConditionResult) : Prop
  | rejected (left : physical.after = 0) (right : inherited.after = 0)
  | accepted (same : physical = inherited) (cursor : physical.after = after)
      (yes : InitialValues s physical.whenTrue) (no : InitialValues s physical.whenFalse)

theorem StageAgreement.cursor_eq {s after physical inherited}
    (h : StageAgreement s after physical inherited) : physical.after = inherited.after := by
  cases h with
  | rejected l r => exact l.trans r.symm
  | accepted same _ _ _ => exact congrArg ConditionResult.after same

abbrev conditionInputs (file : OriginalFile) (s : ParserState) (first last : Nat) (cells : Storage) : Workers.Inputs :=
  ⟨file.prefixBytes, initializerContext s first last, cells, PackageNoCalls.noFunctions, NativeInput.ordinary⟩

/-- These fields come from the current package declaration frame and its
actual initial metadata. They apply to each nested reader of the object. -/
structure ConditionFrame (file : OriginalFile) (s : ParserState) (first last : Nat) (cells : Storage) : Prop where
  original : file.Valid
  ready : (conditionInputs file s first last cells).valid
  mask : PackageNoCalls.DeclarationMask file.prefixBytes s first last
  names : PackageNoCalls.GlobalNames file.prefixBytes s.scalarNames s.booleanNames
  classified : PackageNoCalls.Classifier.BooleanFrame file.prefixBytes s (initializationContext s first last)
  arrays : s.arrayNames = {}
  dynamic : s.dynamicFirst = 0
  elaborated : ScalarExpression.ElaboratedEnvironment s.scalarNames

theorem ConditionFrame.leaf_cursor {file s first last cells} (h : ConditionFrame file s first last cells)
    (lib : PhysicalLibrary) (p : Nat) (f : ActiveFlow) :
    let a := conditionInputs file s first last cells
    (booleanLeaf.eval (physicalLeaves lib.integer lib.user) a.frame p f).after =
      booleanAtomAfter file.prefixBytes a.context.model p := by
  let c := initializationContext s first last
  let ref := QualifiedNames.read file.prefixBytes p
  have bounds : PackageNoCalls.BareFlags c.booleanNames := fun row member => (h.names.boolean row member).1
  have atomSource {v q} (source : BooleanAtomAt file.prefixBytes c p v q) : q = ref.after := by
    cases source with
    | name parsed _ | literal parsed _ _ _ => exact congrArg QualifiedNames.Reference.after (QualifiedNames.read_complete parsed).symm
  have atom (seen : booleanAtomAfter file.prefixBytes c p ≠ 0) :
      booleanAtomAfter file.prefixBytes c p = ref.after := by
    exact atomSource (booleanAtom_sound seen).1.choose_spec
  change (booleanLeaf.eval _ ⟨file.prefixBytes, c, cells, PackageNoCalls.noFunctions, NativeInput.ordinary⟩ p f).after =
    booleanAtomAfter file.prefixBytes c p
  rw [boolean_leaf_route]
  have select : flagKind file c PackageNoCalls.noFunctions NativeInput.ordinary.mask p =
      (if booleanAtomAfter file.prefixBytes c p ≠ 0 then .object else .missing) :=
    PackageNoCalls.flag_kind file c bounds h.classified.arrays p
  by_cases read : booleanAtomAfter file.prefixBytes c p ≠ 0
  · rw [select.trans (ite_eq_left read)]
    rw [atom read]
    change (booleanBinding _ ref).after = ref.after
    dsimp only [booleanBinding]
    split <;> rfl
  · have absent := Classical.not_not.mp read
    rw [select.trans (ite_eq_right read)]
    exact absent.symm


theorem ConditionFrame.classification {file s first last cells} (_h : ConditionFrame file s first last cells)
    (lib : PhysicalLibrary) {p : Nat} (within : p ≤ file.prefixBytes.length + 1) (op : ConditionNative.Operand)
    (selected : operandKind file (initializationContext s first last) PackageNoCalls.noFunctions ⟨0, 0⟩ p = op.kind) :
    let a := conditionInputs file s first last cells
    (lib.relationCalls file a).classify a.frame p = op := by
  let c := initializationContext s first last
  let choice := ConditionNative.Classifier.eval ConditionNative.Classifier.branches file c PackageNoCalls.noFunctions ⟨0, 0⟩ p
  have kind : choice.kind = op.kind :=
    (ConditionNative.Classifier.meaning file c PackageNoCalls.noFunctions ⟨0, 0⟩ within).trans selected
  change choice = op
  have unique (x y : ConditionNative.Operand) (eq : x.kind = y.kind) : x = y := by
    cases x <;> cases y <;> cases eq <;> rfl
  exact unique choice op kind

private theorem singleton_relation {s : ParserState} {f : ActiveFlow} (stored : InitialValues s f)
    (fixed : ScalarExpression.ElaboratedEnvironment s.scalarNames) (text c p q l r op) :
    Predicate.scalarCondition text c p q f l r op = ⟨r.after, f, f⟩ := by
  simp only [Predicate.scalarCondition, stored.refine fixed]

/-- On the Integer comparison arm selected by the original static parser,
both scalar calls consume their original spans and both outcome flows
preserve every global singleton. -/
theorem ConditionFrame.integer_relation {file s first last cells} (h : ConditionFrame file s first last cells)
    (lib : PhysicalLibrary) (p : Nat) (f : ActiveFlow) (positive : p ≠ 0) (within : p ≤ file.prefixBytes.length + 1)
    (flow : Predicate.Native.ValidFlow (initializerContext s first last) f) (stored : InitialValues s f)
    (plain : fixedAfter file.prefixBytes p "not" true = 0)
    (left : (ScalarExpression.read file.prefixBytes p s.scalarNames (elaborating := true)).after ≠ 0)
    (compared : (comparisonAt file.prefixBytes (ScalarExpression.read file.prefixBytes p s.scalarNames (elaborating := true)).after).after ≠ 0)
    (right : (ScalarExpression.read file.prefixBytes (comparisonAt file.prefixBytes
      (ScalarExpression.read file.prefixBytes p s.scalarNames (elaborating := true)).after).after s.scalarNames (elaborating := true)).after ≠ 0) :
    let a := conditionInputs file s first last cells
    let l := ScalarExpression.read file.prefixBytes p s.scalarNames (elaborating := true)
    let q := (comparisonAt file.prefixBytes l.after).after
    let r := ScalarExpression.read file.prefixBytes q s.scalarNames (elaborating := true)
    StageAgreement s r.after (lib.models.read .relation a.frame p f).value
      (readRelation file.prefixBytes a.context.model p f) := by
  let t := file.prefixBytes
  let c := initializationContext s first last
  let a := conditionInputs file s first last cells
  let scalar := fun i => ScalarExpression.read t i s.scalarNames (elaborating := true)
  let op := comparisonAt t (scalar p).after
  change fixedAfter t p "not" true = 0 at plain
  change (scalar p).after ≠ 0 at left
  change op.after ≠ 0 at compared
  change (scalar op.after).after ≠ 0 at right
  obtain ⟨leftTerm, parsedLeft⟩ := ScalarExpression.read_sound within left
  have lspan := ScalarExpression.sourceSyntax_bounds within parsedLeft.grammar
  have lbound : (scalar p).after ≤ t.length + 1 := lspan.2.2
  have qbound : op.after ≤ t.length + 1 := comparison_bound _ _ lbound
  have qafter : (scalar p).after < op.after := Predicate.Native.comparison_progress _ _ lbound compared
  obtain ⟨rightTerm, parsedRight⟩ := ScalarExpression.read_sound qbound right
  have rspan := ScalarExpression.sourceSyntax_bounds qbound parsedRight.grammar
  have grows : ¬ (scalar op.after).after ≤ p := Nat.not_le.mpr (Nat.lt_trans lspan.2.1 (Nat.lt_trans qafter rspan.2.1))
  have dispatch : (lib.relationCalls file a).classify a.frame p = .integer :=
    h.classification lib within .integer (PackageNoCalls.Classifier.scalar_operand rfl _ h.classified.scalarRows parsedLeft)
  have empty : s.arrayNames.table = {} := by rw [h.arrays]; rfl
  have legacy (i : Nat) : readScalarInFlow t c i f = scalar i := initial_scalar t s i first last h.arrays f stored
  have integer (i : Nat) (limit : i ≤ t.length + 1) : (lib.integerAt a f i).toResult = scalar i :=
    (condition_scalar lib s first last h.names.scalar h.mask empty cells f i limit h.ready flow).trans (legacy i)
  have lread := integer p within
  have rread := integer op.after qbound
  have la : (lib.integerAt a f p).after = (scalar p).after := congrArg ScalarExpression.Result.after lread
  have ra : (lib.integerAt a f op.after).after = (scalar op.after).after := congrArg ScalarExpression.Result.after rread
  have length : (lengthAt t c p false).after = 0 := by
    simp [lengthAt, h.classified.strings, lookupName, lookupFrom, lookupList, c, t]
  have denom := (lib.contracts.integer a f h.ready flow a.policy.mode).integer
  have lv := denom p true within
  have rv := denom op.after true qbound
  have helper := Predicate.Native.ScalarHelpers.full_scalar_meaning lib.contracts.scalar lib.equations.scalar
    t h.ready.1 a.context h.ready.2.1 p op.after within qbound f flow (lib.integerAt a f p) (lib.integerAt a f op.after) lv.2 rv.2 op.operator lv.1.1.2.1 rv.1.1.2.1
  have physical := lib.equations.relation file a p f rfl ⟨h.ready, within, flow, rfl⟩
  have sameNew : (lib.models.read .relation a.frame p f).value = ⟨(scalar op.after).after, f, f⟩ := by
    rw [physical]
    dsimp only [RelationBody.eval, relationBody, ModelPosition.eval]
    simp only [positive, ↓reduceIte, dispatch, show a.frame.text = t from rfl, show a.frame.context = c from rfl,
      length, ne_eq, not_true_eq_false, or_self, ↓reduceIte, reduceCtorEq, false_and]
    change (if (lib.integerAt a f p).after ≠ 0 then _ else _ : ConditionNative.Result).value = _
    rw [ite_eq_left (la ▸ left)]
    simp only [PhysicalWorkers.relationCalls, la, show comparisonAt t (scalar p).after = op from rfl, compared, ↓reduceIte]
    change (if (lib.integerAt a f op.after).after ≤ p then _ else _ : ConditionNative.Result).value = _
    rw [ite_eq_right (ra ▸ grows)]
    change (fromScalarCondition (Predicate.Native.ScalarHelpers.fullScalarCondition lib.helpers t a.context
      p op.after f (lib.integerAt a f p) (lib.integerAt a f op.after) op.operator)).value = _
    rw [helper]
    change Predicate.scalarCondition t c p op.after f _ _ _ = _
    rw [lread, rread, singleton_relation stored h.elaborated]
  have sameOld : readRelation t c p f = ⟨(scalar op.after).after, f, f⟩ := by
    rw [readRelation]
    simp only [positive, plain, length, legacy, left, show comparisonAt t (scalar p).after = op from rfl,
      grows, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, singleton_relation stored h.elaborated]
  exact .accepted (sameNew.trans sameOld.symm) (congrArg ConditionResult.after sameNew)
    (sameNew ▸ stored) (sameNew ▸ stored)

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageGlobals
