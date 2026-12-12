module

public import Silver.ScalarOutputAtomSource
public import Silver.ScalarExpressionNativeTableAtoms
public import Silver.ApplicationPackageIdentifierValidity

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageNoCalls
open PackageBindings ScalarReadEffects ScalarExpression ScalarExpression.Native ScalarExpression.Native.OutputReader

set_option linter.unusedSimpArgs false

def noFunctions : Visibility.Catalog where
  role := .noUserCalls
  locals := {}
  library := {}
  subtypes := {}
  formals := []
  allowsProtectedCalls := false

/-- The nonlocal scalar arm passes its declaration name and explicit elaboration
flag. Its other reader arguments use the declaration defaults, including an
empty scalar flow independently of the actual number of name rows. -/
def frame (names : ScalarExpression.Environment) (first after : Nat) : AtomSource.Frame :=
  ⟨names, first, after, {}, fun _ => .singleton 0, true, ⟨.empty, []⟩, 0,
    {names := [], hasArguments := false}, noFunctions, none⟩

def head (r : QualifiedNames.Reference) : NameSpan :=
  if r.qualifierFirst = 0 then ⟨r.first, r.after⟩ else ⟨r.qualifierFirst, r.qualifierAfter⟩

theorem head_valid {text : Source} (valid : ScalarExpression.Native.ValidText text) {p : Nat}
    (present : (QualifiedNames.read text p).after ≠ 0) :
    validName ⟨1, text⟩ (head (QualifiedNames.read text p)) = true := by
  have read := QualifiedNames.read_sound text p present
  generalize QualifiedNames.read text p = r at read ⊢
  cases read with
  | bare positive spelling _ =>
    exact ApplicationPackageNames.identifier_validName valid positive spelling
  | qualified positive spelling _ _ _ =>
    simp only [head, Nat.ne_of_gt positive, ↓reduceIte]
    exact ApplicationPackageNames.identifier_validName valid positive spelling

/-- The declaring source span has passed Package_Object_At's Valid_Name
guard. Its head mask also excludes qualified references whose prefix is
the declaring identifier. -/
theorem mask_eq {text : Source} (valid : ScalarExpression.Native.ValidText text) {first after p : Nat}
    (mask : validName ⟨1, text⟩ ⟨first, after⟩ = true)
    (present : (QualifiedNames.read text p).after ≠ 0) :
    sameName ⟨1, text⟩ ⟨first, after⟩ (head (QualifiedNames.read text p)) =
      QualifiedNames.masked text (QualifiedNames.read text p) first after := by
  have named := head_valid valid present
  have positive : 0 < first := (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp mask).1).2.2.2.1
  simp only [sameName, mask, named, Bool.true_and, QualifiedNames.masked, show decide (first ≠ 0) = true from decide_eq_true (Nat.ne_of_gt positive)]
  unfold head
  split <;> rfl

private theorem empty_attribute (text : Source) (p first after : Nat) (names : ScalarExpression.Environment) :
    ArrayAttributes.read text p names {} first after false = invalid := by
  simp [ArrayAttributes.read, ArrayAttributes.parse, ArrayAttributes.selectedShape, ArrayBindings.lookup,
    ArrayBindings.lookupFrom, ArrayBindings.lookupType, ArrayBindings.lookupTypeFrom]

private theorem empty_binding (definition : NameSpan) (qualified : Bool) :
    OutputReadEffects.bindingBody.eval OutputReadEffects.modelCalls
      ⟨noFunctions, none, definition, .integer, qualified, none, 0, noReads⟩ = noReads := by
  rw [OutputReadEffects.binding_denotation]
  simp [noFunctions, noReads]

/-- All original branches with the nonlocal call's default catalogue, watch,
execution context and array table. Neither recursive callback can be selected. -/
theorem atom_branches (user array) (text : Source) (names : ScalarExpression.Environment) (p first after : Nat) :
    AtomSource.evaluate (AtomSource.modelCalls user array) (frame names first after) text p .allElements =
      let start := skip text p
      let r := readReference text start
      let slot := ScalarExpression.lookup text names r.first r.after r.qualifierFirst r.qualifierAfter
      let n := ScalarLiteral.read text start
      if start = 0 ∨ text.length < start then fullInvalid
      else if n.after ≠ 0 then fullLiteralResult n false
      else if r.after = 0 then fullInvalid
      else if sameName ⟨1, text⟩ ⟨first, after⟩ (head r) then fullInvalid
      else if slot ≠ 0 then ⟨⟨r.after, (binding names slot).bounds.normalize, 1, (binding names slot).isStatic⟩, noReads⟩
      else fullInvalid := by
  dsimp only
  let r := readReference text (skip text p)
  let slot := ScalarExpression.lookup text names r.first r.after r.qualifierFirst r.qualifierAfter
  have arrays : (if r.qualifierFirst = 0 then ArrayBindings.lookup text [] r.first r.after else 0) = 0 := by
    simp [ArrayBindings.lookup, ArrayBindings.lookupFrom]
  have unused : sameName ⟨1, text⟩ ⟨0, 0⟩ (head r) = false := by
    simp [sameName, validName]
  have select (found : slot ≠ 0) : FlowReader.bindingAt names ⟨.empty, []⟩ 0 slot = binding names slot := by
    simp only [FlowReader.bindingAt, Predicate.ActiveFlow.count, List.length_nil, Nat.le_zero, found, ↓reduceIte]
  change AtomSource.evaluate _ _ _ _ _ = _
  simp only [AtomSource.evaluate, AtomSource.implementation, AtomSource.Body.eval, AtomSource.afterLiteral,
    AtomSource.Alternatives.select, AtomSource.Guard.eval, AtomSource.Value.eval, AtomSource.locals, AtomSource.modelCalls,
    frame, noFunctions, decide_eq_true_eq, ne_eq, not_true_eq_false, false_and, Bool.false_or,
    ↓reduceIte, show readReference text (skip text p) = r from rfl,
    show ScalarExpression.lookup text names r.first r.after r.qualifierFirst r.qualifierAfter = slot from rfl, arrays,
    show (if r.qualifierFirst = 0 then _ else _) = head r from rfl, unused, Bool.or_false, empty_attribute,
    Nat.zero_lt_succ, Bool.not_false, Nat.reduceEqDiff, true_or]
  by_cases outside : skip text p = 0 ∨ text.length < skip text p
  · simp only [outside, ↓reduceIte]
  · simp only [outside, ↓reduceIte]
    by_cases number : (ScalarLiteral.read text (skip text p)).after ≠ 0
    · simp only [number, not_false_eq_true, ↓reduceIte]
    · simp only [number, not_false_eq_true, ↓reduceIte]
      by_cases absent : r.after = 0
      · simp only [absent, ↓reduceIte]
      · simp only [absent, ↓reduceIte]
        by_cases masked : sameName ⟨1, text⟩ ⟨first, after⟩ (head r) = true
        · simp only [masked, Bool.false_eq_true, ↓reduceIte]
        · simp only [masked, Bool.false_eq_true, ↓reduceIte]
          by_cases found : slot ≠ 0
          · simp only [found, not_false_eq_true, ↓reduceIte, select found, empty_binding, OutputReadEffects.binding_denotation, true_or, ↓reduceIte, reduceCtorEq, decide_false, Bool.and_false, Bool.false_eq_true, noReads]
          · simp only [found, ↓reduceIte]
            by_cases qualified : r.qualifierFirst ≠ 0
            · simp only [qualified, not_false_eq_true, ↓reduceIte]
            · simp only [qualified, not_false_eq_true, ↓reduceIte]
              by_cases attr : symbol text r.after 39 ≠ 0 <;> simp only [attr, not_false_eq_true, ↓reduceIte, empty_attribute] <;> rfl

end Silver.ScalarFunctions.Initializers.PackageNoCalls
