module

public import Silver.ScalarInitializerStringAtoms

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.StringReader
open Occurrence Occurrence.Mixed NativeText Compose Integer StringObjectBounds ScalarExpression.Native

theorem image_leaf (names : Bindings.BindingEnvironment) (caller : Caller) (checker : Checker) (flow : Predicate.Flow)
    (term : IntegerOperand) (value : FullResult) (after : Nat) (bounded : value.bounds.Bounded)
    (nonempty : value.bounds.isEmpty = false) (captured : captureInteger checker flow .full term = some value.bounds)
    (size : Image.Native.minimumLength value.bounds = Image.Native.maximumLength value.bounds) :
    ∃ g, Leaf names caller checker flow (.image term) (ImageAtom.finish after value).toValueResult g := by
  let n := Image.decimalDigits (Image.minimumMagnitude value.bounds)
  have lo : (Image.lengthBounds value.bounds).1 = n + 1 := Nat.add_comm ..
  have nativeLo : Image.Native.minimumLength value.bounds = n + 1 := by
    simpa only [Image.Native.minimumLength_eq _ bounded, nonempty, Bool.false_eq_true, ↓reduceIte] using lo
  have nativeHi := size.symm.trans nativeLo
  have hi : (Image.lengthBounds value.bounds).2 = n + 1 := by
    simpa only [Image.Native.maximumLength_eq _ bounded, nonempty, Bool.false_eq_true, ↓reduceIte] using nativeHi
  refine ⟨.fixed 1 n, (by decide : 1 ≤ (1 : Int) ∧ (1 : Int) ≤ (maxBindings : Int) * maxSourceLength), ?_, ?_, Nat.one_ne_zero, rfl⟩
  · simp [TextTerm.check, captured, Geometry.estimate, LengthSummary.ofImage, nonempty, lo, hi,
      Interval.singleton, Int.add_comm]
  · simp [Geometry.atom, Geometry.estimate, Geometry.isArgument, ImageAtom.finish, nativeLo, nativeHi, nonempty,
      Interval.singleton, Int.add_comm]

private theorem slice_geometry {info : Compose.BindingInfo} {a b : Interval} (slot : Nat)
    (slotBound : slot ≤ maxBindings) (metadata : Compose.BindingInfo.BoundsValid info slot)
    (fixed : info.dynamic = false) (string : info.isCharacter = false)
    (al : a.Bounded) (bl : b.Bounded) (allowed : StringIndexing.sliceCheck info.firstIndex (Compose.BindingInfo.objectBounds info).length a b = true)
    (size : StringIndexing.sliceMinimum a b = StringIndexing.sliceMaximum a b) :
    ∃ g : Geometry, g.Valid ∧ g.isArgument = false ∧
      g.estimate = ⟨⟨StringIndexing.sliceMinimum a b, StringIndexing.sliceMaximum a b, 0, false⟩, a, b⟩ := by
  cases count : StringIndexing.sliceMaximum a b with
  | zero => exact ⟨.null a b, ⟨al,bl⟩, rfl, by simp [Geometry.estimate, count, size]⟩
  | succ n =>
    have lengths := BindingInfo.boundsValid_length metadata fixed
    obtain ⟨aOrd, bOrd, _, within⟩ := of_decide_eq_true allowed
    simp only [StringIndexing.sliceMinimum, StringIndexing.sliceMaximum, StringIndexing.sliceLength] at size count
    have aPoint : a.lower = a.upper := by omega
    have bPoint : b.lower = b.upper := by omega
    have relation : b.lower = a.lower + (n : Int) := by omega
    obtain separated | ⟨lower, upper⟩ := within
    · omega
    have nonempty : info.staticLength ≠ 0 := by omega
    have range := fixedBoundsValid_nonempty (by simpa [fixed, string] using metadata.2.2) nonempty
    have last : info.lastIndex = info.firstIndex + (info.staticLength : Int) - 1 := by
      simp only [BindingInfo.objectBounds, Bounds.length] at lengths
      omega
    have limit : a.lower ≤ (maxBindings : Int) * maxSourceLength := by
      simp only [maxSourceLength] at *
      omega
    have aExact : Interval.singleton a.lower = a := by cases a; simp_all [Interval.singleton]
    have bExact : Interval.singleton (a.lower + (n : Int)) = b := by cases b; simp_all [Interval.singleton]
    refine ⟨.fixed a.lower n, ⟨by omega, limit⟩, rfl, ?_⟩
    simp only [Geometry.estimate, aExact, bExact, StringIndexing.sliceMinimum,
      StringIndexing.sliceLength, size, count]

theorem slice_leaf {names : Bindings.BindingEnvironment} (caller : Caller) (checker : Checker) (flow : Predicate.Flow)
    (lower upper : IntegerOperand) (lo hi : FullResult) (target after : Nat) {info : Compose.BindingInfo}
    (metadata : NamesBoundsValid names) (count : names.length ≤ maxBindings) (selected : names.get target = some info)
    (fixed : info.dynamic = false) (string : info.isCharacter = false) (al : lo.bounds.Bounded) (bl : hi.bounds.Bounded)
    (left : captureInteger checker flow .full lower = some lo.bounds) (right : captureInteger checker flow .full upper = some hi.bounds)
    (allowed : StringIndexing.sliceCheck info.firstIndex (Compose.BindingInfo.objectBounds info).length lo.bounds hi.bounds = true)
    (size : StringIndexing.sliceMinimum lo.bounds hi.bounds = StringIndexing.sliceMaximum lo.bounds hi.bounds) :
    ∃ g, Leaf names caller checker flow (.slice target lower upper) (IndexedAtom.sliceResult target after lo hi).toValueResult g := by
  obtain ⟨g, good, static, estimate⟩ := slice_geometry target (Nat.le_trans (selected_binding_bounds selected).2 count)
    (metadata _ _ selected) fixed string al bl allowed size
  have base : (TextNames.ofBindings names).fixed target = some (Compose.BindingInfo.objectBounds info) := by
    simp [TextNames.fixed, TextNames.ofBindings, selected, fixed]
  refine ⟨g, good, ?_, ?_, Nat.succ_ne_zero _, rfl⟩
  · simp [TextTerm.check, base, left, right, estimate, BindingInfo.objectBounds]
    exact allowed
  · simp [Geometry.atom, estimate, static, IndexedAtom.sliceResult]

end Silver.ScalarFunctions.Initializers.StringReader
