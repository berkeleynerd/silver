module

public import Silver.ProtectedAliNativeState
public import Silver.ProtectedWhyNativeWord

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
open Driver (Job)
open Packages.ProtectedObjects.Locking

open Why (Word)

/-! Word.Data denotes the active slice only. The proof of capture_append
handles *every* byte, including the first overflow and all later bytes.
The long flag and data slice are tested independently. -/

def capture (w : Bytes) : Word :=
  ⟨(w.take maxWord).map Char.toNat, decide (maxWord < w.length)⟩

def chars (item : Word) := item.data.map Char.ofNat

theorem captured {w : Bytes} (fits : w.length ≤ maxWord) :
    capture w = ⟨w.map Char.toNat, false⟩ := by
  rw [capture, List.take_of_length_le fits, decide_eq_false (Nat.not_lt_of_le fits)]

theorem capture_append (w : Bytes) (c : Char) :
    (capture w).append c.toNat = capture (w ++ [c]) := by
  by_cases fits : w.length < maxWord
  · rw [captured (Nat.le_of_lt fits), captured (show (w ++ [c]).length ≤ maxWord by
      rw [List.length_append, List.length_singleton]; omega)]
    change w.length < 4112 at fits
    simp [Word.append, Nat.ne_of_lt fits]
  · have taken : (w ++ [c]).take maxWord = w.take maxWord := by
      rw [List.take_append_of_le_length (Nat.le_of_not_lt fits)]
    have big : maxWord < (w ++ [c]).length := by
      rw [List.length_append, List.length_singleton]
      omega
    simp only [capture, Word.append, taken, List.length_map, List.length_take,
      Nat.min_eq_left (Nat.le_of_not_lt fits), big, decide_true]
    rfl

theorem captured_nonempty {w : Bytes} (nonempty : w ≠ []) : (capture w).data ≠ [] := by
  cases w with
  | nil => exact False.elim (nonempty rfl)
  | cons => exact List.cons_ne_nil _ _

theorem chars_capture {w : Bytes} (fits : w.length ≤ maxWord) : chars (capture w) = w := by
  rw [chars, captured fits]
  simp [Function.comp_def]

def matchBytes (item : Word) (value : Bytes) : Bool :=
  Why.Native.matchesText item (value.map Char.toNat)

theorem match_capture (w value : Bytes) :
    matchBytes (capture w) value = matchesWord w value := by
  rw [matchBytes, Why.Native.matchesText_eq]
  apply Bool.eq_iff_iff.mpr
  by_cases fits : w.length ≤ maxWord
  · simp only [captured fits, Bool.not_false, Bool.true_and, beq_iff_eq,
      matchesWord, decide_eq_true_eq, fits, true_and]
    constructor
    · intro eq
      simpa [Function.comp_def] using congrArg (List.map Char.ofNat) eq
    · intro eq; rw [eq]
  · simp [capture, matchesWord, fits, Nat.lt_of_not_ge fits]

theorem hit {w} (fits : w.length ≤ maxWord) : matchBytes (capture w) w = true :=
  (match_capture w w).trans (matches_self fits)

theorem miss {w value} (different : w ≠ value) : matchBytes (capture w) value = false := by
  rw [match_capture]
  simp [matchesWord, different]

def readCount (item : Word) : Option Nat :=
  Why.Native.number item unknown

theorem count_capture {w n} (numeral : Numeral w n) (bound : n ≤ unknown) :
    readCount (capture w) = some n := by
  have fits := Nat.le_trans numeral.width (show 3 ≤ maxWord by decide)
  have digits : (w.map Char.toNat).all Why.digit = true := by
    apply List.all_eq_true.mpr
    intro c member
    obtain ⟨d, h, rfl⟩ := List.mem_map.mp member
    exact numeral.digits d h
  have start : (decide (1 < w.length) && (w.map Char.toNat).head? == some 48) = false := by
    cases w with
    | nil => rfl
    | cons c rest =>
      cases rest with
      | nil => rfl
      | cons d rest =>
        have nz : c.toNat ≠ 48 := by
          intro eq
          apply numeral.first (by simp)
          change some c = some '0'
          rw [← Char.ofNat_toNat c, eq]
        simp [nz]
  have value :
      (w.map Char.toNat).foldl (fun v c => v * 10 + (c - 48)) 0 = n := by
    rw [List.foldl_map]
    exact numeral.value
  have has : (w.map Char.toNat).isEmpty = false := by
    cases w with
    | nil => exact (numeral.nonempty rfl).elim
    | cons => rfl
  simp only [readCount, Why.Native.number_eq, captured fits, List.length_map, gt_iff_lt, start, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, Why.decimal, has, digits, Bool.not_true, value, bound]

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
