module

public import Silver.ScalarInitializerFlatPhysical

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.FlatReader
open Precedence TailContracts
open ScalarFunctions.Initializers.PackageNoCalls (groupEntry)

set_option backward.dsimp.instances true

theorem closeDomain {text : Source} {v : FullResult} (valid : ValidText text) (dv : ValueDomain text v) :
    ValueDomain text (fullCloseResult text v) := by
  have width := dv.1.2
  have shape := dv.1.1
  by_cases z : symbol text v.after 41 = 0
  · simp only [ValueDomain, FullResult.Typed, fullCloseResult, closeResult, z, ↓reduceIte, invalid]
    exact ⟨⟨invalid_type, ScalarReadEffects.noReads_canonical⟩, Nat.zero_le _⟩
  · have reaches := symbol_bounds dv.2 z
    simp only [ValueDomain, FullResult.Typed, fullCloseResult, closeResult, z, ↓reduceIte, ResultType]
    exact ⟨⟨⟨by have cap := valid.2; omega, shape.2⟩, width⟩, reaches.2⟩

namespace BodyEquations

variable {a : Physical} {user : UserCall} {f : Frame} {text : Source} {m : ArrayReadMode}
variable (b : BodyEquations a user f text m) (rt : Returns a f text m) (workers : Refines (a.readers m) (a.groups m) f text)

include b rt workers in
theorem groupStep_eq (valid : ValidText text) (v : FullResult) (outer : Bool) (dv : ValueDomain text v) :
    a.groupStepAt m f text v outer = groupStep text
      (OutputReader.factor text (a.primaries f text m)) (OutputReader.term text (a.primaries f text m)) v outer := by
  have closed := closeDomain valid dv
  have product := b.multiply_eq rt workers _ closed
  have productDomain := rt.operators _ .multiplying closed
  rw [product] at productDomain
  rw [b.step v outer dv, GroupSource.step_denotation]
  simp only [Physical.groups, groupState, groupStep, product]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · exact b.add_eq rt workers _ productDomain

include b rt workers in
theorem closed_eq (valid : ValidText text) (v : FullResult) (n : Nat) (dv : ValueDomain text v)
    (allowed : NaturalArgument n) :
    a.closedGroups m f text v n = groupTail text
      (OutputReader.factor text (a.primaries f text m)) (OutputReader.term text (a.primaries f text m)) n v :=
  TailContracts.read_closed_groups workers _ _ (fun v outer domain => b.groupStep_eq rt workers valid v outer domain)
    (fun v outer domain => rt.step v outer domain) b.groupModel n v dv allowed

include b rt workers in
theorem physicalGroup_eq (valid : ValidText text) {p : Nat} (positive : 0 < p) (within : p ≤ text.length + 1) :
    (a.readers m).read f text .group p = groupAt a.primaries f text m p := by
  have bounds := openings_bounds text p 0 within
  have origin := bounds.2.1
  have count := bounds.2.2.2
  have cap : text.length + 1 ≤ Silver.Integer.maxValue.toNat :=
    Nat.le_trans (Nat.succ_le_succ valid.2) (by decide)
  have allowed : NaturalArgument (openings text p 0 within).additional := by
    change _ ≤ Silver.Integer.maxValue.toNat
    omega
  have dv := rt.integer _ true origin
  rw [b.group p positive within, GroupSource.group_denotation, groupAt_eq _ _ _ _ within]
  simp only [Physical.groups, groupEntry, dite_eq_left within]
  rw [b.closed_eq rt workers valid _ _ dv allowed, b.integer_eq rt workers origin true]
  rfl

private theorem physicalIndexAt (q target : Nat)
    (expr : ∀ i, i ≤ text.length + 1 → a.expressionAt f text i true .noElements = FlatReader.integer a.primaries f text i true .noElements) :
    indexAt a.expressionAt f text q target = indexAt (FlatReader.integer a.primaries) f text q target := by
  simp only [indexAt, ArrayAtom.denotation, ArrayAtom.modelCalls]
  split
  · rfl
  · rename_i took
    obtain ⟨_, inside, _, ends⟩ := symbolAt_iff.mpr ⟨rfl, (not_or.mp took).1⟩
    rw [expr _ (by omega)]

private theorem physicalAtomAt {p : Nat} (mode : ArrayReadMode)
    (expr : ∀ i, i ≤ text.length + 1 → a.expressionAt f text i true .noElements = FlatReader.integer a.primaries f text i true .noElements) :
    AtomSource.evaluate (AtomSource.modelCalls user (indexAt a.expressionAt)) f text p mode =
      AtomSource.evaluate (AtomSource.modelCalls user (indexAt (FlatReader.integer a.primaries))) f text p mode := by
  let original := AtomSource.modelCalls user (indexAt a.expressionAt)
  let replaced := AtomSource.modelCalls user (indexAt (FlatReader.integer a.primaries))
  have values (l : AtomSource.Locals) (n : ScalarLiteral.Result) (v : AtomSource.Value) :
      v.eval original f text p l mode n = v.eval replaced f text p l mode n := by
    cases v <;> simp only [AtomSource.Value.eval, original, replaced, AtomSource.modelCalls]
    exact physicalIndexAt _ _ expr
  rw [AtomSource.evaluate_selected, AtomSource.evaluate_selected]
  exact values _ _ _

include b rt workers in
theorem physicalPrimary_eq (valid : ValidText text) {p : Nat} (within : p ≤ text.length + 1)
    (indices : ∀ i, i ≤ text.length + 1 → a.expressionAt f text i true .noElements = FlatReader.integer a.primaries f text i true .noElements) :
    a.primaries f text m p = primaryStep user a.primaries f text m p := by
  rw [Physical.primaries, b.primary p within, primary_denotation]
  change (if symbol text p 40 = 0 then (a.readers m).read f text .atom p
    else (a.readers m).read f text .group (symbol text p 40)) = primaryStep user a.primaries f text m p
  by_cases opened : symbol text p 40 = 0
  · simp only [primaryStep, opened, ↓reduceIte]
    exact (b.atom p within).trans (physicalAtomAt m indices)
  · simp only [primaryStep, opened, ↓reduceIte]
    exact b.physicalGroup_eq rt workers valid (Nat.pos_of_ne_zero opened) (symbol_bounds within opened).2

end BodyEquations

/-- The original mutually recursive declarations and the independently verified
worker postconditions uniquely determine the full public Integer result at every
legal position. Neither a value projection nor a grammar equation is an input. -/
theorem physical_read (a : Physical) (user : UserCall) {f : Frame} {text : Source}
    (valid : ValidText text) (metadata : ArrayBindings.ValidTable text f.arrays) (users : UserCursor user f text)
    (bodies : ∀ m, BodyEquations a user f text m) (returns : ∀ m, Returns a f text m)
    (workers : ∀ m, Refines (a.readers m) (a.groups m) f text)
    {p : Nat} (within : p ≤ text.length + 1) (sign : Bool) (mode : ArrayReadMode) :
    a.expressionAt f text p sign mode = read user f text p sign mode := by
  have indices := fun q bound => (bodies .noElements).integer_eq (returns _) (workers _) (p := q) bound true
  have complete (m q) (bounded : q ≤ text.length + 1) : a.primaries f text m q = primary user f text m q :=
    primary_unique user users metadata (fun i kind limit =>
      (bodies kind).physicalPrimary_eq (returns kind) (workers kind) valid limit indices) q m bounded
  rw [(bodies mode).integer_eq (returns mode) (workers mode) within sign]
  apply (Matches.expressionAt (e := true) (k := 0) ?_ p (Nat.zero_le _) within sign).same
  intro q _ bounded
  exact ⟨complete mode q bounded, (primary_cursor user users metadata q mode bounded).lower (Nat.zero_le _)⟩

end Silver.ScalarExpression.Native.OutputReader.FlatReader
