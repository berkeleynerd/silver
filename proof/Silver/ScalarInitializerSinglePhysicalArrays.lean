module

public import Silver.ScalarInitializerSourceObjectDispatch
public import Silver.ArrayBindingsNativeEquations
public import Silver.NamedArrayActualIntervals

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Compose Predicate Occurrence ArrayBindings ArrayBindings.InitializerCells Integer

/-- Every declared cell of a nominal array is in its component subtype at
the declaration cursor. The interval stored for a cell can be a singleton. -/
theorem StoredPrefix.arrayActual {file ctx state before args stores} (stored : StoredPrefix file ctx state before)
    (fit : before.Fits args stores) (first after : Nat) (f : ActiveFlow)
    {item : Binding} (member : item ∈ state.arrayNames.names) (nominal : item.typeId ≠ 0) :
    NamedArrayParameters.componentIntervalsFit item.viewDescriptor
      (flow (initializationContext state first after) f before.cells).scalars = true := by
  have kind := (stored.arrays.environment.1.member_valid member).2.1.2.2.2.1 nominal
  have integer := mem_integerNames.mpr ⟨member, kind⟩
  have captured := fit.arrays item (stored.scalars.arrays ▸ integer)
  rw [item.viewDescriptor_stored (stored.scalars.mode _ member)]
  apply (ArrayDescriptor.allCells_iff ..).mpr
  intro cell inside
  let i := cell - item.descriptor.base
  have index : i < item.descriptor.length := by
    have bounds := inside
    simp only [ArrayDescriptor.ContainsCell] at bounds
    dsimp only [i]
    omega
  have slot : cell - scalarLimit = item.offset + 1 + i := by
    have lower := inside.1
    dsimp only [i, Binding.descriptor] at *
    omega
  have value := (captured i index).1
  have occupied : covers (integerNames state.arrayNames.names) cell = true :=
    (covers_iff ..).mpr ⟨item, integer, inside⟩
  change ((projectRanges state.arrayNames.names before.cells true f.model.scalars cell).any _) = true
  simp only [projectRanges, viewNames_stored stored.scalars.mode, viewElaborating_stored stored.scalars.mode,
    occupied, ↓reduceIte, slot, cellBounds_of_ordered value.1, Option.any_some]
  exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true value.2))

private theorem installTyped (cells : Storage) (typed : Native.StorageType cells) (used : Nat)
    (pairs : List Interval) (checked : ∀ b ∈ pairs, b.Bounded) : Native.StorageType (install cells used pairs) := by
  intro slot first last
  unfold install
  split
  · rename_i inside
    have offset : slot - used - 1 < pairs.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem offset]
    exact checked _ (List.getElem_mem offset)
  · exact typed slot first last

theorem Target.installCellsTyped {before : Facts} (typed : Native.StorageType before.cells)
    (caller : Caller) (t : Target) (rhs : t.Operand) (a : t.Abstract) (v : t.Concrete) (input : Source)
    (matchValue : t.Matches input a v)
    (components : ∀ item ∈ (t.installFacts before caller rhs a).integerArrays, item.componentBounds.Bounded) :
    Native.StorageType (t.installFacts before caller rhs a).cells := by
  cases t with
  | integer | boolean | metadata | text => exact typed
  | booleanArray item =>
    apply installTyped _ typed
    intro b member
    cases List.eq_of_mem_replicate member
    decide
  | integerArray item =>
    have target := components item (List.mem_append_right _ (List.mem_singleton_self _))
    apply installTyped _ typed
    intro b member
    obtain ⟨i, within, rfl⟩ := List.mem_iff_getElem.mp member
    have cell := (matchValue.2.fits i within).1
    simp only [WithinComponent, Interval.Bounded, InRange] at *
    omega

theorem StoredPrefix.componentTypes {file ctx state before} (stored : StoredPrefix file ctx state before) :
    ∀ item ∈ before.integerArrays, item.componentBounds.Bounded := by
  intro item member
  rw [← stored.scalars.arrays] at member
  exact (binding_component_valid (stored.arrays.environment.1.member_valid (mem_integerNames.mp member).1).2.1.1).1

end Silver.ScalarFunctions.Initializers
