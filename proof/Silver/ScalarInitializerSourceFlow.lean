module

public import Silver.ScalarInitializerCellIntervals
public import Silver.PredicateConditionAdmission
public import Silver.ApplicationPackageFlowJoins

@[expose] public section

namespace Silver.ArrayBindings

private theorem ValidTable.stored_iff_first {text : Source} {names : Table} (valid : ValidTable text names)
    (i : Nat) (within : i < names.items.length) :
    (binding names.items (i + 1)).viewSlot = 0 ↔ (binding names.items 1).viewSlot = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have row := valid.2.2 (i + 1) (List.mem_range.mpr within)
    exact (row.2.2.2.2 (by omega)).1.trans (ih (by omega))

/-- Native metadata checks the same stored/symbolic mode on every adjacent
pair in the active prefix. A successful lookup thus determines the mode of
every active entry, independently of the contents of the physical pool. -/
theorem ValidTable.stored_iff {text : Source} {names : Table} (valid : ValidTable text names)
    {a b : Binding} (left : a ∈ names.items) (right : b ∈ names.items) :
    a.viewSlot = 0 ↔ b.viewSlot = 0 := by
  have first (item : Binding) (member : item ∈ names.items) :
      item.viewSlot = 0 ↔ (binding names.items 1).viewSlot = 0 := by
    obtain ⟨i, bound, same⟩ := List.mem_iff_getElem.mp member
    simpa only [binding, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem bound, Option.getD_some, same] using valid.stored_iff_first i bound
  exact (first a left).trans (first b right).symm

theorem ValidTable.viewElaborating_at {text : Source} {names : Table} (valid : ValidTable text names)
    {item : Binding} (member : item ∈ names.items) (elaborating : Bool) :
    viewElaborating names.items elaborating = (elaborating && decide (item.viewSlot = 0)) := by
  by_cases stored : item.viewSlot = 0
  · rw [viewElaborating_stored (fun other present => (valid.stored_iff present member).mpr stored)]
    simp [stored]
  · rw [viewElaborating_formal member stored]; simp [stored]

namespace InitializerCells
open Integer

/-- Semantic addresses above the scalar prefix refer to the physical pool
only for stored Integer arrays during elaboration. Boolean aggregate slots
are reserved in that same pool and absent from this Integer projection. -/
def projectRanges (names : Metadata) (cells : Storage) (elaborating : Bool) (scalars : Ranges) : Ranges :=
  let active := integerNames (viewNames names)
  fun cell => if covers active cell then some (if viewElaborating names elaborating then
    cellBounds (cells (cell - scalarLimit)) else componentRange active cell) else scalars cell

theorem projectRanges_singletons (names : Metadata) (values : Initials) (elaborating : Bool) (scalars : Ranges) :
    projectRanges names (ofList (values.map Interval.singleton)) elaborating scalars =
      viewRanges names values elaborating scalars := by
  funext cell
  simp only [projectRanges, viewRanges, integerRanges, ranges, ofList_singletons]

theorem projectRanges_fallback {names : Metadata} (cells : Storage) {elaborating : Bool}
    (fallback : viewElaborating names elaborating = false) (scalars : Ranges) :
    projectRanges names cells elaborating scalars = viewRanges names [] false scalars := by
  funext cell
  have body : viewElaborating names false = false := rfl
  simp only [projectRanges, viewRanges, integerRanges, ranges, fallback, body, Bool.false_eq_true, ↓reduceIte]

theorem projectRanges_scalar (names : Metadata) (cells : Storage) (elaborating : Bool) (scalars : Ranges)
    {index : Nat} (low : index ≤ scalarLimit) : projectRanges names cells elaborating scalars index = scalars index := by
  simp only [projectRanges, covers_scalar _ low, Bool.false_eq_true, ↓reduceIte]

theorem projectRanges_put (names : Metadata) (cells : Storage) (elaborating : Bool) (scalars : Ranges)
    {index : Nat} (low : index ≤ scalarLimit) (bounds : Option Interval) :
    projectRanges names cells elaborating (put scalars index bounds) =
      put (projectRanges names cells elaborating scalars) index bounds := by
  funext cell
  by_cases same : cell = index
  · subst cell; simp only [projectRanges_scalar _ _ _ _ low, put, ↓reduceIte]
  · simp only [projectRanges, put, same, ↓reduceIte]

theorem projectRanges_join (names : Metadata) (cells : Storage) (elaborating : Bool) (left right : Ranges) :
    projectRanges names cells elaborating (left.join right) =
      (projectRanges names cells elaborating left).join (projectRanges names cells elaborating right) := by
  funext cell
  dsimp only [projectRanges, Ranges.join]
  split
  · split
    · simp [Interval.join, cellBounds_nonempty]
    · exact congrArg some (componentRange_join_self _ _).symm
  · rfl

theorem hullFrom_shift (cells : Storage) (first count : Nat) :
    hullFrom cells first (count + 1) = (cellBounds (cells first)).join (hullFrom cells (first + 1) count) := by
  induction count with
  | zero => simp [hullFrom, Interval.join, Interval.normalize, cellBounds_nonempty,
      show Interval.empty.isEmpty = true by decide]
  | succ count ih =>
    rw [hullFrom, ih, Interval.join_assoc]
    simp only [hullFrom, show first + 1 + count = first + (count + 1) by omega]

/-- The semantic array scan folds the same physical cells in the opposite
association, including the empty prefix. No bound or allocation premise is
needed to identify the two folds. -/
theorem arraySpanRange_hull {ranges : Ranges} (cells : Storage) (address slot count : Nat)
    (selected : ∀ i, i < count → ranges (address + i) = some (cellBounds (cells (slot + i)))) :
    arraySpanRange ranges address count = some (hullFrom cells slot count) := by
  induction count generalizing address slot with
  | zero => rfl
  | succ count ih =>
    have first := selected 0 (by omega)
    simp only [Nat.add_zero] at first
    have tail := ih (address + 1) (slot + 1) (by
      intro i bound
      simpa only [show address + 1 + i = address + (i + 1) by omega,
        show slot + 1 + i = slot + (i + 1) by omega] using selected (i + 1) (by omega))
    simp only [arraySpanRange, first, Option.bind_some, tail, Option.map_some, hullFrom_shift cells slot count]

/-- Direct correspondence for the native element-table read on the entire
valid metadata domain. Only machine bounds on the selected physical window
are used, including for arbitrary inactive or partially installed cells. -/
theorem arrayReadRange_eq {text : Source} {names : Table} (valid : ValidTable text names) (cells : Storage)
    {target : Nat} (member : binding names.items target ∈ names.items)
    (kind : (binding names.items target).isBoolean = false) {indices : Interval}
    (inside : contains (binding names.items target) indices = true) (elaborating : Bool) (scalars : Ranges)
    (bounded : ∀ slot, 0 < slot → slot ≤ maxElements → (cells slot).Bounded) :
    arrayReadRange (projectRanges names.items cells elaborating scalars)
      (binding names.items target).viewDescriptor indices =
        some (readViewBounds names.items cells elaborating target indices) := by
  let item := binding names.items target
  have shape : ValidBinding item := (valid.member_valid member).2.1.1
  have bounds : indices.lower ≤ indices.upper ∧ item.bounds.lower ≤ indices.lower ∧
      indices.upper ≤ item.bounds.upper := by simpa only [contains, decide_eq_true_eq] using inside
  have checked : arrayIndexCheck item.viewDescriptor indices = true := by
    simp only [arrayIndexCheck, decide_eq_true_eq, Binding.viewDescriptor_bounds]
    exact ⟨Binding.viewDescriptor_valid shape, bounds⟩
  have policy := valid.viewElaborating_at member elaborating
  by_cases physical : (elaborating && decide (item.viewSlot = 0)) = true
  · obtain ⟨rfl, stored⟩ := Bool.and_eq_true_iff.mp physical
    have zero := of_decide_eq_true stored
    have allStored := fun (other : Binding) (present : other ∈ names.items) => (valid.stored_iff present member).mpr zero
    let read := projectRanges names.items cells true scalars
    let count := (indices.upper - indices.lower + 1).toNat
    let first := elementSlot item indices.lower
    let address := item.descriptor.address indices.lower
    have positive : 0 < count := by dsimp [count]; omega
    have semantic : arraySpanRange read address count = some (hullFrom cells first count) := by
      apply arraySpanRange_hull
      intro i bound
      have covered : covers (integerNames names.items) (address + i) = true := by
        apply (covers_iff _ _).mpr
        refine ⟨item, mem_integerNames.mpr ⟨member, kind⟩, ?_⟩
        simp only [ArrayDescriptor.ContainsCell, address, Binding.descriptor, ArrayDescriptor.address,
          ArrayDescriptor.length, count] at *; omega
      have slot : address + i - scalarLimit = first + i := by
        simp only [address, first, elementSlot, Binding.descriptor, ArrayDescriptor.address]; omega
      simp only [read, projectRanges, viewNames_stored allStored, viewElaborating_stored allStored,
        covered, ↓reduceIte, slot]
    have machine : (hullFrom cells first count).Bounded := by
      apply hullFrom_bounded
      intro i bound
      have capacity := shape.2.2.2.1
      have width := shape.2.2.2.2.1
      apply bounded <;> simp only [first, elementSlot, count] at * <;> omega
    have width : elementSlot item indices.upper + 1 - first = count := by
      simp only [first, count, elementSlot]; omega
    change arrayReadRange read item.viewDescriptor indices = some (readViewBounds names.items cells true target indices)
    rw [arrayReadRange, ite_eq_left checked, Binding.viewDescriptor_stored item zero]
    change (arraySpanRange read address count).bind _ = _
    rw [semantic]
    simp only [Option.bind_some, Integer.checked, hullFrom_nonempty _ _ _ positive,
      Bool.false_eq_true, ↓reduceIte, machine, accepted]
    change some (hullFrom cells first count) = some (readBounds names.items cells (true && decide (item.viewSlot = 0)) target indices)
    simp only [zero, decide_true, Bool.and_self, readBounds, ↓reduceIte]
    exact congrArg some (congrArg (hullFrom cells first) width.symm)
  · have mode : (elaborating && decide (item.viewSlot = 0)) = false := Bool.eq_false_iff.mpr physical
    rw [projectRanges_fallback cells (policy.trans mode)]
    have component := arrayReadRange_components checked (valid.view_componentRanges member kind scalars)
      (item.viewDescriptor_componentValid shape)
    simpa only [readViewBounds, show (elaborating && decide ((binding names.items target).viewSlot = 0)) = false from mode,
      readBounds, Bool.false_eq_true, ↓reduceIte, Binding.viewDescriptor_components] using component

def flow (context : Predicate.ParseContext) (facts : Predicate.ActiveFlow) (cells : Storage) : Predicate.Flow :=
  ⟨facts.path, projectRanges context.arrayNames cells context.elaborating facts.model.scalars⟩

@[simp] theorem flow_path (context : Predicate.ParseContext) (facts : Predicate.ActiveFlow) (cells : Storage) :
    (flow context facts cells).path = facts.path := rfl

theorem flow_singletons (context : Predicate.ParseContext) (facts : Predicate.ActiveFlow) (values : Initials) :
    flow context facts (ofList (values.map Interval.singleton)) = context.flow facts values := by
  simp only [flow, Predicate.ParseContext.flow, projectRanges_singletons]

theorem flow_join (context : Predicate.ParseContext) (left right : Predicate.ActiveFlow) (cells : Storage) :
    flow context (left.join right) cells = (flow context left cells).join (flow context right cells) := by
  have scalars := congrArg Predicate.Flow.scalars (Predicate.ActiveFlow.join_model left right)
  simp only [Predicate.Flow.join] at scalars
  simp only [flow, Predicate.Flow.join, scalars, projectRanges_join]
  rfl

theorem flow_refine (context : Predicate.ParseContext) (facts : Predicate.ActiveFlow) (cells : Storage)
    (index : Nat) (operator : Comparison) (threshold : Int) (truth : Bool) (low : index ≤ scalarLimit) :
    flow context (facts.refine index operator threshold truth) cells =
      ⟨facts.path, (flow context facts cells).scalars.refineName index operator threshold truth⟩ := by
  have scalars := congrArg Predicate.Flow.scalars (Predicate.ActiveFlow.refine_model facts index operator threshold truth)
  simp only at scalars
  simp only [flow, Predicate.ActiveFlow.refine_path, scalars]
  congr 1
  unfold Ranges.refineName
  rw [projectRanges_scalar _ _ _ _ low]
  cases facts.model.scalars index with
  | none => rfl
  | some bounds => exact projectRanges_put _ _ _ _ low _

@[simp] theorem flow_withPath (context : Predicate.ParseContext) (facts : Predicate.ActiveFlow) (cells : Storage)
    (path : PathFacts.Context) : flow context {facts with path} cells = {flow context facts cells with path} := rfl

theorem flow_initial (context : Predicate.ParseContext) (path : PathFacts.Context) (cells : Storage) :
    flow context (Predicate.ActiveFlow.initial context.scalarNames path) cells =
      ⟨path, projectRanges context.arrayNames cells context.elaborating (ScalarExpression.ranges context.scalarNames)⟩ := by
  simp only [flow, Predicate.ActiveFlow.initial_model]
  rfl

end InitializerCells
end Silver.ArrayBindings
