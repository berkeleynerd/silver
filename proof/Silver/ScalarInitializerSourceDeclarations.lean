module

public import Silver.ScalarInitializerSourceFlow
public import Silver.ScalarInitializerOriginalComponents

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Integer ArrayBindings ArrayBindings.InitializerCells

def capturedCell (names : Metadata) (cells : Storage) (seed : Ranges) (cell : Nat) : Option Interval :=
  if covers names cell then some (cellBounds (cells (cell - scalarLimit))) else seed cell

/-- The ordered declaration pass captures exactly the named Integer segment
in the physical initializer table. Other high addresses retain their entry
facts, which may include symbolic array formals. -/
structure CapturedPrefix (seed : Ranges) (facts : Facts) : Prop where
  stored : ∀ item ∈ facts.integerArrays, item.viewSlot = 0 ∧ item.isBoolean = false
  high : ∀ cell, scalarLimit < cell → facts.captured cell = capturedCell facts.integerArrays facts.cells seed cell

theorem initial_capturedPrefix (captured body : Ranges) (analysis : Analysis) (booleans : Boolean.Analysis) :
    CapturedPrefix captured (initialFacts captured body analysis booleans) := by
  exact ⟨(fun _ h => by cases h), fun _ _ => rfl⟩

private theorem occupied_cell {facts : Facts} {args : Inputs} {stores : Stores} (fit : facts.Fits args stores)
    {cell : Nat} (covered : covers facts.integerArrays cell = true) : cell - scalarLimit ≤ facts.used := by
  obtain ⟨item, member, inside⟩ := (covers_iff _ _).mp covered
  have used := fit.allocated item member
  change scalarLimit + 1 + item.offset ≤ cell ∧ cell < scalarLimit + 1 + item.offset + item.descriptor.length at inside
  omega

/-- In a stored native frame, scalar slots end at scalarLimit. Package
routine-local byte identities use a different layout and need no such cap. -/
def Target.StoredScalarSlot : Target → Prop
  | .integer i _ _ => i ≤ scalarLimit
  | _ => True

/-- The data written by an Integer aggregate and the intervals of its
concrete semantic addresses advance together. Boolean aggregates reserve
physical slots without creating Integer addresses. -/
theorem CapturedPrefix.step {seed : Ranges} {before : Facts} {args : Inputs} {stores : Stores}
    (prior : CapturedPrefix seed before) (fitting : before.Fits args stores) (caller : Caller)
    (t : Target) (rhs : t.Operand) (a : t.Abstract) (v : t.Concrete)
    (placed : t.Placed before rhs) (slot : t.StoredScalarSlot) (matchValue : t.Matches args.input a v) :
    CapturedPrefix seed (t.installFacts before caller rhs a) := by
  cases t with
  | integer index mutable domain =>
    refine ⟨prior.stored, ?_⟩
    intro cell above
    simp only [Target.installFacts]
    have different : cell ≠ index := by change index ≤ scalarLimit at slot; omega
    simpa only [put, different, ↓reduceIte] using prior.high cell above
  | boolean | text | metadata => exact ⟨prior.stored, prior.high⟩
  | booleanArray item =>
    refine ⟨prior.stored, ?_⟩
    intro cell above
    simp only [Target.installFacts]
    rw [prior.high cell above]
    unfold capturedCell
    cases covered : covers before.integerArrays cell with
    | true =>
      have used := occupied_cell fitting covered
      have start := placed.2.2.1
      rw [install_outside before.cells item.offset _ (Or.inl (by omega : cell - scalarLimit ≤ item.offset))]
    | false => simp only [Bool.false_eq_true, ↓reduceIte]
  | integerArray item =>
    obtain ⟨kind, stored, start, _, _, _⟩ := placed
    obtain ⟨width, segment⟩ := matchValue
    change List Interval at a
    constructor
    · intro old member
      rcases List.mem_append.mp member with previous | last
      · exact prior.stored old previous
      · cases List.mem_singleton.mp last; exact ⟨stored, kind⟩
    · intro cell above
      simp only [Target.installFacts]
      by_cases inside : item.descriptor.ContainsCell cell
      · have covered := (covers_iff (before.integerArrays ++ [item]) cell).mpr ⟨item, by simp, inside⟩
        let i := cell - item.descriptor.base
        have location : item.descriptor.base + i = cell := by
          simp only [i, ArrayDescriptor.ContainsCell] at *; omega
        have bound : i < a.length := by simp only [i, ArrayDescriptor.ContainsCell] at *; omega
        have physical : item.offset + 1 + i = cell - scalarLimit := by
          simp only [Binding.descriptor] at location; omega
        have installed := installRanges_at before.captured before.cells item a i bound
        rw [location, physical] at installed
        have ordered := (segment.fits i bound).1.1
        have cellOrdered : (install before.cells item.offset a (cell - scalarLimit)).lower ≤
            (install before.cells item.offset a (cell - scalarLimit)).upper := by
          rw [← physical, install_at _ _ _ _ bound]; exact ordered
        simpa only [capturedCell, covered, ↓reduceIte, cellBounds_of_ordered cellOrdered] using installed
      · have outside : ¬(item.descriptor.base ≤ cell ∧ cell - item.descriptor.base < a.length) := by
          simp only [ArrayDescriptor.ContainsCell] at inside
          omega
        have same : covers (before.integerArrays ++ [item]) cell = covers before.integerArrays cell := by
          simp [covers, inside]
        simp only [installRanges, outside, ↓reduceIte, prior.high cell above, capturedCell, same]
        cases covered : covers before.integerArrays cell with
        | true =>
          have used := occupied_cell fitting covered
          rw [install_outside before.cells item.offset a (Or.inl (by omega : cell - scalarLimit ≤ item.offset))]
        | false => simp only [Bool.false_eq_true, ↓reduceIte]

theorem Trace.capturedPrefix {ctx : EntryContext} {args : Inputs} {seed : Ranges}
    {before final : Facts} {items : List Declaration} {start out : Stores}
    (trace : Trace ctx args before start items final out) (formed : Formed ctx before items)
    (slots : ∀ d ∈ items, d.target.StoredScalarSlot)
    (fitting : before.Fits args start) (prior : CapturedPrefix seed before) :
    CapturedPrefix seed final := by
  induction trace with
  | done => exact prior
  | @step before stores d rest final out a v admitted _ matchValue fits _ ih =>
    exact ih (formed.2.2 a admitted) (fun other h => slots other (List.mem_cons_of_mem _ h)) fits
      (prior.step fitting (d.scope.caller ctx before) d.target d.rhs a v formed.1.placed (slots d List.mem_cons_self) matchValue)

/-- Recover the complete captured range function from the parser's active
scalar prefix and its stored array cells. Above the scalar limit the parser
has no scalar entries. The entry seed may retain high domains at symbolic
formals when those are handled by the corresponding view projection. -/
theorem CapturedPrefix.stored_flow {ctx : Predicate.ParseContext} {active : Predicate.ActiveFlow}
    {facts : Facts} (captured : CapturedPrefix emptyRanges facts)
    (stored : ∀ item ∈ ctx.arrayNames, item.viewSlot = 0) (integers : integerNames ctx.arrayNames = facts.integerArrays)
    (elaborating : ctx.elaborating = true) (capacity : active.count ≤ scalarLimit)
    (scalars : ∀ index, index ≤ scalarLimit → active.model.scalars index = facts.captured index) :
    flow ctx active facts.cells = ⟨active.path, facts.captured⟩ := by
  apply congrArg (Predicate.Flow.mk active.path)
  funext cell
  by_cases low : cell ≤ scalarLimit
  · exact (projectRanges_scalar _ _ _ _ low).trans (scalars cell low)
  · have above : scalarLimit < cell := by omega
    have absent := Predicate.ActiveFlow.ranges_outside active.values cell (Or.inr (by
      change active.count < cell; omega))
    simp only [projectRanges, viewNames_stored stored, viewElaborating_stored stored, elaborating, integers,
      ↓reduceIte, Predicate.ActiveFlow.model, absent, captured.high cell above, capturedCell, emptyRanges]

theorem CapturedPrefix.stored_flow_fits {ctx : Predicate.ParseContext} {active : Predicate.ActiveFlow}
    {facts : Facts} {args : Inputs} {stores : Stores} (captured : CapturedPrefix emptyRanges facts)
    (fitting : facts.Fits args stores) (stored : ∀ item ∈ ctx.arrayNames, item.viewSlot = 0)
    (integers : integerNames ctx.arrayNames = facts.integerArrays) (elaborating : ctx.elaborating = true)
    (capacity : active.count ≤ scalarLimit)
    (scalars : ∀ index, index ≤ scalarLimit → active.model.scalars index = facts.captured index) :
    Fits (flow ctx active facts.cells).scalars stores.frame.integers := by
  rw [captured.stored_flow stored integers elaborating capacity scalars]
  exact fitting.captured

end Silver.ScalarFunctions.Initializers
