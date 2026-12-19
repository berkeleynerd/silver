module

public import Silver.ScalarWorkerSafety

@[expose] public section

/-! A schedule witness for the alternating commands in the #422 experiment.
These are the resolved scalar operations. Original-unit recognition and the
source-to-interpreter connection are separate from this execution witness. -/
namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Example
open ScalarFunctions (Frame Value ArgumentsFit)
open ScalarFunctions.Occurrence.Mixed.PackageBody (Body)
open ScalarProcedures (World Return)

def pending : StateDeclaration := ⟨.boolean 1, .boolean, .boolean false⟩
def code : StateDeclaration := ⟨.integer 2, integer, .integer 102⟩
def owner : StateDeclaration := ⟨.integer 3, .integer ⟨0, 2⟩, .integer 0⟩
def schema : StateSchema := [pending, code, owner]

def offer (f : Frame) : Frame :=
  if f.booleans 1 then f
  else writeCell (writeCell f (.integer 2) (.integer (if f.integers 2 = 101 then 102 else 101)))
    (.boolean 1) (.boolean true)

def receive (f : Frame) : Frame := writeCell f (.boolean 1) (.boolean false)

def claim (f : Frame) (args : List Value) : Frame :=
  match args with
  | [.integer player] =>
    if f.integers 3 = 0 ∧ 1 ≤ player ∧ player ≤ 2
    then writeCell f (.integer 3) (.integer player)
    else f
  | _ => f

def feedBody : Body :=
  ⟨.procedure feedSignature, ⟨[.boolean 1, .integer 2], [.integer 2, .boolean 1]⟩, ⟨false, false⟩,
    fun _ f _ => some (offer f, Return.empty)⟩
def takeBody : Body :=
  ⟨.procedure takeSignature, ⟨[.integer 2], [.boolean 1]⟩, ⟨false, false⟩,
    fun _ f _ => some (receive f, ⟨[.integer (f.integers 2)], []⟩)⟩
def publishBody : Body :=
  ⟨.procedure publishSignature, ⟨[.integer 3], [.integer 3]⟩, ⟨false, false⟩,
    fun _ f args => some (claim f args, Return.empty)⟩

/-- The mutable result is local 1. Its immutable formal follows at 2.
The second source arm is the conditional in the first false branch. -/
def decode : ScalarFunctions.Definition :=
  ⟨computeSignature, [⟨.literal 0, .full, true⟩], [], [], [],
    [.choice (.scalarCompare .eq (.name 2) (.literal 101))
      [.scalarAssign ⟨1, .literal 1, .full⟩]
      [.choice (.scalarCompare .eq (.name 2) (.literal 102))
        [.scalarAssign ⟨1, .literal 2, .full⟩] []]], .integer (.name 1)⟩

def program (workerFirst : Bool) : Program :=
  ⟨schema, [feedBody, takeBody, publishBody], 1, .ofDefinition decode, workerFirst⟩

private theorem valid : schema.Valid := by
  refine ⟨by simp [schema, pending, code, owner], ?_⟩
  intro cell member
  simp only [schema, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨by decide, True.intro, True.intro, True.intro⟩
  · exact ⟨by decide, True.intro, ⟨by decide, by decide⟩, show Integer.InRange 102 from by decide⟩
  · exact ⟨by decide, True.intro, ⟨by decide, by decide⟩,
      show (⟨0, 2⟩ : Integer.Interval).Contains 0 from by decide⟩

private theorem fits (f : Frame) :
    schema.Fits f ↔ Integer.InRange (f.integers 2) ∧ 0 ≤ f.integers 3 ∧ f.integers 3 ≤ 2 := by
  constructor
  · exact fun fit => ⟨fit code (by simp [schema]), fit owner (by simp [schema])⟩
  · intro values cell member
    simp only [schema, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact True.intro
    · exact values.1
    · exact values.2

private theorem feed : CheckedAction schema feedBody := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro world _ f fit _ _
    refine ⟨offer f, Return.empty, rfl, ?_,
      True.intro, by simp [Return.empty], (fun _ _ _ member => nomatch member), by simp [feedBody]⟩
    unfold offer
    split
    · exact fit
    · apply (fits _).mpr
      refine ⟨?_, ((fits _).mp fit).2⟩
      change Integer.InRange (if f.integers 2 = 101 then 102 else 101)
      split <;> decide
  · intro _ f _ out result ran
    cases Option.some.inj ran
    intro cell outside
    simp [feedBody] at outside
    unfold offer
    split
    · rfl
    · rw [readCell_write_other outside.2, readCell_write_other outside.1]
  · intro _ _ left right _ _ _ _ same a av b bv first second
    cases Option.some.inj first
    cases Option.some.inj second
    refine ⟨rfl, ?_⟩
    have flag : right.booleans 1 = left.booleans 1 :=
      Value.boolean.inj (same (.boolean 1) (by simp [feedBody, Effects.cells]))
    have value : right.integers 2 = left.integers 2 :=
      Value.integer.inj (same (.integer 2) (by simp [feedBody, Effects.cells]))
    unfold offer
    rw [flag, value]
    split
    · exact same
    · exact (same.write _ _).write _ _
  · simp [Effects.CoveredBy, Effects.Captures, feedBody, schema, pending, code, owner] <;> grind
  · intro _ _ _ _ _ ran
    cases Option.some.inj ran
    rfl
  · simp [feedBody]

private theorem take : CheckedAction schema takeBody := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro world _ f fit _ _
    have holds := (fits f).mp fit
    exact ⟨receive f, ⟨[.integer (f.integers 2)], []⟩, rfl, (fits _).mpr holds,
      ⟨holds.1, True.intro⟩, by simp,
      (fun _ _ _ member => nomatch member), by simp [takeBody]⟩
  · intro _ f _ out result ran
    cases Option.some.inj ran
    exact changesOnly_write _ _ _
  · intro _ _ left right _ _ _ _ same a av b bv first second
    cases Option.some.inj first
    cases Option.some.inj second
    have value : right.integers 2 = left.integers 2 :=
      Value.integer.inj (same (.integer 2) (by simp [takeBody, Effects.cells]))
    exact ⟨by rw [value], same.write _ _⟩
  · simp [Effects.CoveredBy, Effects.Captures, takeBody, schema, pending, code, owner] <;> grind
  · intro _ _ _ _ _ ran
    cases Option.some.inj ran
    rfl
  · simp [takeBody]

private theorem publish : CheckedAction schema publishBody := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro world _ f fit args _
    refine ⟨claim f args, Return.empty, rfl, ?_,
      True.intro, by simp [Return.empty], (fun _ _ _ member => nomatch member), by simp [publishBody]⟩
    unfold claim
    split
    · split
      · rename_i guard
        exact (fits _).mpr ⟨((fits _).mp fit).1, Int.le_trans (by decide : (0 : Int) ≤ 1) guard.2.1, guard.2.2⟩
      · exact fit
    · exact fit
  · intro _ f args out result ran
    cases Option.some.inj ran
    unfold claim
    split
    · split
      · exact changesOnly_write _ _ _
      · exact changesOnly_refl _ _
    · exact changesOnly_refl _ _
  · intro _ _ left right _ _ args _ same a av b bv first second
    cases Option.some.inj first
    cases Option.some.inj second
    refine ⟨rfl, ?_⟩
    have value : right.integers 3 = left.integers 3 :=
      Value.integer.inj (same (.integer 3) (by simp [publishBody, Effects.cells]))
    unfold claim
    split
    · rw [value]
      split
      · exact same.write _ _
      · exact same
    · exact same
  · simp [Effects.CoveredBy, Effects.Captures, publishBody, schema, pending, code, owner] <;> grind
  · intro _ _ _ _ _ ran
    cases Option.some.inj ran
    rfl
  · simp [publishBody]

theorem checked (workerFirst : Bool) : (program workerFirst).Checked := by
  refine ⟨valid, ?_, ⟨false, List.mem_cons_self⟩, ⟨feedBody, rfl, rfl⟩, ⟨takeBody, rfl, rfl⟩,
    ⟨publishBody, rfl, rfl⟩, rfl, ?_⟩
  · intro id body found
    obtain ⟨lo, hi⟩ := lookupRoutine_before found
    change id ≤ 3 at hi
    have slots : id = 1 ∨ id = 2 ∨ id = 3 := by omega
    rcases slots with rfl | rfl | rfl
    · cases Option.some.inj found
      exact feed
    · cases Option.some.inj found
      exact take
    · cases Option.some.inj found
      exact publish
  · apply Computation.definition_checked
    change decode.Checked []
    refine ⟨⟨?_, True.intro, ?_, True.intro, by decide +kernel⟩,
      Option.isSome_iff_exists.mp (by decide +kernel)⟩
    · have validInteger : integer.Valid := ⟨by decide, by decide⟩
      exact ⟨fun domain member => (List.mem_singleton.mp member).symm ▸ validInteger,
        validInteger, True.intro⟩
    · simp [decode, Predicate.StatementsWellFormed, Predicate.Statement.WellFormed,
        Predicate.Condition.Grammatical, Predicate.Condition.Readable]

private theorem evaluates (workerFirst : Bool) {x y : Int} (fit : Integer.InRange x)
    (result : decode.checkedExecute .empty [.integer x] = some (.integer y)) :
    (program workerFirst).Evaluates x y := by
  obtain ⟨z, ran, _⟩ := (checked workerFirst).evaluation fit
  simp only [Program.Evaluates, program, Computation.ofDefinition, result, Option.map_some] at ran ⊢
  have outputs := congrArg ScalarProcedures.Return.outputs (Option.some.inj ran)
  cases Value.integer.inj (List.cons.inj outputs).1
  exact ran

theorem decode101 (workerFirst : Bool) : (program workerFirst).Evaluates 101 1 :=
  evaluates workerFirst (by decide) (by decide +kernel)

theorem decode102 (workerFirst : Bool) : (program workerFirst).Evaluates 102 2 :=
  evaluates workerFirst (by decide) (by decide +kernel)

end Silver.Packages.ProtectedObjects.ScalarWorkers.Example
