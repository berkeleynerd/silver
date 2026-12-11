module

public import Silver.PackageBindings

@[expose] public section

namespace Silver.ScalarReadEffects
open PackageBindings

/-- Defining declaration identity, including kind. No spelling or uniqueness
assumption is needed for the raw metadata helpers. -/
abbrev WatchedObject := Option (NameSpan × ScalarKind)

def stateMatches (item : StateDeclaration) (watch : WatchedObject) : Bool :=
  decide (watch = some (item.name, item.kind))

def privateStateOf (info : Metadata) (watch : WatchedObject) : Nat :=
  ((info.states.findIdx? (stateMatches · watch)).map (· + 1)).getD 0

theorem privateStateOf_absent (info : Metadata) : privateStateOf info none = 0 := by
  have missing : info.states.findIdx? (stateMatches · none) = none :=
    List.findIdx?_eq_none_iff.mpr (by intro item _; simp [stateMatches])
  simp only [privateStateOf, missing, Option.map_none, Option.getD_none]

/-- The complete native postcondition: an exact first match, or absence over
every active slot. Duplicate raw declarations retain first-match precedence. -/
theorem privateStateOf_spec (info : Metadata) (watch : WatchedObject) :
    privateStateOf info watch ≤ info.states.length ∧
      (if privateStateOf info watch = 0 then
        ∀ slot, 0 < slot → slot ≤ info.states.length → stateMatches (info.stateAt slot) watch = false
      else stateMatches (info.stateAt (privateStateOf info watch)) watch = true ∧
        ∀ slot, 0 < slot → slot < privateStateOf info watch → stateMatches (info.stateAt slot) watch = false) := by
  cases found : info.states.findIdx? (stateMatches · watch) with
  | none =>
      simp only [privateStateOf, found, Option.map_none, Option.getD_none, ↓reduceIte]
      refine ⟨Nat.zero_le _, ?_⟩
      intro slot positive bounded
      have within : slot - 1 < info.states.length := by omega
      have missing := List.findIdx?_eq_none_iff.mp found
      simpa only [Metadata.stateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem within,
        Option.getD_some] using missing info.states[slot - 1] (List.getElem_mem within)
  | some index =>
      obtain ⟨within, matched, earlier⟩ := List.findIdx?_eq_some_iff_getElem.mp found
      simp only [privateStateOf, found, Option.map_some, Option.getD_some, Nat.add_eq_zero_iff,
        Nat.one_ne_zero, and_false, ↓reduceIte]
      refine ⟨by omega, ?_, ?_⟩
      · simpa only [Metadata.stateAt, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem within, Option.getD_some] using matched
      · intro slot positive below
        have smaller : slot - 1 < index := by omega
        have bound : slot - 1 < info.states.length := Nat.lt_trans smaller within
        simpa only [Metadata.stateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bound,
          Option.getD_some, Bool.not_eq_true] using earlier (slot - 1) smaller

theorem privateStateOf_hit {info : Metadata} {watch : WatchedObject}
    (present : privateStateOf info watch ≠ 0) :
    watch = some ((info.stateAt (privateStateOf info watch)).name,
      (info.stateAt (privateStateOf info watch)).kind) := by
  have matched := (ite_eq_right present ▸ (privateStateOf_spec info watch).2).1
  exact of_decide_eq_true matched

theorem privateStateOf_same {info : Metadata} {left right : WatchedObject}
    (present : privateStateOf info left ≠ 0) :
    privateStateOf info left = privateStateOf info right ↔ left = right := by
  constructor
  · intro same
    have other : privateStateOf info right ≠ 0 := same ▸ present
    rw [privateStateOf_hit present, privateStateOf_hit other, same]
  · intro same; rw [same]

structure ReadEffect where
  stateReads : StateSet
  watchedObject : Bool
  queriesValidity : Bool
  directCallees : RoutineSet
  deriving DecidableEq, Repr

def noReads : ReadEffect := ⟨emptyStateSet, false, false, emptyRoutineSet⟩

def validityRead : ReadEffect := {noReads with queriesValidity := true}

def unionReads (left right : ReadEffect) : ReadEffect :=
  ⟨stateUnion left.stateReads right.stateReads, left.watchedObject || right.watchedObject,
    left.queriesValidity || right.queriesValidity, unionCallees left.directCallees right.directCallees⟩

def ReadEffect.withoutWatch (reads : ReadEffect) : ReadEffect :=
  {reads with watchedObject := false}

set_option maxRecDepth 4096 in
theorem withoutWatch_union (left right : ReadEffect) :
    (unionReads left right).withoutWatch = unionReads left.withoutWatch right.withoutWatch := rfl

/-- The one-based native routine index selects exactly one declaration. -/
def singleCallee : Nat → RoutineSet
  | 0 => emptyRoutineSet
  | index + 1 => emptyRoutineSet.set index true

def calleeReads (info : Metadata) (watch : WatchedObject) (callee : Nat) : ReadEffect :=
  let slot := privateStateOf info watch
  let mayRead := (info.routineAt callee).mayRead
  ⟨mayRead, decide (slot ≠ 0) && mayRead.get slot, false, singleCallee callee⟩

def objectRead (info : Metadata) (watch : WatchedObject) (definition : NameSpan)
    (kind : ScalarKind) (qualified : Bool) : ReadEffect :=
  if qualified then noReads else
    let object : WatchedObject := some (definition, kind)
    let slot := privateStateOf info object
    ⟨if slot = 0 then emptyStateSet else emptyStateSet.set (slot - 1) true,
      decide (watch = object), false, emptyRoutineSet⟩

@[simp] theorem objectRead_queriesValidity (info : Metadata) (watch : WatchedObject)
    (definition : NameSpan) (kind : ScalarKind) (qualified : Bool) :
    (objectRead info watch definition kind qualified).queriesValidity = false := by
  cases qualified <;> rfl

theorem objectRead_watch_independent (info : Metadata) (left right : WatchedObject)
    (definition : NameSpan) (kind : ScalarKind) (qualified : Bool) :
    (objectRead info left definition kind qualified).stateReads =
      (objectRead info right definition kind qualified).stateReads := by
  cases qualified <;> rfl

theorem objectRead_bit {info : Metadata} (capacity : info.states.length ≤ maxStates)
    (watch : WatchedObject) (definition : NameSpan) (kind : ScalarKind) (qualified : Bool)
    (slot : Nat) (positive : 0 < slot) (bounded : slot ≤ maxStates) :
    (objectRead info watch definition kind qualified).stateReads.get slot =
      (!qualified && decide (slot = privateStateOf info (some (definition, kind)))) := by
  have within : slot - 1 < maxStates := by omega
  cases qualified with
  | true => simp [objectRead, noReads, emptyStateSet, StateSet.get, List.getD_eq_getElem?_getD, within]
  | false =>
      simp only [objectRead, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
      split
      · rename_i missing
        simp [StateSet.get, emptyStateSet, List.getD_eq_getElem?_getD, within, missing, Nat.ne_of_gt positive]
      · rename_i present
        have foundBound := (privateStateOf_spec info (some (definition, kind))).1
        have foundWithin : privateStateOf info (some (definition, kind)) - 1 < maxStates := by omega
        by_cases same : slot = privateStateOf info (some (definition, kind))
        · subst slot
          simp [StateSet.get, emptyStateSet, List.getD_eq_getElem?_getD, foundWithin]
        · have different : slot - 1 ≠ privateStateOf info (some (definition, kind)) - 1 := by omega
          simp [StateSet.get, emptyStateSet, List.getD_eq_getElem?_getD,
            List.getElem_set_ne different.symm, within, same]

theorem objectRead_coherent {info : Metadata} (capacity : info.states.length ≤ maxStates)
    (watch : WatchedObject) (definition : NameSpan) (kind : ScalarKind) (qualified : Bool)
    (present : privateStateOf info watch ≠ 0) :
    (objectRead info watch definition kind qualified).watchedObject =
      (objectRead info watch definition kind qualified).stateReads.get (privateStateOf info watch) := by
  rw [objectRead_bit capacity watch definition kind qualified _ (Nat.pos_of_ne_zero present)
    (Nat.le_trans (privateStateOf_spec info watch).1 capacity)]
  simp only [privateStateOf_same present]
  cases qualified <;> rfl

theorem calleeReads_coherent {info : Metadata} (watch : WatchedObject) (callee : Nat)
    (present : privateStateOf info watch ≠ 0) :
    (calleeReads info watch callee).watchedObject = (info.routineAt callee).mayRead.get (privateStateOf info watch) := by
  simp [calleeReads, present]

/-- The native first-match postcondition determines the result uniquely, even
for raw tables containing duplicate names or zero-valued declaration spans. -/
theorem privateStateOf_unique (info : Metadata) (watch : WatchedObject) (result : Nat)
    (bound : result ≤ info.states.length)
    (post : if result = 0 then
      ∀ slot, 0 < slot → slot ≤ info.states.length → stateMatches (info.stateAt slot) watch = false
    else stateMatches (info.stateAt result) watch = true ∧
      ∀ slot, 0 < slot → slot < result → stateMatches (info.stateAt slot) watch = false) :
    result = privateStateOf info watch := by
  obtain ⟨foundBound, foundPost⟩ := privateStateOf_spec info watch
  by_cases zero : result = 0
  · subst result
    simp only [↓reduceIte] at post
    by_cases missing : privateStateOf info watch = 0
    · exact missing.symm
    · simp only [missing, ↓reduceIte] at foundPost
      have absent := post _ (Nat.pos_of_ne_zero missing) foundBound
      rw [foundPost.1] at absent
      contradiction
  · simp only [zero, ↓reduceIte] at post
    by_cases missing : privateStateOf info watch = 0
    · simp only [missing, ↓reduceIte] at foundPost
      have absent := foundPost _ (Nat.pos_of_ne_zero zero) bound
      rw [post.1] at absent
      contradiction
    · simp only [missing, ↓reduceIte] at foundPost
      rcases Nat.lt_trichotomy result (privateStateOf info watch) with below | same | above
      · have absent := foundPost.2 result (Nat.pos_of_ne_zero zero) below
        rw [post.1] at absent
        contradiction
      · exact same
      · have absent := post.2 _ (Nat.pos_of_ne_zero missing) above
        rw [foundPost.1] at absent
        contradiction

theorem unionReads_bit (left right : ReadEffect) (slot : Nat)
    (positive : 0 < slot) (bounded : slot ≤ maxStates) :
    (unionReads left right).stateReads.get slot =
      (left.stateReads.get slot || right.stateReads.get slot) := by
  have inside : slot - 1 < maxStates := by omega
  simp [unionReads, stateUnion, StateSet.get, List.getD_eq_getElem?_getD, inside]

@[simp] theorem emptyRoutineSet_length : emptyRoutineSet.length = maxRoutines := by
  simp [emptyRoutineSet]

theorem emptyRoutineSet_bit (slot : Nat) (positive : 0 < slot) (bounded : slot ≤ maxRoutines) :
    RoutineSet.get emptyRoutineSet slot = false := by
  have inside : slot - 1 < maxRoutines := by omega
  simp [emptyRoutineSet, RoutineSet.get, List.getD_eq_getElem?_getD, inside]

theorem unionReads_callee_bit (left right : ReadEffect) (slot : Nat)
    (positive : 0 < slot) (bounded : slot ≤ maxRoutines) :
    RoutineSet.get (unionReads left right).directCallees slot =
      (RoutineSet.get left.directCallees slot || RoutineSet.get right.directCallees slot) := by
  have inside : slot - 1 < maxRoutines := by omega
  simp [unionReads, unionCallees, RoutineSet.get, List.getD_eq_getElem?_getD, inside]

theorem calleeReads_callee_bit (info : Metadata) (watch : WatchedObject) (callee slot : Nat)
    (selected : 0 < callee) (fits : callee ≤ maxRoutines) (positive : 0 < slot) (bounded : slot ≤ maxRoutines) :
    RoutineSet.get (calleeReads info watch callee).directCallees slot = decide (slot = callee) := by
  cases callee with
  | zero => omega
  | succ index =>
    have inside : slot - 1 < maxRoutines := by omega
    have present : index < maxRoutines := by omega
    by_cases same : slot = index + 1
    · subst slot
      simp [calleeReads, singleCallee, emptyRoutineSet, RoutineSet.get, List.getD_eq_getElem?_getD, present]
    · have different : index ≠ slot - 1 := by omega
      simp [calleeReads, singleCallee, emptyRoutineSet, RoutineSet.get, List.getD_eq_getElem?_getD,
        List.getElem_set_ne different, inside, same]

@[simp] theorem objectRead_directCallees (info : Metadata) (watch : WatchedObject)
    (definition : NameSpan) (kind : ScalarKind) (qualified : Bool) :
    (objectRead info watch definition kind qualified).directCallees = emptyRoutineSet := by
  cases qualified <;> rfl

theorem unionReads_coherent {info : Metadata} {watch : WatchedObject}
    (capacity : info.states.length ≤ maxStates) (present : privateStateOf info watch ≠ 0)
    (left right : ReadEffect)
    (leftCoherent : left.watchedObject = left.stateReads.get (privateStateOf info watch))
    (rightCoherent : right.watchedObject = right.stateReads.get (privateStateOf info watch)) :
    (unionReads left right).watchedObject =
      (unionReads left right).stateReads.get (privateStateOf info watch) := by
  rw [unionReads_bit left right _ (Nat.pos_of_ne_zero present)
    (Nat.le_trans (privateStateOf_spec info watch).1 capacity)]
  change (left.watchedObject || right.watchedObject) = _
  rw [leftCoherent, rightCoherent]

theorem objectRead_within {info : Metadata} (capacity : info.states.length ≤ maxStates)
    (watch : WatchedObject) (definition : NameSpan) (kind : ScalarKind) (qualified : Bool) :
    within (objectRead info watch definition kind qualified).stateReads info.states.length = true := by
  apply List.all_eq_true.mpr
  intro index member
  have bounded : index + 1 ≤ maxStates := by have := List.mem_range.mp member; omega
  split
  · rename_i inactive
    rw [objectRead_bit capacity watch definition kind qualified _ (by omega) bounded]
    have foundBound := (privateStateOf_spec info (some (definition, kind))).1
    have different : index + 1 ≠ privateStateOf info (some (definition, kind)) := by omega
    simp [different]
  · rfl

/-- Every clause of Object_Read's complete native contract, over the entire
fixed-capacity state mask rather than just the active metadata prefix. -/
theorem objectRead_spec {info : Metadata} (capacity : info.states.length ≤ maxStates)
    (watch : WatchedObject) (definition : NameSpan) (kind : ScalarKind) (qualified : Bool) :
    within (objectRead info watch definition kind qualified).stateReads info.states.length = true ∧
    (∀ slot, 0 < slot → slot ≤ maxStates →
      (objectRead info watch definition kind qualified).stateReads.get slot =
        (!qualified && decide (slot = privateStateOf info (some (definition, kind))))) ∧
    (objectRead info watch definition kind qualified).watchedObject =
      (!qualified && decide (watch = some (definition, kind))) ∧
    (privateStateOf info watch ≠ 0 →
      (objectRead info watch definition kind qualified).watchedObject =
        (objectRead info watch definition kind qualified).stateReads.get (privateStateOf info watch)) := by
  refine ⟨objectRead_within capacity watch definition kind qualified,
    objectRead_bit capacity watch definition kind qualified, ?_,
    objectRead_coherent capacity watch definition kind qualified⟩
  cases qualified <;> simp [objectRead, noReads]

end Silver.ScalarReadEffects
