module

public import Silver.ScalarWorkerApplicationArms
public import Silver.ScalarControlApplicationFullScan

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.ApplicationScanReader.Full
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached ControlNative
open ApplicationPackages ApplicationPackageBodies ControlNative.Application
open ControlNative.Ordinary (OriginalBody)

/-- The child is reached only after its caller advances inside this unit. -/
def Children {file} (w : PhysicalWorkers) (p : OriginalBody file) (scope : Ordinary.Scope) (start : Nat) (child reference : ControlNative.Application.Tail) : Prop :=
  ∀ {before stop}, start < before.scan.position → PhysicalEntry w p scope before →
    child scope before stop true = reference scope before stop true

private structure EntryAt {file} (w : PhysicalWorkers) (p : OriginalBody file) (scope : Ordinary.Scope) (start : Nat)
    (value : ApplicationScan) : Prop where
  site : PhysicalEntry w p scope value
  later : start ≤ value.scan.position

private theorem EntryAt.keyword {file w p scope start value} (atSite : EntryAt (file := file) w p scope start value)
    (word : String) (nonempty : word.toList ≠ []) (present : fixedAfter scope.text value.scan.position word true ≠ 0) :
    EntryAt w p scope start (atPosition value (fixedAfter scope.text value.scan.position word true)) := by
  obtain ⟨entry, advanced⟩ := at_keyword atSite.site.entry word nonempty present
  exact ⟨{atSite.site with entry, states := atSite.site.states.forward (Nat.le_of_lt advanced)},
    Nat.le_trans atSite.later (Nat.le_of_lt advanced)⟩

private theorem read_arm {file : OriginalFile} {p : OriginalBody file} {scope start child reference} (lib : PhysicalLibrary)
    (lengths : Ordinary.PhysicalLengths p) (tails : Children lib.toPhysicalWorkers p scope start child reference)
    (state : Statement.Arms) (atSite : EntryAt lib.toPhysicalWorkers p scope start state.value) :
    readWith (condition lib.toPhysicalWorkers p) child scope state = readArm p reference scope state := by
  let s := atSite.site
  let raw := tested p scope state
  let positive := positiveScan p scope state
  let record := fun result : ApplicationScan => if result.scan.position = 0 then none else
    some (⟨result, state.yes, state.haveYes, raw.1.whenFalse, state.value.scan.position⟩ : Statement.ReadArm)
  have same : condition lib.toPhysicalWorkers p scope state.value.scan.position state.value.scan.facts = raw :=
    guard_from_frame p scope state.value.scan.facts s.workers s.entry.model lengths _ s.entry.started s.entry.bounded
  unfold readWith
  dsimp only
  rw [same]
  change (if raw.1.after = 0 then none else if positive.scan.position ≤ state.value.scan.position then none else
    record (child scope positive .arm true)) =
    (if raw.1.after = 0 then none else if positive.scan.position ≤ state.value.scan.position then none else
    record (reference scope positive .arm true))
  split
  · rfl
  rename_i present
  split
  · rfl
  rename_i moved
  have advance := Nat.lt_of_not_ge moved
  have entry := (guard_frames s.place s.entry present advance).1
  have flow := (Ordinary.guardNativeFlows s.entry lengths s.workers _ s.entry.started s.entry.bounded).1
  exact congrArg record (tails (Nat.lt_of_le_of_lt atSite.later advance)
    {s with entry, states := s.states.forward (Nat.le_of_lt advance), flow})

private theorem next_arm {file p scope start state reference} (lib : PhysicalLibrary) (lengths : Ordinary.PhysicalLengths p)
    (sound : FullTailSound lib.toPhysicalWorkers p reference scope)
    (ready : EntryAt (file := file) lib.toPhysicalWorkers p scope start state.value) :
    match armStep p reference scope state with
    | .failed => True
    | .continued next | .finished next => EntryAt lib.toPhysicalWorkers p scope start next.value := by
  cases read : readArm p reference scope state with
  | none => simp only [armStep, read]
  | some item =>
    simp only [armStep, read]
    have visited := visit read
    let s := ready.site
    obtain ⟨_, frame, yes, flow⟩ := full_visit visited s lengths sound
    let neg := negativeScan item
    have forward := Nat.le_trans (Nat.le_of_lt visited.advances) yes.forward
    have no : EntryAt lib.toPhysicalWorkers p scope start neg :=
      ⟨{s with
          entry := frame.otherwise neg rfl yes.ready.entry.started yes.ready.entry.bounded
          states := s.states.forward forward
          flow := flow}, Nat.le_trans ready.later forward⟩
    cases exit : exitArm scope item with
    | failed => trivial
    | finished next => rw [(exit_done exit).2]; exact no
    | continued next =>
      obtain ⟨advanced, selected⟩ := exit_continued exit
      rw [selected]
      exact no.keyword "elsif" (by decide) (Nat.ne_of_gt (Nat.zero_lt_of_lt advanced))

private theorem iterations {file : OriginalFile} {p : OriginalBody file} {scope start child reference} (lib : PhysicalLibrary)
    (lengths : Ordinary.PhysicalLengths p) (tails : Children lib.toPhysicalWorkers p scope start child reference)
    (sound : FullTailSound lib.toPhysicalWorkers p reference scope)
    (n : Nat) (state : Statement.Arms) (ready : EntryAt lib.toPhysicalWorkers p scope start state.value) :
    let actual := stepWith (condition lib.toPhysicalWorkers p) child scope
    let reference := armStep p reference scope
    Statement.armsFuel actual n state = Statement.armsFuel reference n state ∧
      ∀ finish, Statement.armsFuel reference n state = some (some finish) →
        EntryAt lib.toPhysicalWorkers p scope start finish.value := by
  induction n generalizing state with
  | zero => exact ⟨rfl, fun _ impossible => by cases impossible⟩
  | succ n ih =>
    have step : stepWith (condition lib.toPhysicalWorkers p) child scope state = armStep p reference scope state := by
      unfold stepWith armStep
      rw [read_arm lib lengths tails state ready]
      cases readArm p reference scope state <;> rfl
    have legal := next_arm lib lengths sound ready
    dsimp only
    simp only [Statement.armsFuel, step]
    cases action : armStep p reference scope state with
    | failed => exact ⟨rfl, fun _ impossible => by cases impossible⟩
    | finished next =>
      rw [action] at legal
      exact ⟨rfl, fun _ equal => by cases equal; exact legal⟩
    | continued next =>
      rw [action] at legal
      exact ih next legal

theorem conditional_equal {file : OriginalFile} {p : OriginalBody file} {scope child reference before}
    (lib : PhysicalLibrary) (lengths : Ordinary.PhysicalLengths p)
    (s : PhysicalEntry lib.toPhysicalWorkers p scope before)
    (tails : Children lib.toPhysicalWorkers p scope before.scan.position child reference)
    (sound : FullTailSound lib.toPhysicalWorkers p reference scope)
    (opened : Keyword.conditional.after scope before ≠ 0) :
    conditional lib.toPhysicalWorkers p child scope before = Application.conditional p reference scope before := by
  let first := firstArm scope before
  let fuel := scope.text.length + 1 - first.value.scan.position + 1
  have atStart : EntryAt lib.toPhysicalWorkers p scope before.scan.position before := ⟨s, Nat.le_refl _⟩
  have begun : EntryAt lib.toPhysicalWorkers p scope before.scan.position first.value := atStart.keyword "if" (by decide) opened
  have proof := iterations lib lengths tails sound fuel first begun
  unfold conditional Application.conditional
  dsimp only
  rw [proof.1]
  cases result : Statement.armsFuel (armStep p reference scope) fuel first with
  | none => rfl
  | some out =>
    cases out with
    | none => rfl
    | some next =>
      have atEnd := proof.2 next result
      have other : elseBranch child scope next = elseBranch reference scope next := by
        unfold elseBranch
        dsimp only
        split
        · rename_i present
          obtain ⟨entered, advanced⟩ := at_keyword atEnd.site.entry "else" (by decide) present
          exact tails (Nat.lt_of_le_of_lt atEnd.later advanced)
            {atEnd.site with entry := entered, states := atEnd.site.states.forward (Nat.le_of_lt advanced)}
        · rfl
      let finish := fun branch : ApplicationScan =>
        if branch.scan.position = 0 then Basic.invalid before else
        validate scope before (Ordinary.close scope.text (Ordinary.withFacts branch (branch.scan.facts.join next.yes)) "if")
      exact congrArg finish other

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.ApplicationScanReader.Full
