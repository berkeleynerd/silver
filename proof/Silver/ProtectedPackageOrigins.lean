module

public import Silver.ProtectedPackageCellFields
public import Silver.ProtectedPackageOrdinary

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose PackageBindings ApplicationPackageDeclarations ApplicationPackageNames

/-- The actual outer-loop steps preceding a protected declaration. -/
inductive PackagePrefix (reader : BooleanElaboration.Native.Reader) (text : Source) :
    SpecificationState → SpecificationState → Prop
  | here {state} : PackagePrefix reader text state state
  | next {state following last}
      (step : packageStep reader text state = .next following)
      (tail : PackagePrefix reader text following last) : PackagePrefix reader text state last

structure PrivatePrefix (reader : BooleanElaboration.Native.Reader) (text : Source)
    (initial : SpecificationState) (result : SpecificationResult) where
  before : SpecificationState
  after : SpecificationState
  path : PackagePrefix reader text initial before
  selected : packageWord text before.exports.position "protected" ≠ 0
  continued : packageStep reader text before = .next after
  accepted : (read reader text before.exports before.info).exports.position ≠ 0
  declaration : DeclarationHistory reader text before.exports before.info (read reader text before.exports before.info)
  preserved : CellHistory.fields result.info = CellHistory.fields (read reader text before.exports before.info).info

def PrivatePrefix.prepend {reader text initial following result}
    (witness : PrivatePrefix reader text following result)
    (step : packageStep reader text initial = .next following) : PrivatePrefix reader text initial result :=
  ⟨witness.before, witness.after, .next step witness.path, witness.selected, witness.continued,
    witness.accepted, witness.declaration, witness.preserved⟩

theorem PrivatePrefix.cells {reader text initial result} (witness : PrivatePrefix reader text initial result) :
    result.info.states = witness.declaration.objects.map ApplicationPackageBodies.stateDeclaration ∧
      ∀ object ∈ witness.declaration.objects,
        object.constantObject = false ∧ LiteralInPrefix reader text witness.declaration.privatePart object := by
  obtain ⟨cells, literals⟩ := witness.declaration.cells witness.accepted
  exact ⟨(congrArg CellHistory.Fields.states witness.preserved).trans cells, literals⟩

theorem PrivatePrefix.count {reader text initial result} (witness : PrivatePrefix reader text initial result) :
    result.info.protectedStateCount = result.info.states.length := by
  obtain ⟨_, _, _, _, _, count, _, _⟩ :=
    (read_post reader text witness.before.exports witness.before.info).2.2 witness.accepted
  have states := congrArg CellHistory.Fields.states witness.preserved
  exact ((congrArg CellHistory.Fields.count witness.preserved).trans count).trans
    (congrArg List.length states).symm

inductive PackageOrigin (reader : BooleanElaboration.Native.Reader) (text : Source)
    (initial : SpecificationState) (result : SpecificationResult)
  | ordinary (owner : result.info.protectedObject = {}) (empty : result.info.states = [])
  | declared (witness : PrivatePrefix reader text initial result)

private theorem ready_fields {reader text state finalState}
    (step : packageStep reader text state = .ready finalState) :
    CellHistory.fields finalState.info = CellHistory.fields state.info := by
  dsimp only [packageStep] at step
  split at step
  · cases step
    rfl
  · split at step
    · dsimp only [protectedItem] at step
      split at step
      · contradiction
      · dsimp only [continueSpecification] at step
        split at step <;> contradiction
    · split at step
      · contradiction
      · have same := (CellHistory.ordinary reader text state).1
        rw [step] at same
        exact same

theorem packageLoop_origin (reader : BooleanElaboration.Native.Reader) (text : Source)
    (state : SpecificationState) (owner : state.info.protectedObject = {}) (empty : state.info.states = [])
    (accepted : (packageLoop reader text state).exports.position ≠ 0) :
    Nonempty (PackageOrigin reader text state (packageLoop reader text state)) := by
  cases step : packageStep reader text state with
  | returned result =>
    have stopped : packageLoop reader text state = result := by rw [packageLoop, step]
    rw [stopped] at accepted
    have rejected := CellHistory.step_rejected reader text state
    rw [step] at rejected
    exact False.elim (accepted rejected)
  | ready finalState =>
    have stopped : packageLoop reader text state =
        finishSpecification (modelSpecificationCalls reader) text finalState := by rw [packageLoop, step]
    rw [stopped]
    have same := (CellHistory.finish reader text finalState).trans (ready_fields step)
    exact ⟨.ordinary ((congrArg CellHistory.Fields.owner same).trans owner)
      ((congrArg CellHistory.Fields.states same).trans empty)⟩
  | next following =>
    have continued : packageLoop reader text state = packageLoop reader text following := by
      rw [packageLoop, step]
    rw [continued] at accepted ⊢
    by_cases selected : packageWord text state.exports.position "protected" ≠ 0
    · obtain ⟨_, declared, info⟩ := CellHistory.protected_next selected step
      obtain ⟨history⟩ := declaration_history reader text state.exports state.info declared
      have present := ((read_post reader text state.exports state.info).2.2 declared).2.2.2.1
      have followingOwned : following.info.protectedObject ≠ {} := by
        rw [info]
        exact present
      have same := (CellHistory.owned_loop reader text following followingOwned accepted).trans
        (congrArg CellHistory.fields info)
      exact ⟨.declared ⟨state, following, .here, selected, step, declared, history, same⟩⟩
    · have absent : packageWord text state.exports.position "protected" = 0 := by omega
      have same := CellHistory.unprotected_step reader text state absent
      rw [step] at same
      have followingOwner := (congrArg CellHistory.Fields.owner same).trans owner
      have followingEmpty := (congrArg CellHistory.Fields.states same).trans empty
      obtain ⟨origin⟩ := packageLoop_origin reader text following followingOwner followingEmpty accepted
      cases origin with
      | ordinary owner empty => exact ⟨.ordinary owner empty⟩
      | declared witness => exact ⟨.declared (witness.prepend step)⟩
termination_by text.length + 1 - state.exports.position
decreasing_by
  obtain ⟨advance, bound⟩ := package_step_progress (reader := reader) (text := text) (state := state) ‹_›
  omega

/-- A complete accepted specification history either retains the ordinary
package case or identifies the original private declaration and its cell prefix. -/
structure PackageHistory (reader : BooleanElaboration.Native.Reader) (text : Source)
    (info : Metadata) (result : SpecificationResult) where
  entry : SpecificationState
  entered : specificationStart (modelSpecificationCalls reader) text info = .loop entry
  evaluated : packageLoop reader text entry = result
  origin : PackageOrigin reader text entry result

private def startInfo : SpecificationStart → Metadata
  | .returned result => result.info
  | .loop state => state.info

private def startInvalid : SpecificationStart → Prop
  | .returned result => result.exports.position = 0
  | .loop _ => True

private theorem start_fields (calls : SpecificationCalls) (text : Source) (info : Metadata) :
    let started := specificationStart calls text info
    CellHistory.fields (startInfo started) = CellHistory.fields info ∧ startInvalid started := by
  dsimp only [specificationStart]
  split
  · exact ⟨rfl, rfl⟩
  · split
    · rename_i zero
      exact ⟨rfl, zero⟩
    · exact ⟨rfl, trivial⟩

theorem readPackage_history (reader : BooleanElaboration.Native.Reader) (text : Source) (info : Metadata)
    (owner : info.protectedObject = {}) (empty : info.states = [])
    (accepted : (readPackage reader text info).exports.position ≠ 0) :
    Nonempty (PackageHistory reader text info (readPackage reader text info)) := by
  have started := start_fields (modelSpecificationCalls reader) text info
  cases entry : specificationStart (modelSpecificationCalls reader) text info with
  | returned result =>
    have stopped : readPackage reader text info = result := by rw [readPackage, entry]
    rw [stopped] at accepted
    rw [entry] at started
    exact False.elim (accepted started.2)
  | loop state =>
    have entered : readPackage reader text info = packageLoop reader text state := by rw [readPackage, entry]
    rw [entered] at accepted ⊢
    rw [entry] at started
    have stateOwner := (congrArg CellHistory.Fields.owner started.1).trans owner
    have stateEmpty := (congrArg CellHistory.Fields.states started.1).trans empty
    obtain ⟨origin⟩ := packageLoop_origin reader text state stateOwner stateEmpty accepted
    exact ⟨⟨state, entry, rfl, origin⟩⟩

end Silver.Packages.ProtectedObjects.Specification
