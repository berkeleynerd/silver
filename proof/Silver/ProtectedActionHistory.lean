module

public import Silver.ScalarCallPackageLibrary

@[expose] public section

namespace Silver.Packages.ProtectedObjects
open ScalarFunctions (Frame Value ArgumentsFit)
open ScalarProcedures (World Return)
open ScalarFunctions.Occurrence.Mixed.PackageBody (Body)

/-- The body installed at this slot runs on the actual incoming store. Its
capture-and-copy-back adapter is the one used by the package call machinery. -/
structure CheckedAction (schema : StateSchema) (body : Body) : Prop where
  sound : body.Sound schema
  writes : body.WriteFrame
  locality : body.LocalOn schema
  covered : body.effects.CoveredBy schema
  quiet : ∀ world globals args out result, body.run world globals args = some (out, result) →
    result.events = []
  readOnly : ∀ signature, body.signature = .function signature → body.effects.writes = []

/-- Protected completions precede ordinary body-private declarations. A
subsequently declared disjoint portion of the package store therefore stays
intact through every operation checked on the protected component prefix. -/
theorem CheckedAction.append_ordinary {components ordinary body}
    (action : CheckedAction components body)
    (unique : StateSchema.Valid (components ++ ordinary)) :
    CheckedAction (components ++ ordinary) body := by
  have parts := List.pairwise_append.mp (by
    simpa only [List.map_append] using unique.1 :
      ((components.map StateDeclaration.cell) ++ (ordinary.map StateDeclaration.cell)).Nodup)
  have restrict {frame : Frame} (fits : StateSchema.Fits (components ++ ordinary) frame) :
      components.Fits frame := fun d member => fits d (List.mem_append_left _ member)
  refine ⟨?_, action.writes, ?_, ?_, action.quiet, action.readOnly⟩
  · intro world permitted frame fits args typed
    obtain ⟨out, result, ran, privateFits, returned⟩ := action.sound world permitted frame (restrict fits) args typed
    refine ⟨out, result, ran, ?_, returned⟩
    intro d member
    rcases List.mem_append.mp member with privateMember | ordinaryMember
    · exact privateFits d privateMember
    · have outside : d.cell ∉ body.effects.writes := by
        intro written
        exact parts.2.2 d.cell (action.covered d.cell (Or.inr written)) d.cell
          (List.mem_map.mpr ⟨d, ordinaryMember, rfl⟩) rfl
      rw [action.writes world frame args out result ran d.cell outside]
      exact fits d (List.mem_append_right _ ordinaryMember)
  · intro world permitted left right leftFits rightFits
    exact action.locality world permitted left right (restrict leftFits) (restrict rightFits)
  · intro cell captured
    rw [List.map_append]
    exact List.mem_append_left _ (action.covered cell captured)

structure Request where
  identity : Nat
  arguments : List Value

/-- The caller has already evaluated the actuals. Each result records the
complete output tuple and the successor store of one action. -/
structure Observation where
  store : Frame
  returned : Return

structure ActionAt (schema : StateSchema) (world : World) (operations : List Body)
    (before : Frame) (request : Request) (observation : Observation) : Prop where
  performed : ∃ body, lookupRoutine operations request.identity = some body ∧
    body.run world before request.arguments = some (observation.store, observation.returned) ∧
    body.dispatch schema world before request.arguments = some (observation.store, observation.returned) ∧
    ArgumentsFit body.signature.outputTypes observation.returned.outputs ∧
    ChangesOnly body.effects.writes before observation.store ∧
    (∀ signature, body.signature = .function signature → observation.store = before)
  fits : schema.Fits observation.store
  quiet : observation.returned.events = []

def Request.Fits (operations : List Body) (request : Request) : Prop :=
  ∃ body, lookupRoutine operations request.identity = some body ∧
    ArgumentsFit body.signature.inputTypes request.arguments

theorem execute_action {schema operations world before request}
    (valid : StateSchema.Valid schema) (permitted : World.Fits world)
    (checked : ∀ id body, lookupRoutine operations id = some body → CheckedAction schema body)
    (fits : schema.Fits before) (arguments : Request.Fits operations request) :
    ∃ observation, ActionAt schema world operations before request observation := by
  obtain ⟨body, found, inputs⟩ := arguments
  have action := checked request.identity body found
  obtain ⟨out, result, dispatch, ran, outFits, resultFits⟩ :=
    body.dispatch_reached valid action.covered action.sound action.writes action.locality permitted fits inputs
  have written := action.writes world before request.arguments out result ran
  refine ⟨⟨out, result⟩, ⟨⟨body, found, ran, dispatch, resultFits.1, written, ?_⟩, outFits,
    action.quiet _ _ _ _ _ ran⟩⟩
  intro signature kind
  exact changesOnly_empty (action.readOnly signature kind ▸ written)

theorem ActionAt.deterministic {schema world operations before request first second}
    (left : ActionAt schema world operations before request first)
    (right : ActionAt schema world operations before request second) : first = second := by
  obtain ⟨body, found, ran, _⟩ := left.performed
  obtain ⟨other, sameSlot, otherRan, _⟩ := right.performed
  cases Option.some.inj (found.symm.trans sameSlot)
  have same := Option.some.inj (ran.symm.trans otherRan)
  cases first
  cases second
  cases same
  rfl

/-- The next selection consumes the preceding concrete store. There is no
shared snapshot across separate calls. The trace retains even read-only calls
and procedures whose tuple of output formals is empty. -/
inductive History (schema : StateSchema) (world : World) (operations : List Body) :
    Frame → List Request → List Observation → Frame → Prop
  | empty (before) : History schema world operations before [] [] before
  | call {before request observation requests observations final}
      (first : ActionAt schema world operations before request observation)
      (rest : History schema world operations observation.store requests observations final) :
      History schema world operations before (request :: requests) (observation :: observations) final

theorem finite_history {schema world operations before} (valid : StateSchema.Valid schema)
    (permitted : World.Fits world)
    (checked : ∀ id body, lookupRoutine operations id = some body → CheckedAction schema body)
    (fits : schema.Fits before) (requests : List Request)
    (typed : ∀ request ∈ requests, request.Fits operations) :
    ∃ observations final, History schema world operations before requests observations final ∧ schema.Fits final := by
  induction requests generalizing before with
  | nil => exact ⟨[], before, .empty before, fits⟩
  | cons request requests ih =>
    obtain ⟨observation, step⟩ := execute_action valid permitted checked fits (typed request List.mem_cons_self)
    obtain ⟨tail, final, rest, fit⟩ := ih step.fits (fun r member => typed r (List.mem_cons_of_mem _ member))
    exact ⟨observation :: tail, final, .call step rest, fit⟩

theorem History.actions_fit {schema world operations before requests observations final}
    (history : History schema world operations before requests observations final) :
    ∀ observation ∈ observations, schema.Fits observation.store ∧ observation.returned.events = [] := by
  induction history with
  | empty => simp
  | call first _ rest =>
    intro observation member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨first.fits, first.quiet⟩
    · exact rest observation later

/-- Ada permits two read-only actions to overlap. Running them in either order
from the same store yields the same two original results. -/
theorem readers_commute {schema world operations before a b first second}
    (one : ActionAt schema world operations before a first)
    (two : ActionAt schema world operations before b second)
    {left right ls rs} (leftSlot : lookupRoutine operations a.identity = some left)
    (rightSlot : lookupRoutine operations b.identity = some right)
    (leftKind : left.signature = .function ls) (rightKind : right.signature = .function rs) :
    History schema world operations before [a, b] [first, second] before ∧
    History schema world operations before [b, a] [second, first] before := by
  obtain ⟨_, selectedA, _, _, _, _, readA⟩ := one.performed
  obtain ⟨_, selectedB, _, _, _, _, readB⟩ := two.performed
  cases Option.some.inj (selectedA.symm.trans leftSlot)
  cases Option.some.inj (selectedB.symm.trans rightSlot)
  have aKeeps := readA _ leftKind
  have bKeeps := readB _ rightKind
  constructor
  · apply History.call one
    rw [aKeeps]
    apply History.call two
    rw [bKeeps]
    exact .empty before
  · apply History.call two
    rw [bKeeps]
    apply History.call one
    rw [aKeeps]
    exact .empty before

end Silver.Packages.ProtectedObjects
