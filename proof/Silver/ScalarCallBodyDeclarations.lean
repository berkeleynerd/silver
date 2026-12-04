module

public import Silver.ScalarCallOccurrencePackage

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open Packages

def Body.declaration (body : Body) : Nat × Signature := (body.firstFormal, body.signature)

def SameDeclarations (left right : Bodies) : Prop :=
  ∀ id, (left id).map Body.declaration = (right id).map Body.declaration

/-- Static checking only inspects the declaration and the argument order.
The selected executable body can close over a different run-time frame. -/
theorem check_declarations (ops : Operations α) (entries : List (Entry α)) {left right : Bodies}
    (same : SameDeclarations left right) (fuel : Nat) : check ops entries left fuel = check ops entries right fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext flow key
    simp only [check, ih, resolve]
    cases original : lookup entries key with
    | none => rfl
    | some entry =>
      simp only [Option.bind_some]
      have decl := same key.callee
      cases l : left key.callee with
      | none =>
        cases r : right key.callee with
        | none => rfl
        | some b => simp [l, r] at decl
      | some body =>
        cases r : right key.callee with
        | none => simp [l, r] at decl
        | some other =>
          obtain ⟨first, signature⟩ := Prod.mk.inj (Option.some.inj (by simpa only [l, r, Option.map_some, Body.declaration] using decl))
          change body.firstFormal = other.firstFormal at first
          change body.signature = other.signature at signature
          simp only [Option.bind_some, first, signature]
          split
          · rfl
          · cases formalOrder other.firstFormal other.signature.formals.length entry.written with
            | none => rfl
            | some ordered =>
              simp only [Option.bind_some]
              split
              · simp only [Option.bind_some, signature]
              · rfl

theorem checkAt_declarations (ops : Operations α) (entries : List (Entry α)) {left right : Bodies}
    (same : SameDeclarations left right) : checkAt ops entries left = checkAt ops entries right := by
  funext flow key
  exact congrFun (congrFun (check_declarations ops entries same (key.site.width + 1)) flow) key

theorem packageFrom_declarations (left right : State → Frame) (earlier : RoutineLibrary) (first : Nat)
    (entries : List PhasedRoutineEntry) (id : Nat) :
    (packageFrom left earlier first entries id).map Body.declaration =
      (packageFrom right earlier first entries id).map Body.declaration := by
  induction entries generalizing earlier first id with
  | nil => cases id <;> rfl
  | cons entry rest ih =>
    cases id with
    | zero => rfl
    | succ id =>
      simp only [packageFrom]
      split
      · cases entry.definition.signature with
        | procedure => rfl
        | function signature =>
          cases entry.definition.inferEffects earlier.effects with
          | none => rfl
          | some effects =>
            simp only [Option.bind_some]
            split <;> rfl
      · cases earlier.extend entry.definition with
        | none => rfl
        | some next => exact ih next _ id

def programBodies (definitions : List Definition) (routines : List PhasedRoutineEntry) (frame : Frame) : Bodies :=
  bodiesOf definitions (packageFrom (fun _ => frame) .empty 1 routines)

theorem programBodies_declarations (definitions : List Definition) (routines : List PhasedRoutineEntry) (first second : Frame) :
    SameDeclarations (programBodies definitions routines first) (programBodies definitions routines second) := by
  intro id
  cases id with
  | localFunction => rfl
  | packageFunction id => exact packageFrom_declarations _ _ .empty 1 routines id

end Silver.ScalarFunctions.Occurrence
