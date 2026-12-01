module

public import Silver.ScalarProcedureCallNativeRows
public import Silver.ApplicationPackageCallsImports

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Compose Predicate PackageBindings ApplicationPackages

def Identity.hiddenReads (info : Metadata) : Identity → StateSet
  | .localProcedure _ => emptyStateSet
  | .libraryProcedure i => (info.routineAt i).mayRead

def Identity.hiddenWrites (info : Metadata) : Identity → StateSet
  | .localProcedure _ => emptyStateSet
  | .libraryProcedure i => (info.routineAt i).mayWrite

def hiddenConflict (s : Site) (id : Identity) (a : Actual) : Bool :=
  (List.range' 1 s.catalog.library.states.length).any fun state =>
    (id.hiddenWrites s.catalog.library).get state && a.reads.get state

def writableConflict (s : Site) (id : Identity) (a : Actual) : Bool :=
  decide (a.state ≠ 0) && ((id.hiddenReads s.catalog.library).get a.state || (id.hiddenWrites s.catalog.library).get a.state)

def siblingConflict (s : Site) (read : ReadInput) (id : Identity) (after : Nat) (rows : Nat → Actual)
    (i : Nat) (j : Nat) : Bool :=
  decide (i ≠ j) && !siblingBody.eval s read (rows i) (rows j) (formal s.catalog s.locals (some (id, after)) j)

def Site.updateWritable (s : Site) (id : Identity) (after slot : Nat) (a : Actual) (scan : ApplicationScan) : ApplicationScan :=
  let f := formal s.catalog s.locals (some (id, after)) slot
  let facts := if a.target.scalar ≠ 0 then scan.scan.facts.replace a.target.scalar f.bounds else scan.scan.facts
  {scan with scan := {scan.scan with assigned := true, facts}}

def Site.checkRow (s : Site) (read : ReadInput) (id : Identity) (after : Nat) (allSlots : List Nat)
    (rows : Nat → Actual) (scan : ApplicationScan) (i : Nat) : Option ApplicationScan :=
  let a := rows i
  if a.after = 0 ∨ hiddenConflict s id a then none
  else if a.object.isSome then
    if writableConflict s id a then none
    else if allSlots.any (siblingConflict s read id after rows i) then none
    else some (s.updateWritable id after i a scan)
  else some scan

def Site.checkRows (s : Site) (read : ReadInput) (id : Identity) (after : Nat) (allSlots : List Nat)
    (rows : Nat → Actual) (scan : ApplicationScan) : List Nat → Option ApplicationScan
  | [] => some scan
  | i :: more => do
    let next ← s.checkRow read id after allSlots rows scan i
    s.checkRows read id after allSlots rows next more

structure SlotGuards (s : Site) (read : ReadInput) (id : Identity) (after : Nat)
    (allSlots : List Nat) (rows : Nat → Actual) (i : Nat) : Prop where
  present : (rows i).after ≠ 0
  conflicts : ∀ state ∈ List.range' 1 s.catalog.library.states.length,
    (id.hiddenWrites s.catalog.library).get state = true → (rows i).reads.get state = false
  writable : (rows i).object.isSome = true →
    ((rows i).state ≠ 0 → (id.hiddenReads s.catalog.library).get (rows i).state = false ∧
      (id.hiddenWrites s.catalog.library).get (rows i).state = false) ∧
    ∀ j ∈ allSlots, i ≠ j →
      siblingBody.eval s read (rows i) (rows j) (formal s.catalog s.locals (some (id, after)) j) = true

theorem checkRow_guards {s : Site} {read id after allSlots rows scan i next}
    (checked : s.checkRow read id after allSlots rows scan i = some next) :
    SlotGuards s read id after allSlots rows i := by
  unfold Site.checkRow at checked
  dsimp only at checked
  split at checked
  · contradiction
  · rename_i allowed
    obtain ⟨present, noConflict⟩ := not_or.mp allowed
    refine ⟨present, ?_, ?_⟩
    · have clear := List.any_eq_false.mp (Bool.eq_false_iff.mpr noConflict)
      intro state member written
      simpa only [written, Bool.true_and, Bool.not_eq_true] using clear state member
    · intro object
      rw [ite_eq_left object] at checked
      split at checked
      · contradiction
      · rename_i hidden
        split at checked
        · contradiction
        · rename_i siblings
          constructor
          · intro state
            simpa [writableConflict, state] using Bool.eq_false_iff.mpr hidden
          · intro j member different
            have clear := List.any_eq_false.mp (Bool.eq_false_iff.mpr siblings) j member
            simpa [siblingConflict, different] using clear

theorem checkRows_guards {s : Site} {read id after allSlots rows scan order next}
    (checked : s.checkRows read id after allSlots rows scan order = some next) :
    ∀ i ∈ order, SlotGuards s read id after allSlots rows i := by
  induction order generalizing scan with
  | nil => simp
  | cons i more ih =>
    change (s.checkRow read id after allSlots rows scan i).bind _ = some next at checked
    obtain ⟨mid, one, rest⟩ := Option.bind_eq_some_iff.mp checked
    intro j member
    rcases List.mem_cons.mp member with rfl | later
    · exact checkRow_guards one
    · exact ih rest j later

def Site.resetState (s : Site) (writes : StateSet) (result : ApplicationScan) (state : Nat) : ApplicationScan :=
  let item := s.catalog.library.stateAt state
  if writes.get state = true ∧ item.kind = .integer ∧
      ApplicationPackageEffects.visibleState ApplicationPackageEffects.modelCalls s.text.bytes s.ctx s.catalog.library state = true then
    let cell := ScalarExpression.lookup s.text.bytes s.ctx.scalarNames item.name.first item.name.after
    if cell = 0 then result else
      {result with scan := {result.scan with facts := result.scan.facts.replace cell (ScalarExpression.binding s.ctx.scalarNames cell).declaredBounds}}
  else result

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
