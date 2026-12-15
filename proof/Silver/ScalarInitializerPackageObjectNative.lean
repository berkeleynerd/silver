module

public import Silver.ScalarExpressionFullResult
public import Silver.ScalarCallableVisibility
public import Silver.PredicateConditionAdmission
public import Silver.ApplicationPackageDeclarationsModel

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageObjectNative
open Compose Predicate ApplicationPackageDeclarations

/-- Full changed-helper results are retained, including the native read mask.
The unchanged helpers are interpreted by their existing ObjectCalls table. -/
structure Calls where
  base : ObjectCalls
  integer : Source → ParserState → Nat → Nat → Nat → Visibility.Catalog → ScalarExpression.Native.FullResult
  boolean : Source → ParserState → Nat → Nat → Nat → Visibility.Catalog → ConditionResult × ScalarReadEffects.ReadEffect

structure Result where
  object : ObjectResult := invalidObject
  reads : PackageBindings.StateSet := PackageBindings.emptyStateSet

structure Frame where
  text : Source
  original : ParserState
  info : PackageBindings.Metadata
  localObject : Bool
  catalog : Visibility.Catalog
  first : Nat
  last : Nat
  colonEnd : Nat
  constantEnd : Nat
  result : Result := {}
  constraint : ScalarConstraintResult := ⟨0, .empty⟩
  protectedComponent : Bool := false

def initial (calls : Calls) (text : Source) (original : ParserState) (info : PackageBindings.Metadata)
    (localObject : Bool) (catalog : Visibility.Catalog) (protectedComponent : Bool := false) : Frame :=
  let first := calls.base.skip text original.position
  let last := calls.base.nameAfter text first
  let colonEnd := calls.base.take text last (.symbol ":")
  ⟨text, original, info, localObject, catalog, first, last, colonEnd,
    calls.base.take text colonEnd (.word "constant"), {}, ⟨0, .empty⟩, protectedComponent⟩

def nameStep (calls : Calls) (s : Frame) : Option Frame := do
  if !calls.base.validName s.text ⟨s.first, s.last⟩ || s.colonEnd = 0 then none else
    let name : PackageBindings.NameSpan := ⟨s.first, s.last⟩
    let frame ← if s.localObject || s.protectedComponent then
        if s.protectedComponent && !ApplicationPackageNames.scopedNameFresh s.text s.info name true then none
        else some (calls.base.hideOuter s.text s.original s.info name)
      else if calls.base.fresh s.text s.info name && calls.base.newName s.text s.original s.first s.last false then
        some {s.original with «hiding» := calls.base.hide s.text s.original.hiding s.first s.last}
      else none
    if frame.position = 0 then none else
      some {s with result := ⟨{s.result.object with name, frame}, s.result.reads⟩}

def typeStep (calls : Calls) (s : Frame) : Option Frame := do
  let mark := calls.base.typeAt s.text s.result.object.frame s.info
    (if s.constantEnd = 0 then s.colonEnd else s.constantEnd)
  if mark.after = 0 then none else
    let constraint := if mark.kind = .integer then
      calls.base.constraint s.text mark.after s.result.object.frame.scalarNames mark.bounds
      else (⟨mark.after, mark.bounds⟩ : ScalarConstraintResult)
    let first := calls.base.skip s.text (calls.base.take s.text constraint.after (.symbol ":="))
    if first = 0 then none else
      some {s with constraint, result := ⟨{s.result.object with
        constantObject := decide (s.constantEnd ≠ 0), mark := {mark with bounds := constraint.bounds}, initFirst := first}, s.result.reads⟩}

def scalarValue (calls : Calls) (s : Frame) : ScalarExpression.Native.FullResult :=
  if s.localObject then
    calls.integer s.text s.result.object.frame s.result.object.initFirst s.first s.last
      {s.catalog with subtypes := s.result.object.frame.subtypeNames}
  else ⟨calls.base.scalar s.text s.result.object.initFirst s.result.object.frame.scalarNames s.first s.last, ScalarReadEffects.noReads⟩

def scalarStep (calls : Calls) (s : Frame) : Option Frame := do
  let value := scalarValue calls s
  if value.after = 0 || calls.base.empty value.bounds || !calls.base.included value.bounds s.constraint.bounds ||
      (!s.localObject && decide (value.bounds.lower ≠ value.bounds.upper)) ||
      s.result.object.frame.scalarNames.length = ScalarExpression.maxBindings then none else
    let names := calls.base.appendScalar s.result.object.frame.scalarNames
      ⟨s.first, s.last, value.bounds, decide (s.constantEnd ≠ 0) && value.isStatic,
        s.constraint.bounds, decide (s.constantEnd = 0), 0, 0⟩
    some {s with result := ⟨{s.result.object with
        initAfter := value.after, initialBounds := value.bounds,
        frame := {s.result.object.frame with
          scalarNames := names
          directCallees := PackageBindings.unionCallees s.original.directCallees value.reads.directCallees}}, value.reads.stateReads⟩}

def booleanFields (calls : Calls) (s : Frame) : Nat × PackageBindings.StateSet × PackageBindings.RoutineSet :=
  if s.localObject then
    let value := calls.boolean s.text s.result.object.frame s.result.object.initFirst s.first s.last
      {s.catalog with subtypes := s.result.object.frame.subtypeNames}
    (value.1.after, value.2.stateReads, PackageBindings.unionCallees s.original.directCallees value.2.directCallees)
  else (calls.base.booleanInitializer s.text s.result.object.frame s.result.object.initFirst s.first s.last,
    s.result.reads, s.result.object.frame.directCallees)

def booleanValue (calls : Calls) (s : Frame) : Nat × PackageBindings.StateSet :=
  let value := booleanFields calls s
  (value.1, value.2.1)

def booleanStep (calls : Calls) (s : Frame) : Option Frame := do
  let value := booleanValue calls s
  if value.1 = 0 || s.result.object.frame.booleanNames.length = BooleanBindings.maxBindings then none else
    let flag ← if !s.localObject then
      let flag := calls.base.staticBoolean s.text s.result.object.frame s.result.object.initFirst
      if flag.after ≠ value.1 then none else some flag.value
      else some s.result.object.booleanValue
    let binding : BooleanBindings.Binding :=
      ⟨s.first, s.last, decide (s.constantEnd = 0), 0, 0, !s.localObject, flag⟩
    some {s with result := ⟨{s.result.object with
        initAfter := value.1, booleanValue := flag,
        initialBounds := calls.base.singleton (if flag then 1 else 0),
        frame := {s.result.object.frame with
          booleanNames := s.result.object.frame.booleanNames ++ [binding]
          directCallees := (booleanFields calls s).2.2}}, value.2⟩}

def finish (calls : Calls) (s : Frame) : Result :=
  let position := calls.base.take s.text s.result.object.initAfter (.symbol ";")
  if position ≤ s.original.position then {} else
    {s.result with object := {s.result.object with frame := {s.result.object.frame with position}}}

inductive Tree
  | name (next : Tree)
  | typed (next : Tree)
  | values (next : Tree)
  | finished

def Tree.eval (calls : Calls) (s : Frame) : Tree → Result
  | .name next => ((nameStep calls s).map (fun t => next.eval calls t)).getD {}
  | .typed next => ((typeStep calls s).map (fun t => next.eval calls t)).getD {}
  | .values next =>
      let parsed := if s.result.object.mark.kind = .integer then scalarStep calls s else booleanStep calls s
      (parsed.map (fun t => next.eval calls t)).getD {}
  | .finished => finish calls s

def implementation : Tree := .name (.typed (.values .finished))

def run (calls : Calls) (text : Source) (frame : ParserState) (info : PackageBindings.Metadata)
    (localObject : Bool) (catalog : Visibility.Catalog) (protectedComponent : Bool := false) : Result :=
  implementation.eval calls (initial calls text frame info localObject catalog protectedComponent)

def parsed (calls : Calls) (s : Frame) : Option Frame := do
  let named ← nameStep calls s
  let typed ← typeStep calls named
  if typed.result.object.mark.kind = .integer then scalarStep calls typed else booleanStep calls typed

private theorem name_original {calls s out} (read : nameStep calls s = some out) : out.original = s.original := by
  unfold nameStep at read
  repeat' first | (solve | cases read <;> rfl) | (dsimp only [Bind.bind, Option.bind] at read) | (split at read)

private theorem type_original {calls s out} (read : typeStep calls s = some out) : out.original = s.original := by
  unfold typeStep at read
  repeat' first | (solve | cases read <;> rfl) | (dsimp only [Bind.bind, Option.bind] at read) | (split at read)

private theorem scalar_original {calls s out} (read : scalarStep calls s = some out) : out.original = s.original := by
  unfold scalarStep at read
  repeat' first | (solve | cases read <;> rfl) | (dsimp only [Bind.bind, Option.bind] at read) | (split at read)

private theorem boolean_original {calls s out} (read : booleanStep calls s = some out) : out.original = s.original := by
  unfold booleanStep at read
  repeat' first | (solve | cases read <;> rfl) | (dsimp only [Bind.bind, Option.bind] at read) | (split at read)


theorem run_eq (calls : Calls) (text : Source) (frame : ParserState) (info : PackageBindings.Metadata)
    (localObject : Bool) (catalog : Visibility.Catalog) (protectedComponent : Bool := false) :
    run calls text frame info localObject catalog protectedComponent =
      ((parsed calls (initial calls text frame info localObject catalog protectedComponent)).map (finish calls)).getD {} := by
  simp only [run, implementation, Tree.eval, parsed, Option.bind_eq_bind]
  cases first : nameStep calls (initial calls text frame info localObject catalog protectedComponent) with
  | none => rfl
  | some named =>
    simp only [Option.map_some, Option.getD_some, Option.bind_some]
    cases second : typeStep calls named with
    | none => rfl
    | some typed => rfl

/-- Every successful parse exposes its actual hidden frame and branch value.
No semantic interpretation or proof success is a parsing premise. -/
theorem source {calls text frame info localObject catalog protectedComponent} (accepted : (run calls text frame info localObject catalog protectedComponent).object.frame.position ≠ 0) :
    ∃ named typed value,
      nameStep calls (initial calls text frame info localObject catalog protectedComponent) = some named ∧
      typeStep calls named = some typed ∧
      (if typed.result.object.mark.kind = .integer then scalarStep calls typed else booleanStep calls typed) = some value ∧
      finish calls value = run calls text frame info localObject catalog protectedComponent ∧ frame.position < (finish calls value).object.frame.position := by
  rw [run_eq calls text frame info localObject catalog protectedComponent] at accepted ⊢
  cases p : parsed calls (initial calls text frame info localObject catalog protectedComponent) with
  | none => simp only [p, Option.map_none, Option.getD_none] at accepted; exact False.elim (accepted rfl)
  | some value =>
    have done : ((parsed calls (initial calls text frame info localObject catalog protectedComponent)).map (finish calls)).getD {} = finish calls value := by rw [p]; rfl
    rw [done] at accepted
    simp only [Option.map_some, Option.getD_some]
    unfold parsed at p
    obtain ⟨named, first, rest⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨typed, second, last⟩ := Option.bind_eq_some_iff.mp rest
    have original : value.original = frame := by
      have lastOriginal : value.original = typed.original := by
        split at last
        · exact scalar_original last
        · exact boolean_original last
      exact lastOriginal.trans ((type_original second).trans (name_original first))
    refine ⟨named, typed, value, first, second, last, rfl, ?_⟩
    dsimp only [finish] at accepted ⊢
    split at accepted
    · exact False.elim (accepted rfl)
    · rename_i advances
      rw [ite_eq_right advances, ← original]
      exact Nat.lt_of_not_ge advances

/-- The cursor field retains its native physical bound even after rejection.
The token primitive supplies this bound on its full domain. -/
theorem position_bound (calls : Calls) (text : Source) (frame : ParserState)
    (info : PackageBindings.Metadata) (localObject : Bool) (catalog : Visibility.Catalog)
    (bounded : ∀ t p token, calls.base.take t p token ≤ maxSourceLength + 1) (protectedComponent : Bool := false) :
    (run calls text frame info localObject catalog protectedComponent).object.frame.position ≤ maxSourceLength + 1 := by
  rw [run_eq calls text frame info localObject catalog protectedComponent]
  cases parsed calls (initial calls text frame info localObject catalog protectedComponent) with
  | none => exact Nat.zero_le _
  | some value =>
    change (finish calls value).object.frame.position ≤ _
    dsimp only [finish]
    split
    · exact Nat.zero_le _
    · exact bounded _ _ _

end Silver.ScalarFunctions.Initializers.PackageObjectNative
