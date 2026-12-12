module

public import Silver.ScalarInitializerNativeArrayValues
public import Silver.ScalarInitializerMainChoices

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.NativeArrayObjects
open Occurrence Predicate Compose ArrayBindings.InitializerCells NativeArrayValues

/-- The native Parser_State contains the ordinary control fields and a
physical interval array. Invalid_State resets the latter to Empty_Values. -/
structure State where
  control : ParserState
  cells : Storage

def invalid : State := ⟨invalidState, fun _ => .singleton 0⟩

def installBinding (s : ParserState) (p : ArrayDeclarationParts) (following : Nat) (result : Pool) : State :=
  ⟨{s with
    position := following
    directUses := bindingUses s.directUses result.queriesValidity
    directCallees := result.directCallees
    arrayNames := {s.arrayNames with names := s.arrayNames.names ++ [p.binding s], used := result.used}},
    result.cells⟩

theorem installBinding_observations (s : ParserState) (p : ArrayDeclarationParts)
    (following : Nat) (result : Pool) (op : Names.Operation) :
    (installBinding s p following result).control.directUses.get op =
      (s.directUses.get op || (decide (op = .validity) && result.queriesValidity)) :=
  result.observations_pointwise s.directUses op

def declaration (text : Source) (state : ParserState) (before : Storage) (p : ArrayDeclarationParts)
    (ready : Bool) (read : Nat → Option NativeArrayValues.Value) (first : Nat := arrayComponentsFirst text state p) : State :=
  if ready then
    match scan text read p.length first ⟨state.arrayNames.used, before, false, state.directCallees⟩ with
    | none => invalid
    | some (after, result) =>
      let following := arrayFollowing text after
      if state.position < following then installBinding state p following result else invalid
  else invalid

def sourceExit (text : Source) (state : ParserState) (before : Storage) (p : ArrayDeclarationParts)
    (encode : β → Integer.Interval) (effects : Component α → DeclarationEffects) (result : AggregateReading α β) : State :=
  installBinding state p (arrayFollowing text result.after)
    ((Pool.mk state.arrayNames.used before false state.directCallees).segment (result.rows.map (fun r => encode r.2)) (result.rows.map (fun r => effects r.1)))

def project (control : α → State) : Option α → State
  | none => invalid
  | some value => control value

theorem declaration_source {text : Source} (state : ParserState) (before : Storage) (p : ArrayDeclarationParts)
    (ready : Bool) (g : Mixed.Grammar text α) (check : Component α → Option β) (encode : β → Integer.Interval)
    (effects : Component α → DeclarationEffects) :
    declaration text state before p ready (supplied g check encode effects) =
      project (sourceExit text state before p encode effects) (readArrayComponents text state p ready g check) := by
  unfold declaration readArrayComponents
  cases ready with
  | false => rfl
  | true =>
    simp only [↓reduceIte, physical]
    cases readAggregateValues g check p.length (arrayComponentsFirst text state p) with
    | none => rfl
    | some out =>
      change (if state.position < arrayFollowing text out.after then _ else _) =
        project _ (if state.position < arrayFollowing text out.after then some out else none)
      split <;> rfl

private theorem read_length {text : Source} (g : Mixed.Grammar text α) (check : Component α → Option β)
    (n position : Nat) (out : AggregateReading α β) (read : readAggregateValues g check n position = some out) :
    out.rows.length = n := by
  induction n generalizing position out with
  | zero =>
    rw [readAggregateValues] at read
    split at read
    · contradiction
    · cases read; rfl
  | succ n ih =>
    rw [readAggregateValues] at read
    split at read
    · contradiction
    · obtain ⟨v, _, next⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨b, _, tail⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨rest, found, done⟩ := Option.bind_eq_some_iff.mp tail
      cases done
      exact congrArg Nat.succ (ih _ _ found)

private theorem components_length {text : Source} {state : ParserState} {p : ArrayDeclarationParts} {ready}
    {g : Mixed.Grammar text α} {check : Component α → Option β} {out}
    (read : readArrayComponents text state p ready g check = some out) : out.rows.length = p.length := by
  unfold readArrayComponents at read
  split at read
  · obtain ⟨v, found, selected⟩ := Option.bind_eq_some_iff.mp read
    split at selected
    · cases selected; exact read_length _ _ _ _ _ found
    · contradiction
  · contradiction

def readingState (file : OriginalFile) (s : ParserState) (before : Storage) (r : ArrayReading) : State :=
  ⟨r.nextControl file s, r.cellsAfter file s before⟩

/-- Select the component kind at the original declaration and keep both the
control result and the physical pool. Rejected headers, association choices,
components, closing parentheses and semicolons all return Invalid_State. -/
theorem projected (file : OriginalFile) (arguments : Bool) (s : ParserState) (before : Facts)
    (ctx : EntryContext) (scope : Scope) (g : StoredReaders file) :
    let t := file.prefixBytes
    let p := arrayDeclarationParts t s
    let caller := scope.caller ctx before
    let bodies := scope.earlier (Packages.initialState ctx.schema)
    let flow := initializerFlow s p.first p.after before.cells
    (if p.isBoolean then
      declaration t s before.cells p (decide (BooleanArrayDeclarationReady t s arguments p))
        (supplied (arrayBooleanGrammar s p g.booleans) (booleanComponentCheck caller bodies flow) (fun _ => .singleton 0) (componentEffects .boolean))
     else
      declaration t s before.cells p (decide (ArrayDeclarationReady t s arguments p))
        (supplied (arrayComponentGrammar s p g.integers) (integerComponentCheck caller bodies flow p.componentBounds) id (componentEffects .integer))) =
      project (readingState file s before.cells) (readArrayDeclaration file arguments s before ctx scope g.integers g.booleans) := by
  dsimp only [readArrayDeclaration]
  split
  · rw [declaration_source]
    cases read : readArrayComponents _ _ _ _ (arrayBooleanGrammar s _ g.booleans) _ with
    | none => rfl
    | some out =>
      have length := components_length read
      simp only [Option.map_some, project, sourceExit, readingState, ArrayReading.nextControl, ArrayReading.cellsAfter,
        ArrayReading.following, ArrayReading.queriesValidity, ArrayReading.effects, Pool.segment, installBinding, Bool.false_or, List.map_const', List.length_replicate, length]
  · rw [declaration_source]
    cases read : readArrayComponents _ _ _ _ (arrayComponentGrammar s _ g.integers) _ with
    | none => rfl
    | some out =>
      have length := components_length read
      simp only [Option.map_some, project, sourceExit, readingState, ArrayReading.nextControl, ArrayReading.cellsAfter,
        ArrayReading.following, ArrayReading.queriesValidity, ArrayReading.effects, Pool.segment, installBinding, Bool.false_or, List.length_map, length, id_eq]

end Silver.ScalarFunctions.Initializers.NativeArrayObjects
