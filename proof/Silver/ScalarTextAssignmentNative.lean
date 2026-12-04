module

public import Silver.ApplicationScanReads
public import Silver.ScalarOutputCharacterReading
public import Silver.ScalarTextAssignment

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.TextAssignment.Native
open Compose Initializers Predicate ApplicationPackages PackageBindings ScalarExpression.Native ScalarReadEffects
open NativeText OutputStatement SourceBridge

set_option maxRecDepth 4096

/-- The three body arms consult the same reached scalar reader at every
Integer subscript. Character and String right sides retain their original
independent call tables before the write. -/
structure Readers where
  character : Nat → Atom
  element : Nat → Atom
  string : Nat → NativeText.Result

noncomputable def ordinary (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (facts : ActiveFlow) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) : Readers :=
  let model := fun f => ctx.flow f
  let g := (reachedSource file ctx catalog ⟨0, 0⟩ model bodies lengths).integer .allElements facts
  let integer := fun i => integerResult ⟨ctx, catalog, none⟩ bodies (model facts) (g.read i)
  ⟨CharacterAtom.read file.prefixBytes ctx integer, fun p => IndexedAtom.read file.prefixBytes ctx p true integer,
   ValueAtom.readInFlow file ctx catalog NativeInput.ordinary facts model bodies lengths⟩

def written (before : ApplicationScan) (target after : Nat) (mask : ReadEffect) : ApplicationScan :=
  {before.withReadEffect mask with scan := {before.scan with target, position := after, assigned := true}}

def charArm (text : Source) (read : Nat → Atom) (before : ApplicationScan)
    (target targetAfter : Nat) (mask : ReadEffect) : Basic.Outcome :=
  let value := read (fixedAfter text targetAfter ":=" false)
  if value.after = 0 then .returned (Basic.invalid before)
  else .ordinary (written before target value.after (unionReads mask value.reads))

inductive Branch | character | element | whole

def branch (text : Source) (row : Bindings.BindingInfo) (p : Nat) : Branch :=
  if row.isCharacter then .character else if fixedAfter text p "(" false ≠ 0 then .element else .whole

def Branch.run (text : Source) (before : ApplicationScan) (row : Bindings.BindingInfo)
    (target : ScalarBodyNative.StringTargetResult) (read : Readers) : Branch → Basic.Outcome
  | .character => charArm text read.character before target.target target.after before.readEffect
  | .element =>
    let element := read.element before.scan.position
    charArm text read.character before target.target element.after (unionReads before.readEffect element.reads)
  | .whole =>
    let value := read.string (fixedAfter text target.after ":=" false)
    let size := summaryOf value.toExpressionResult
    if value.after = 0 ∨ fitsLengthSummary before.scan.facts.path size = false ∨
      equalLengthIntervals before.scan.facts.path size (BasicNative.bindingSummary row) = false then .returned (Basic.invalid before)
    else .ordinary (written before target.target value.after (unionReads before.readEffect value.reads))

def arm (text : Source) (ctx : Predicate.Native.Context) (before : ApplicationScan) (read : Readers) : Basic.Outcome :=
  if ctx.pure then .returned (Basic.invalid before) else
    let target := ScalarBodyNative.stringTargetEval ScalarBodyNative.modelImports text ctx before.scan.position
    let row := (ctx.names.get target.target).getD {}
    if target.target = 0 then .returned (Basic.invalid before)
    else (branch text row target.after).run text before row target read

def finish (text : Source) (before : ApplicationScan) : Basic.Outcome → ApplicationScan
  | .ordinary raw => Basic.finish text before raw
  | .returned raw => raw

def Branch.render : Branch → List String
  | .character => (BasicNative.Update.token (.symbol ":=")).render ++ Basic.readCharacter
  | .element =>
    expectedTokens "Character_Value := Indexed_At (Text, Scan.Position, Context.Names, Context.Scalar_Names, Context.Array_Names, Array_Bindings.Empty_Values, Context.Elaborating, True, Context.Context_First, Result.Facts, Context.Declaration_Count, Context, Catalog);" ++
    Basic.readMask "character_value" ++ BasicNative.Update.characterAfter.render ++
    (BasicNative.Update.token (.symbol ":=")).render ++ Basic.readCharacter
  | .whole =>
    (BasicNative.Update.token (.symbol ":=")).render ++ Basic.readString ++
      (BasicNative.guard (.orElse (.orElse .zeroValue .notFits) .notSameLength)).render ++
      Basic.readMask "value" ++ BasicNative.Update.valueAfter.render

def armTokens :=
  (BasicNative.guard .pure).render ++ BasicNative.Command.target.render ++ BasicNative.Update.statePosition.render ++
  BasicNative.Update.stateTarget.render ++ (BasicNative.guard .zeroTarget).render ++
  ["if"] ++ BasicNative.Test.characterTarget.render ++ ["then"] ++ Branch.character.render ++
  ["elsif"] ++ (BasicNative.Test.present (.symbol "(")).render ++ ["then"] ++ Branch.element.render ++
  ["else"] ++ Branch.whole.render ++ ["end", "if", ";"] ++ BasicNative.Update.assigned.render

/-- The text arm starts after the early procedure return in the checked physical
Basic_Body. The shared final semicolon is interpreted by Basic.finish. -/
theorem original_tokens : Basic.procedureOrStringTokens =
    expectedTokens "if Allow_Procedure_Calls then Head := Resolve_Procedure (Text, Context, Catalog, Procedure_Catalog, Result.Position); if Head.Origin /= No_Procedure then Result := Procedure_Call (Text, Context, Result, Catalog, Procedure_Catalog, Head);" ++
    (BasicNative.Update.token (.symbol ";")).render ++
    expectedTokens "return (if Result.Position > Scan.Position then Result else Invalid_Body (Scan)); end if; end if;" ++ armTokens := by
  simp only [Basic.procedureOrStringTokens, armTokens, Branch.render, List.append_assoc]

/-- Recover the exact mutable binding selected by Body_String_Target,
including the identifier's extent and the native scalar masking check. -/
theorem writable_target {text : Source} {ctx : ParseContext} {scan : BodyScan}
    (present : (stringAssignmentTarget text ctx scan).target ≠ 0) :
    ∃ name : ResolvedTextName text ctx scan.position, resolveTextName text ctx scan.position = some name ∧
      name.target = (stringAssignmentTarget text ctx scan).target ∧ name.after = (stringAssignmentTarget text ctx scan).position ∧
      name.info.mutable = true := by
  let h := IndexedAtom.headAt text ctx scan.position
  by_cases ok : h.target = 0 ∨ ScalarExpression.lookup text ctx.scalarNames h.first h.after ≠ 0 ∨
      h.info.mutable = false ∨ (false = true ∧ h.target ≠ scan.target)
  · have invalid : stringAssignmentTarget text ctx scan = invalidState := ite_eq_left ok
    exact False.elim (present (by rw [invalid]; rfl))
  have selected : stringAssignmentTarget text ctx scan =
      {parserState ctx scan with position := h.after, target := h.target} := ite_eq_right ok
  rw [selected]
  have pos : h.target ≠ 0 := fun zero => ok (Or.inl zero)
  have clear : ScalarExpression.lookup text ctx.scalarNames h.first h.after = 0 := by
    exact Classical.byContradiction (fun masked => ok (Or.inr (Or.inl masked)))
  have writable : h.info.mutable = true := by
    cases field : h.info.mutable with
    | false => exact False.elim (ok (Or.inr (Or.inr (Or.inl field))))
    | true => rfl
  obtain ⟨name, found, after, slot, row⟩ := resolved_name pos clear
  exact ⟨name, found, slot, after, row ▸ writable⟩

theorem char_positive {text : Source} {ctx : ParseContext} {integer : Nat → FullResult} {p}
    (ok : (CharacterAtom.read text ctx integer p).after ≠ 0) : p ≠ 0 := by
  intro zero
  subst p
  have inv : CharacterAtom.read text ctx integer 0 = ImageAtom.invalidAtom := by
    rw [CharacterAtom.read_step _ _ _ _ (Nat.zero_le _)]
    simp [CharacterAtom.leaf, IndexedAtom.headAt, skipAt, fixedAfter, characterLiteralAfter, nameAfter,
      lookupName, IndexedAtom.read, IndexedAtom.tests, IndexedAtom.Test.eval]
  exact ok (congrArg (fun a : Atom => a.after) inv)

end Silver.ScalarFunctions.Occurrence.Mixed.TextAssignment.Native
