module

public import Silver.ScalarCallReachedExecution
public import Silver.PredicateFunctionCallMeaning
public import Silver.PredicateNativeRanges
public import Silver.ScalarArrayGrammarSyntax

@[expose] public section

namespace Silver.Predicate

theorem ActualAt.advances {text context position facts formal actual after}
    (source : ActualAt text context position facts formal actual after) (bounded : position ≤ text.length + 1) :
    position < after := by
  have present : actualAfter text context position facts formal ≠ 0 := source.equation ▸ source.positive
  rw [← source.equation]
  cases source.payload with
  | integer scalar kind parsed nonempty included =>
    have advances := (parsed.source.bounds bounded).2.1
    change position < (readScalarInFlow text context position facts).after at advances
    have positive := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advances)
    simpa only [actualAfter, scalar, ne_eq, not_true_eq_false, ↓reduceIte, kind,
      reduceCtorEq, positive, nonempty, included, Bool.not_true, Bool.false_eq_true, or_self] using advances
  | boolean scalar kind _ =>
    simp only [actualAfter, scalar, ne_eq, not_true_eq_false, ↓reduceIte, kind] at present ⊢
    exact Native.condition_progress text context position facts present
  | array reading =>
    rw [actualAfter, ite_eq_left (Nat.ne_of_gt reading.nominal)]
    exact (reading.cursorBounds bounded).1

end Silver.Predicate

namespace Silver.ScalarFunctions.Occurrence
open Compose Predicate

/-- The native inherited reader returns a cursor. Its positive branch has
one original Integer, Boolean or nominal-array meaning at that cursor. -/
noncomputable def readInheritedInput (text : Source) (ctx : ParseContext) (facts : ActiveFlow)
    (tv : Expressions.ValidText text) (nv : Expressions.ValidNames text ctx.names)
    (formal : FunctionBindings.Formal) (p : Nat) : Option (ParsedInput ReadExpression) :=
  if good : p ≤ text.length + 1 ∧ actualAfter text ctx p facts formal ≠ 0 then
    let witness := actual_sound tv nv good.1 good.2
    some ⟨actualAfter text ctx p facts formal, .atom (.ofExisting witness.choose)⟩
  else none

inductive InheritedAt (text : Source) (ctx : ParseContext) (facts : ActiveFlow)
    (formal : FunctionBindings.Formal) (p : Nat) : ParsedInput ReadExpression → Prop
  | payload {actual after} : ActualAt text ctx p facts formal actual after →
      InheritedAt text ctx facts formal p ⟨after, .atom (.ofExisting actual)⟩

theorem readInheritedInput_iff {text ctx facts formal p input} (tv : Expressions.ValidText text)
    (nv : Expressions.ValidNames text ctx.names) (bounded : p ≤ text.length + 1) :
    readInheritedInput text ctx facts tv nv formal p = some input ↔ InheritedAt text ctx facts formal p input := by
  constructor
  · intro parsed
    unfold readInheritedInput at parsed
    split at parsed
    · rename_i good
      cases parsed
      exact .payload (actual_sound tv nv good.1 good.2).choose_spec
    · contradiction
  · rintro ⟨source⟩
    have present : actualAfter text ctx p facts formal ≠ 0 := source.equation ▸ source.positive
    have good := And.intro bounded present
    have same := actual_unique (actual_sound tv nv good.1 good.2).choose_spec source
    unfold readInheritedInput
    split
    · dsimp only
      apply congrArg some
      congr 1
      · exact same.2
      · exact congrArg (fun actual => ReadExpression.atom (.ofExisting actual)) same.1
    · contradiction

noncomputable def inheritedGrammar (text : Source) (ctx : ParseContext) (facts : ActiveFlow)
    (tv : Expressions.ValidText text) (nv : Expressions.ValidNames text ctx.names) : InputGrammar text ReadExpression where
  read := readInheritedInput text ctx facts tv nv
  At := InheritedAt text ctx facts
  recognizes := fun _ _ _ bounded => readInheritedInput_iff tv nv bounded
  bounds := by
    rintro formal p _ bounded ⟨source⟩
    exact ⟨source.advances bounded, source.bounded⟩

theorem InheritedAt.facts {file : OriginalFile} {ctx facts formal p input}
    (source : InheritedAt file.prefixBytes ctx facts formal p input)
    (normal : NamesNormal ctx.names) (nv : Expressions.ValidNames file.prefixBytes ctx.names)
    (base : ScalarMetadata.ContextReady ctx.scalarNames ctx.declarationCount ctx.elaborating)
    (arrays : ctx.ArraysReady file.prefixBytes)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (path : facts.path.Bounded) :
    PayloadFacts file (callerAt ctx) p input := by
  cases source with
  | @payload actual after parsed =>
    apply PayloadFacts.atom
    · cases actual <;> rfl
    · cases actual with
      | integer | array => trivial
      | boolean condition =>
        have scalar : formal.typeId = 0 := by cases parsed.payload <;> assumption
        have meaning := actual_meaning normal nv base arrays compatible path parsed (fun h => (h scalar).elim)
        exact inherited_condition_readable ctx condition meaning.1.2

theorem InheritedAt.checked {file : OriginalFile} {ctx facts formal p input}
    (source : InheritedAt file.prefixBytes ctx facts formal p input)
    (normal : NamesNormal ctx.names) (nv : Expressions.ValidNames file.prefixBytes ctx.names)
    (base : ScalarMetadata.ContextReady ctx.scalarNames ctx.declarationCount ctx.elaborating)
    (arrays : ctx.ArraysReady file.prefixBytes)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (path : facts.path.Bounded) (body : formal.typeId ≠ 0 → ctx.elaborating = false) (checker : Checker) :
    input.value.term.check (callerAt ctx) checker (ctx.flow facts) (formalType formal ctx.arrayTypes) = true := by
  cases source with
  | @payload actual after parsed =>
    have checked := (actual_meaning normal nv base arrays compatible path parsed body).2
    exact ((ExpressionActual.ofExisting_agrees actual (callerAt ctx) checker (fun _ _ => none)
      (ctx.flow facts) (formalType formal ctx.arrayTypes)
      ⟨Bindings.emptyValues, [], false, Integer.emptyStore, Boolean.emptyStore⟩).1).trans checked

end Silver.ScalarFunctions.Occurrence
