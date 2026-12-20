module

public import Silver.ParameterImports
public import Silver.ComposeModelCalls

@[expose] public section

namespace Silver.Compose.ProcedureDeclarationNative.Relative

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
set_option backward.dsimp.instances true

/-- Inputs to the normalized New_Name_Allowed tree. Procedure lookup
    is derived separately via #716. Hiding is stated as its expression
    body with the direct name comparisons normalized. -/
structure Lookups (c : Expressions.Calls) (text : Source) (s : ParserState)
    (a b : Nat) : Prop where
  strings : c.function .lookupName text s.names a b = lookupName text s.names a b
  scalars : c.function .scalarLookup text s.scalarNames a b = ScalarExpression.lookup text s.scalarNames a b
  arrays : c.function .arrayLookup text s.arrayNames.table a b = ArrayBindings.lookup text s.arrayNames.names a b
  types : c.function .arrayTypeLookup text s.arrayNames.types a b =
    ArrayBindings.lookupType text s.arrayNames.types a b
  booleans : c.function .booleanLookup text s.booleanNames a b = BooleanBindings.lookup text s.booleanNames a b
  subtypes : c.function .subtypeLookup text s.subtypeNames a b 0 0 = IntegerSubtypes.lookup text s.subtypeNames a b
  functions : c.function .functionLookup text s.functions a b = FunctionBindings.lookup text s.functions a b
  formals : c.function .formalHides text s a b =
    FunctionVisibilityNative.formalHidesBody.eval FunctionVisibilityNative.modelCalls
      {text, state := s, first := a, after := b}

/-- Same normalized lexical primitive meanings as RawHelperEquations.
    These are conditional links to callee bodies over the relative domains.
    The existing 4096-byte normalization proof cannot supply them at 4265. -/
structure Bodies (limit : Nat) (calls : Calls) (c : Expressions.Calls)
    (ordinary : FunctionDeclarationNative.Calls) (metadata : ProcedureBindings.Native.Calls)
    (names : Named.Expressions.Calls) : Prop where
  skip : ∀ text, ValidText limit text → ∀ position, position ≤ text.length + 1 →
    calls .skip text position = Expressions.skipBody.eval (Expressions.lexical c)
      (Expressions.Context.locals {text, position})
  name : ∀ text, ValidText limit text → ∀ position, position ≤ text.length + 1 →
    calls .nameAfter text position = Expressions.nameBody.eval (Expressions.lexical c)
      (Expressions.Context.locals {text, position})
  take : ∀ text, ValidText limit text → ∀ position word flag, position ≤ text.length + 1 →
    Expressions.ValidToken (.fixed word flag) →
    calls .take text position (.fixed word flag) = Expressions.fixedBody.eval (Expressions.lexical c)
      (Expressions.Context.locals {text, position, token := .fixed word flag})
  formalType : ∀ text, ValidText limit text → ∀ state position, Input limit text state →
    position ≤ text.length + 1 →
    calls .formalType text state position =
      FunctionDeclarationNative.formalTypeBody.eval ordinary
        ({text, state, position} : FunctionDeclarationNative.Frame).locals
  arrayType : ∀ text, ValidText limit text → ∀ state position, Input limit text state →
    position ≤ text.length + 1 → ordinary .arrayTypeAt text state position = arrayTypeAt text state position
  functionType : ∀ text, ValidText limit text → ∀ state position, Input limit text state →
    position ≤ text.length + 1 → ordinary .functionType text state position = functionTypeAt text state position
  skipLink : ordinary .skip = calls .skip
  nameLink : ordinary .nameAfter = calls .nameAfter
  newName : ∀ text, ValidText limit text → ∀ state first after arguments, Input limit text state →
    first ≤ text.length + 1 → after ≤ text.length + 1 →
    calls .newName text state first after arguments = Expressions.newNameBody.eval (Expressions.lexical c)
      (Expressions.Context.locals {text, state, first, after, arguments})
  lookups : ∀ text, ValidText limit text → ∀ state first after, Input limit text state →
    first ≤ text.length + 1 → after ≤ text.length + 1 → Lookups c text state first after
  hide : ∀ text, ValidText limit text → ∀ flags first after,
    ProcedureBindings.NameSpan text first after →
    calls .hideName text flags first after = FunctionVisibilityNative.evalMarks
      FunctionVisibilityNative.modelCalls {text, flags, first, after}
      FunctionVisibilityNative.hideNameField .declared
  interpretation : ProcedureBindings.Native.Relative.Interpreted limit metadata names
  lookup : c.function .procedureLookup = metadata.lookup
  append : calls .appendProcedureFormal = metadata.appendFormal
  equal : calls .equal = metadata.equalName

section
open Silver.Compose.Expressions

private theorem skip_tree (c : Expressions.Calls) (text : Source) (position : Nat) :
    skipBody.eval (lexical c) (Context.locals {text, position}) = skipAt text position := by
  dsimp +instances only [skipBody, Expressions.Expr.eval, Context.locals, lexical, modelPrimitives, skipAt]
  simp only [decide_eq_true_eq]

private theorem name_tree (c : Expressions.Calls) (text : Source) (position : Nat) :
    nameBody.eval (lexical c) (Context.locals {text, position}) = nameAfter text position := by
  dsimp +instances only [nameBody, Expressions.Expr.eval, Context.locals, lexical, modelPrimitives, nameAfter]
  simp only [decide_eq_true_eq]

private theorem token_tree (c : Expressions.Calls) (text : Source) (position : Nat)
    (word : String) (flag : Bool) :
    fixedBody.eval (lexical c) (Context.locals {text, position, token := .fixed word flag}) =
      fixedAfter text position word flag := by
  dsimp +instances only [fixedBody, Expressions.Expr.eval, Context.locals, lexical, modelPrimitives,
    fixedAfter, spelling, isWord]
  simp only [decide_eq_true_eq]

private theorem new_tree {c : Expressions.Calls} {text state first after}
    (h : Lookups c text state first after)
    (procedure : c.function .procedureLookup text state.procedures first after =
      ProcedureBindings.lookup text state.procedures first after) (arguments : Bool) :
    newNameBody.eval (lexical c) (Context.locals {text, state, first, after, arguments}) =
      newNameAllowed text state first after arguments := by
  dsimp +instances only [newNameBody, lookupArrayType, Expressions.Expr.eval, Context.locals,
    lexical, modelPrimitives, Expressions.Calls.get, Expressions.Field.get, newNameAllowed]
  simp only [show state.arrayNames.table.types = state.arrayNames.types from rfl]
  simp only [h.strings, h.scalars, h.arrays, h.types, h.subtypes, h.booleans, h.functions,
    procedure, h.formals, FunctionVisibilityNative.formalHides_model, Bool.and_assoc, Bool.decide_and]
end

theorem Bodies.library {limit calls c ordinary metadata names}
    (h : Bodies limit calls c ordinary metadata names) : Library limit calls metadata names := by
  have skip := fun t tv p b => (h.skip t tv p b).trans (skip_tree c t p)
  have name := fun t tv p b => (h.name t tv p b).trans (name_tree c t p)
  refine ⟨⟨skip, name, ?_, ?_, ?_, ?_⟩, h.interpretation, h.append, h.equal⟩
  · intro t tv p w f b ok
    exact (h.take t tv p w f b ok).trans (token_tree c t p w f)
  · intro t tv s p valid bound
    rw [h.formalType t tv s p valid bound]
    apply FunctionDeclarationNative.formalType_imports
    exact ⟨h.arrayType t tv s p valid bound, h.functionType t tv s p valid bound,
      by rw [h.skipLink]; exact skip t tv p bound,
      by rw [h.nameLink]; exact name t tv _ (Expressions.model_skip_valid t p bound)⟩
  · intro t tv s a b args valid ha hb
    rw [h.newName t tv s a b args valid ha hb]
    apply new_tree (h.lookups t tv s a b valid ha hb)
    rw [h.lookup]
    exact (ProcedureBindings.Native.Relative.complete h.interpretation).lookup
      t tv _ valid.2.base.procedures a b ha hb
  · intro t tv marks a b span
    exact (h.hide t tv marks a b span).trans (FunctionVisibilityNative.hideName_model ..)

private theorem lookups_model (t : Source) (s : ParserState) (a b : Nat) :
    Lookups Expressions.modelCalls t s a b :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, (FunctionVisibilityNative.formalHides_model ..).symm⟩

theorem model_bodies (limit : Nat) :
    Bodies limit modelCalls Expressions.modelCalls FunctionDeclarationNative.modelCalls
      ProcedureBindings.Native.modelCalls Named.Expressions.modelCalls where
  skip _ _ _ _ := (skip_tree ..).symm
  name _ _ _ _ := (name_tree ..).symm
  take _ _ _ _ _ _ _ := (token_tree ..).symm
  formalType _ _ _ _ _ _ := (FunctionDeclarationNative.formalType_model ..).symm
  arrayType _ _ _ _ _ _ := rfl
  functionType _ _ _ _ _ _ := rfl
  skipLink := rfl
  nameLink := rfl
  newName t _ s a b args _ _ _ := (new_tree (lookups_model t s a b) rfl args).symm
  lookups t _ s a b _ _ _ := lookups_model t s a b
  hide _ _ _ _ _ _ := rfl
  interpretation := ProcedureBindings.Native.Relative.model _ _
  lookup := rfl
  append := rfl
  equal := rfl

end Silver.Compose.ProcedureDeclarationNative.Relative
