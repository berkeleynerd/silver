module

public import Silver.PredicateNativeHelpers

@[expose] public section
namespace Silver.Predicate.Native
open Compose Compose.Expressions

set_option backward.dsimp.instances true

/-- The name lookups and token operations used by the four original
predicate leaves called by Static_Boolean_At. -/
structure StaticLeafPrimitives (calls : Calls) : Prop where
  take : ∀ text, ValidText text → ∀ position token, position ≤ text.length + 1 →
    calls.take text position token = takeModel text position token
  readReference : ∀ text, ValidText text → ∀ position, position ≤ text.length + 1 →
    calls.readReference text position = ScalarExpression.readReference text position
  booleanQualifiedLookup : ∀ text, ValidText text → ∀ names first after qualifierFirst qualifierAfter,
    BooleanBindings.ValidEnvironment text names → first ≤ text.length + 1 → after ≤ text.length + 1 →
    QualifiedNames.ValidSpan text qualifierFirst qualifierAfter →
    calls.booleanQualifiedLookup text names first after qualifierFirst qualifierAfter =
      BooleanBindings.lookup text names first after qualifierFirst qualifierAfter
  lookup : ∀ text, ValidText text → ∀ names first after,
    NativeNames text names → first ≤ text.length + 1 → after ≤ text.length + 1 →
    calls.lookup text names first after = lookupName text names first after
  scalarLookup : ∀ text, ValidText text → ∀ names first after,
    ScalarExpression.ValidEnvironment text names → first ≤ text.length + 1 → after ≤ text.length + 1 →
    calls.scalarLookup text names first after = ScalarExpression.lookup text names first after
  arrayLookup : ∀ text, ValidText text → ∀ names first after,
    ArrayBindings.ValidTable text names → first ≤ text.length + 1 → after ≤ text.length + 1 →
    calls.arrayLookup text names first after = ArrayBindings.lookup text names.items first after
  arrayTypeLookup : ∀ text, ValidText text → ∀ types first after,
    ArrayBindings.ValidTypes text types → first ≤ text.length + 1 → after ≤ text.length + 1 →
    calls.arrayTypeLookup text types first after = ArrayBindings.lookupType text types first after
  booleanLookup : ∀ text, ValidText text → ∀ names first after,
    BooleanBindings.ValidEnvironment text names → first ≤ text.length + 1 → after ≤ text.length + 1 →
    calls.booleanLookup text names first after = BooleanBindings.lookup text names first after
  nameIs : ∀ text, ValidText text → ∀ first after word,
    Compose.Expressions.ValidName text first after → 0 < word.toList.length → word.toList.length ≤ 16 →
    calls.nameIs text first after word = Named.nameIs text first after (word.toList.map Char.toNat)
  equalName : ∀ text, ValidText text → ∀ first after otherFirst otherAfter,
    Compose.Expressions.ValidName text first after → Compose.Expressions.ValidName text otherFirst otherAfter →
    calls.equalName text first after otherFirst otherAfter = Named.equalName text first after otherFirst otherAfter

/-- Each physical return evaluates its own checked expression on the full
native domain, including a failed read and the zero cursor. -/
structure StaticLeafBodies (calls : Calls) : Prop where
  comparison : ∀ text, ValidText text → ∀ position, position ≤ text.length + 1 →
    calls.comparison text position = comparisonBody.eval calls ({text, position} : Inputs).locals
  chainToken : ∀ text, ValidText text → ∀ position, position ≤ text.length + 1 →
    calls.chainToken text position = chainTokenBody.eval calls ({text, position} : Inputs).locals
  chainAfter : ∀ text, ValidText text → ∀ position operator, position ≤ text.length + 1 → operator.isChain = true →
    calls.chainAfter text position operator = chainAfterBody.eval calls ({text, position, operator} : Inputs).locals
  booleanAtom : ∀ text, ValidText text → ∀ context, ValidContext text context → ∀ position,
    position ≤ text.length + 1 →
    calls.booleanAtom text context position = booleanAtomBody.eval calls ({text, context, position} : Inputs).locals

theorem HelperMeaning.staticLeaves {calls : Calls} (helpers : HelperMeaning calls) : StaticLeafPrimitives calls :=
  ⟨helpers.take, helpers.readReference, helpers.booleanQualifiedLookup, helpers.lookup, helpers.scalarLookup,
   helpers.arrayLookup, helpers.arrayTypeLookup, helpers.booleanLookup, helpers.nameIs, helpers.equalName⟩

theorem DefinitionEquations.staticLeaves {calls : Calls} (defs : DefinitionEquations calls) : StaticLeafBodies calls :=
  ⟨defs.comparison, defs.chainToken, defs.chainAfter, defs.booleanAtom⟩

namespace StaticLeafBodies
variable {calls : Calls}

theorem comparison_meaning (defs : StaticLeafBodies calls) (helpers : StaticLeafPrimitives calls) (text : Source) (tv : ValidText text) (position : Nat) (bounded : position ≤ text.length + 1) :
    calls.comparison text position = comparisonAt text position := by
  rw [defs.comparison text tv position bounded, comparison_denotation]
  unfold comparisonEquation
  simp only [helpers.take text tv position _ bounded]
  rfl

theorem chainToken_meaning (defs : StaticLeafBodies calls) (helpers : StaticLeafPrimitives calls) (text : Source) (tv : ValidText text) (position : Nat) (bounded : position ≤ text.length + 1) :
    calls.chainToken text position = chainTokenModel text position := by
  rw [defs.chainToken text tv position bounded, chainToken_denotation]
  unfold chainTokenEquation
  simp only [helpers.take text tv position _ bounded,
    helpers.take text tv _ .thenKeyword (takeModel_valid text position .andKeyword bounded),
    helpers.take text tv _ .elseKeyword (takeModel_valid text position .orKeyword bounded)]
  rfl

theorem chainAfter_meaning (defs : StaticLeafBodies calls) (helpers : StaticLeafPrimitives calls) (text : Source) (tv : ValidText text) (position : Nat) (operator : ChainKind)
    (bounded : position ≤ text.length + 1) (valid : operator.isChain = true) :
    calls.chainAfter text position operator = chainAfterModel text position operator := by
  rw [defs.chainAfter text tv position operator bounded valid, chainAfter_denotation]
  unfold chainAfterEquation
  simp only [helpers.take text tv position _ bounded,
    helpers.take text tv _ .thenKeyword (takeModel_valid text position .andKeyword bounded),
    helpers.take text tv _ .elseKeyword (takeModel_valid text position .orKeyword bounded)]
  cases operator <;> rfl

theorem booleanAtom_meaning (defs : StaticLeafBodies calls) (helpers : StaticLeafPrimitives calls) (text : Source) (tv : ValidText text)
    (context : Context) (cv : ValidContext text context) (position : Nat) (bounded : position ≤ text.length + 1) :
    calls.booleanAtom text context position = booleanAtomAfter text context.model position := by
  rw [defs.booleanAtom text tv context cv position bounded, booleanAtom_denotation]
  unfold booleanAtomEquation booleanAtomAfter
  rw [helpers.readReference text tv position bounded]
  dsimp only
  have bounds := QualifiedNames.read_bounds text position bounded
  have firstBound : (ScalarExpression.readReference text position).first ≤ text.length + 1 := by
    change (QualifiedNames.read text position).first ≤ text.length + 1
    rcases bounds.1 with absent | present <;> omega
  have afterBound : (ScalarExpression.readReference text position).after ≤ text.length + 1 :=
    QualifiedNames.read_after_bound text position bounded
  have qualifierBound : QualifiedNames.ValidSpan text
      (ScalarExpression.readReference text position).qualifierFirst
      (ScalarExpression.readReference text position).qualifierAfter := bounds.2.1
  by_cases invalid : (ScalarExpression.readReference text position).first = 0 ∨
      (ScalarExpression.readReference text position).after ≤ (ScalarExpression.readReference text position).first
  · simp only [invalid, ↓reduceIte]
  · simp only [invalid, ↓reduceIte]
    by_cases qualified : (ScalarExpression.readReference text position).qualifierFirst ≠ 0
    · simp only [ite_eq_left qualified]
      rw [helpers.booleanQualifiedLookup text tv context.booleanNames _ _ _ _ cv.booleans
        firstBound afterBound qualifierBound]
      rfl
    · simp only [ite_eq_right qualified]
      have nameValid : Compose.Expressions.ValidName text
          (ScalarExpression.readReference text position).first (ScalarExpression.readReference text position).after :=
        ⟨by omega, by omega, afterBound⟩
      rw [helpers.lookup text tv context.names _ _ cv.nativeNames firstBound afterBound,
        helpers.scalarLookup text tv context.scalarNames _ _ cv.2.2.1 firstBound afterBound,
        helpers.arrayLookup text tv context.arrayTable _ _ cv.arrays firstBound afterBound,
        helpers.arrayTypeLookup text tv context.arrayTypes _ _ cv.arrays.1 firstBound afterBound,
        helpers.booleanLookup text tv context.booleanNames _ _ cv.booleans firstBound afterBound,
        helpers.nameIs text tv _ _ "true" nameValid (by decide) (by decide),
        helpers.nameIs text tv _ _ "false" nameValid (by decide) (by decide)]
      by_cases maskZero : context.maskFirst = 0
      · simp [Context.model, Context.arrayTable, maskZero]
      · have maskValid : Compose.Expressions.ValidName text context.maskFirst context.maskAfter := by
          rcases cv.mask with absent | present
          · exact False.elim (maskZero absent.1)
          · exact present
        rw [helpers.equalName text tv _ _ _ _ maskValid nameValid]
        rfl

/-- Evaluate the four selected source bodies against the supplied primitive
library. The functions read their native arguments through the typed trees. -/
def interpret (primitive : Calls) : Calls :=
  {primitive with
    comparison := fun text position => comparisonBody.eval primitive ({text, position} : Inputs).locals
    chainToken := fun text position => chainTokenBody.eval primitive ({text, position} : Inputs).locals
    chainAfter := fun text position operator => chainAfterBody.eval primitive ({text, position, operator} : Inputs).locals
    booleanAtom := fun text context position => booleanAtomBody.eval primitive ({text, context, position} : Inputs).locals}

theorem interpreted (primitive : Calls) : StaticLeafBodies (interpret primitive) where
  comparison text _ position _ :=
    (comparison_denotation primitive text position).trans (comparison_denotation (interpret primitive) text position).symm
  chainToken text _ position _ :=
    (chainToken_denotation primitive text position).trans (chainToken_denotation (interpret primitive) text position).symm
  chainAfter text _ position operator _ _ :=
    (chainAfter_denotation primitive text position operator).trans
      (chainAfter_denotation (interpret primitive) text position operator).symm
  booleanAtom text _ context _ position _ :=
    (booleanAtom_denotation primitive text context position).trans
      (booleanAtom_denotation (interpret primitive) text context position).symm

theorem interpreted_primitives (primitive : Calls) (known : StaticLeafPrimitives primitive) :
    StaticLeafPrimitives (interpret primitive) :=
  ⟨known.take, known.readReference, known.booleanQualifiedLookup, known.lookup, known.scalarLookup,
   known.arrayLookup, known.arrayTypeLookup, known.booleanLookup, known.nameIs, known.equalName⟩

end StaticLeafBodies
end Silver.Predicate.Native
