module

public import Silver.ScalarProcedureCallNativeApart
public import Silver.ScalarCallReadEffectFootprints

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Predicate PackageBindings ScalarReadEffects Packages ReadEffects Initializers

/-- The same annotated expression tree can be queried for a caller slot, for
Main's private-callee dependencies, or for a package caller's global cells.
Each query supplies its three primitive read cases and the union law. -/
structure ReadProjection (ctx : ReadEffects.Context) (frame : FrameLayout) (callees : Callee → List Cell)
    (P : List Cell → ReadEffect → Prop) : Prop where
  empty : ∀ effect, P [] effect
  union : ∀ {xs ys a b}, P xs a → P ys b → P (xs ++ ys) (unionReads a b)
  integerSlot : ∀ i, P (Footprint.scalarCells frame i) (ReadEffects.scalarRead ctx i)
  booleanSlot : ∀ i, P (Footprint.booleanCells frame i) (ReadEffects.booleanRead ctx i)
  callee : ∀ key, P (callees key.callee) (ReadEffects.calleeRead ctx key)

namespace ReadProjection
variable {ctx : ReadEffects.Context} {frame : FrameLayout} {callees : Callee → List Cell}
  {P : List Cell → ReadEffect → Prop} (rules : ReadProjection ctx frame callees P)
include rules

private theorem collect {cells : α → List Cell} {effects : α → ReadEffect} (items : List α)
    (each : ∀ a ∈ items, P (cells a) (effects a)) : P (Footprint.collect (items.map cells)) (collectReads (items.map effects)) := by
  induction items with
  | nil => exact rules.empty _
  | cons head tail ih =>
    exact rules.union (each head List.mem_cons_self)
      (ih (fun a member => each a (List.mem_cons_of_mem _ member)))

private theorem integerExisting_projection (term : Integer.Expr) :
    P (Footprint.integerExisting frame callees term)
      (integerExisting ctx term) := by
  induction term with
  | literal | snapshot => exact rules.empty _
  | name slot => exact rules.integerSlot slot
  | indexed _ _ ih | positive _ ih | negative _ ih | absolute _ ih | parenthesized _ ih => exact ih
  | add _ _ ihl ihr | subtract _ _ ihl ihr | multiply _ _ ihl ihr | divide _ _ ihl ihr | modulo _ _ ihl ihr | remainder _ _ ihl ihr => exact rules.union ihl ihr

private theorem characterExisting_projection (term : Character.Expr) :
    P (Footprint.characterExisting frame callees term)
      (characterExisting ctx term) := by
  induction term with
  | literal | reference => exact rules.empty _
  | indexed _ _ index => exact integerExisting_projection rules index
  | parenthesized _ ih => exact ih

private theorem stringExisting_projection (term : Bindings.Value) :
    P (Footprint.stringExisting frame callees term)
      (stringExisting ctx term) := by
  cases term with
  | literal | reference | argument => exact rules.empty _
  | image value => exact integerExisting_projection rules value
  | slice _ _ lower upper =>
      exact rules.union
        (integerExisting_projection rules lower)
        (integerExisting_projection rules upper)
  | character value => exact characterExisting_projection rules value
  | replace _ _ index replacement =>
      exact rules.union
        (integerExisting_projection rules index)
        (characterExisting_projection rules replacement)

private theorem conditionExisting_projection (term : Predicate.Condition) :
    P (Footprint.conditionExisting frame callees term)
      (conditionExisting ctx term) := by
  induction term with
  | inputValid | booleanLiteral | lengthCompare => exact rules.empty _
  | booleanName slot => exact rules.booleanSlot slot
  | booleanArrayRead _ index => exact integerExisting_projection rules index
  | stringCompare _ a b =>
      exact rules.union
        (collect rules a (fun value _ => stringExisting_projection rules value))
        (collect rules b (fun value _ => stringExisting_projection rules value))
  | scalarCompare _ a b =>
      exact rules.union
        (integerExisting_projection rules a)
        (integerExisting_projection rules b)
  | characterCompare _ a b =>
      exact rules.union
        (characterExisting_projection rules a)
        (characterExisting_projection rules b)
  | parenthesized _ ih | negated _ ih => exact ih
  | andThen _ _ ihl ihr | orElse _ _ ihl ihr | eager _ _ _ ihl ihr | booleanCompare _ _ _ ihl ihr =>
      exact rules.union ihl ihr


private theorem integer_projection (term : IntegerOperand) :
    P (Footprint.integer frame callees term)
      (ReadEffects.integer ctx term) := by
  induction term with
  | existing value => exact integerExisting_projection rules value
  | call key => exact rules.callee key
  | indexed _ _ ih | unary _ _ ih => exact ih
  | binary _ _ _ ihl ihr => exact rules.union ihl ihr

private theorem text_projection (term : TextTerm) :
    P (Footprint.text frame callees term)
      (ReadEffects.text ctx term) := by
  induction term with
  | literal | reference | argument => exact rules.empty _
  | image value | characterAt _ value => exact integer_projection rules value
  | slice _ lower upper =>
      exact rules.union
        (integer_projection rules lower)
        (integer_projection rules upper)
  | concatenate _ _ ihl ihr => exact rules.union ihl ihr

private theorem boolean_watch (term : BooleanOperand) :
    P (Footprint.boolean frame callees term)
      (ReadEffects.boolean ctx term) := by
  induction term with
  | existing value => exact conditionExisting_projection rules value
  | call key => exact rules.callee key
  | scalarCompare _ a b =>
      exact rules.union
        (integer_projection rules a)
        (integer_projection rules b)
  | textCompare relation =>
      exact rules.union
        (text_projection rules relation.left)
        (text_projection rules relation.right)
  | indexed _ index => exact integer_projection rules index
  | grouped _ ih | negated _ ih => exact ih
  | shortCircuit _ _ _ ihl ihr | eager _ _ _ ihl ihr => exact rules.union ihl ihr

private theorem actual_projection (term : ExpressionActual) :
    P (Footprint.actual frame callees term)
      (actual ctx term) := by
  cases term with
  | integer value => exact integer_projection rules value
  | boolean value => exact boolean_watch rules value
  | array => exact rules.empty _

private theorem arguments_projection (entry : Entry ExpressionActual) :
    P (Footprint.arguments frame callees entry)
      (arguments ctx entry) :=
  collect rules entry.written (fun arg _ => actual_projection rules arg.2.value)

/-- Fold the same membership or watch relation over every reached operand and every written nested actual. -/
theorem complete_projection (term : ExpressionActual) (entries : List (Entry ExpressionActual)) :
    P (Footprint.complete frame callees term entries)
      (complete ctx term entries) :=
  rules.union (actual_projection rules term)
    (collect rules entries (fun entry _ => arguments_projection rules entry))

/-- An output expression reads its original text operands and the actuals of
every nested call, using the same read projection as a scalar assignment. -/
theorem output_projection (term : TextTerm) (entries : List (Entry ExpressionActual)) :
    P (Footprint.text frame callees term ++ Footprint.collect (entries.map (Footprint.arguments frame callees)))
      (unionReads (ReadEffects.text ctx term) (ReadEffects.collect (entries.map (ReadEffects.arguments ctx)))) :=
  rules.union (text_projection rules term)
    (collect rules entries (fun entry _ => arguments_projection rules entry))

end ReadProjection
end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
