module

public import Silver.ScalarFlowReader
public import Silver.PredicateFlowSourceBridge

@[expose] public section

/-! Interpret `Scalar_Binding_At` on finite native storage. Its two fields
come from separate arguments, while `Reading_Names` projects them from a body
context. The shared expression tree selects exactly one original binding. -/
namespace Silver.ScalarExpression.FlowReader.BindingSource
open Predicate Predicate.FlowSourceBridge Silver.SourceBridge

abbrev PointReader := NameStorage → FlowStorage → Nat → Nat → Binding

def header : List String := expectedTokens
  "(Names : Scalar_Expressions.Environment; Facts : Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count; Index : Scalar_Expressions.Binding_Index) return Scalar_Expressions.Binding"

def Checked (tokens : List String) : Prop :=
  CheckedBoundsGuard tokens ∧ functionHeader "scalar_binding_at" "is" tokens = some header ∧
  (qualifiedExpressionBody "scalar_binding_at" tokens).map (fun body => ["("] ++ body ++ [")"]) =
    some (readingItem.renderWith .flat)

/-- Scalar_Binding_At reads only names and declaration bounds. Its flat
arguments have no argument-world or procedure-effects mode; ReadingExpr ignores
both context fields, as interpreted_materialized proves for arbitrary contexts. -/
def pointModel : PointReader := fun names facts declarations index =>
  readingItem.eval (flowLocals ⟨names, declarations, 0, false⟩ facts index)

/-- The index subtype, the two native counts, and `Declaration_Count` give
all implicit bounds. The body has no count-equality or active-index premise. -/
def Interpreted (point : PointReader) : Prop :=
  ∀ names facts declarations index, names.count ≤ maxBindings → facts.count ≤ maxBindings →
    declarations ≤ maxBindings → 1 ≤ index → index ≤ maxBindings →
    point names facts declarations index = pointModel names facts declarations index

theorem model_interpreted : Interpreted pointModel := fun _ _ _ _ _ _ _ _ _ => rfl

theorem point_active (names : NameStorage) (facts : FlowStorage) (declarations index : Nat)
    (positive : 0 < index) (active : index ≤ names.count) :
    pointModel names facts declarations index = bindingAt names.active facts.active declarations index := by
  unfold pointModel bindingAt
  simp only [readingItem, ReadingExpr.eval, flowLocals, ActiveFlow.Storage.active_count,
    active_name names index positive active]
  by_cases inFlow : index ≤ facts.count
  · simp only [inFlow, true_and, ↓reduceIte, active_value facts index positive inFlow,
      ScalarMetadata.readingBinding, boundsGuard_meaning]
  · simp only [inFlow, false_and, ↓reduceIte]

theorem point_outside_flow (names : NameStorage) (facts : FlowStorage) (declarations index : Nat)
    (outside : facts.count < index) : pointModel names facts declarations index = names.items index := by
  simp only [pointModel, readingItem, ReadingExpr.eval, flowLocals, Nat.not_le.mpr outside, false_and, ↓reduceIte]

/-- Compare every stored cell, including each inactive slot and all qualifier
fields, against the separately interpreted executable materialized overlay. -/
theorem interpreted_materialized (point : PointReader) (source : Interpreted point)
    (reading : Context → FlowStorage → NameStorage) (overlay : InterpretedReadingNames reading)
    (context : Context) (facts : FlowStorage) (legal : context.InRange) (same : facts.count = context.names.count)
    (declarations : context.declarations ≤ maxBindings) (index : Nat) (positive : 1 ≤ index) (bounded : index ≤ maxBindings) :
    point context.names facts context.declarations index = (reading context facts).items index := by
  rw [source _ _ _ _ legal (same ▸ legal) declarations positive bounded,
    overlay.items context facts legal same index positive bounded]
  rfl

def interpretedRanges (point : PointReader) (names : NameStorage) (facts : FlowStorage) (declarations : Nat) : Integer.Ranges :=
  fun index => if 0 < index ∧ index ≤ names.count then some (point names facts declarations index).bounds else none

theorem interpreted_ranges (point : PointReader) (source : Interpreted point) (names : NameStorage) (facts : FlowStorage)
    (declarations : Nat) (namesBound : names.count ≤ maxBindings) (factsBound : facts.count ≤ maxBindings)
    (declBound : declarations ≤ maxBindings) :
    interpretedRanges point names facts declarations = pointRanges names.active facts.active declarations := by
  funext index
  simp only [interpretedRanges, pointRanges, EnvironmentSourceBridge.Storage.active_length]
  split
  · rename_i active
    rw [source _ _ _ _ namesBound factsBound declBound active.1 (Nat.le_trans active.2 namesBound),
      point_active names facts declarations index active.1 active.2]
  · rfl

/-- The original table selects identifiers, hiding and shape attributes. Only
reached scalar bounds call the interpreted point selector. This result also
covers an unsuccessful parse or a failed intermediate interval check. -/
theorem interpreted_parse (point : PointReader) (source : Interpreted point)
    (names : NameStorage) (facts : FlowStorage) (declarations : Nat) (namesBound : names.count ≤ maxBindings)
    (factsBound : facts.count ≤ maxBindings) (declBound : declarations ≤ maxBindings)
    (text : Source) (position : Nat) (arrays : ArrayBindings.Table) (maskFirst maskAfter : Nat) (allowSign : Bool)
    (initials : ArrayBindings.Initials) (elaborating : Bool) (mode : ArrayReadMode) :
    Native.summarizeIn names.active (ArrayBindings.viewRanges arrays.items initials elaborating
      (interpretedRanges point names facts declarations)) (ArrayGrammar.parseFuel (text.length + 1) text
      position names.active arrays maskFirst maskAfter allowSign mode) =
      ArrayGrammar.read text position (ScalarMetadata.readingNames names.active declarations (coveringFlow names.active facts.active))
        arrays maskFirst maskAfter allowSign initials elaborating mode := by
  rw [interpreted_ranges point source names facts declarations namesBound factsBound declBound]
  exact read_projected ..

end Silver.ScalarExpression.FlowReader.BindingSource
