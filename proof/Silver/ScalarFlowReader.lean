module

public import Silver.ScalarArrayGrammarModes
public import Silver.ScalarPrecedenceResults
public import Silver.PredicateFlowInvariant

@[expose] public section

/-! A body read resolves each name in the base environment and selects its
current interval at that identity. The same interface takes an empty flow for
declaration reads. Its count is independent of the base environment's size. -/
namespace Silver.ScalarExpression.FlowReader
open Predicate

/-- The point selection in `Scalar_Binding_At`. Bounds are the only field that
can change. The native discriminant also permits an empty or partial flow. -/
def bindingAt (names : Environment) (facts : ActiveFlow) (declarations index : Nat) : Binding :=
  if index ≤ facts.count then
    ScalarMetadata.readingBinding declarations index (binding names index)
      (facts.values.getD (index - 1) Integer.Interval.empty)
  else binding names index

def pointRanges (names : Environment) (facts : ActiveFlow) (declarations : Nat) : Integer.Ranges :=
  fun index => if 0 < index ∧ index ≤ names.length then
    some (bindingAt names facts declarations index).bounds else none

/-- Complete the mathematical overlay with original bounds past the end of the
flow. The flat reader itself performs individual lookups at reached names. -/
def coveringFlow (names : Environment) (facts : ActiveFlow) : ActiveFlow :=
  {facts with values := List.ofFn fun i : Fin names.length =>
    if i.val + 1 ≤ facts.count then facts.values.getD i.val Integer.Interval.empty else names[i.val].bounds}

private theorem covering_value (names : Environment) (facts : ActiveFlow) (index : Nat)
    (positive : 0 < index) (bounded : index ≤ names.length) :
    (coveringFlow names facts).values.getD (index - 1) Integer.Interval.empty =
      if index ≤ facts.count then facts.values.getD (index - 1) Integer.Interval.empty
      else (binding names index).bounds := by
  have inside : index - 1 < names.length := by omega
  have identity : index - 1 + 1 = index := by omega
  simp only [coveringFlow, List.getD_eq_getElem?_getD, List.getElem?_ofFn, inside,
    ↓reduceDIte, Option.getD_some, identity, binding, List.getElem?_eq_getElem inside]

theorem projected_binding (names : Environment) (facts : ActiveFlow) (declarations index : Nat)
    (positive : 0 < index) (bounded : index ≤ names.length) :
    binding (ScalarMetadata.readingNames names declarations (coveringFlow names facts)) index =
      bindingAt names facts declarations index := by
  rw [ScalarMetadata.readingNames_binding _ _ _ _ positive bounded, covering_value _ _ _ positive bounded]
  unfold bindingAt
  split
  · rfl
  · unfold ScalarMetadata.readingBinding
    split <;> rfl

theorem projected_ranges (names : Environment) (facts : ActiveFlow) (declarations : Nat) :
    ranges (ScalarMetadata.readingNames names declarations (coveringFlow names facts)) =
      pointRanges names facts declarations := by
  funext index
  simp only [ranges, pointRanges, ScalarMetadata.readingNames_length]
  split
  · rename_i active
    rw [projected_binding _ _ _ _ active.1 active.2]
  · rfl

theorem covering_full {names : Environment} {facts : ActiveFlow} (same : facts.count = names.length) :
    coveringFlow names facts = facts := by
  have values : (coveringFlow names facts).values = facts.values := by
    apply List.ext_getElem
    · simpa only [coveringFlow, List.length_ofFn, ActiveFlow.count] using same.symm
    · intro index left right
      have active : index + 1 ≤ facts.count := by change index < facts.values.length at right; exact right
      simp only [coveringFlow, List.getElem_ofFn, active, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem right, Option.getD_some]
  cases facts
  exact congrArg (ActiveFlow.mk _) values

theorem empty_ranges {facts : ActiveFlow} (empty : facts.count = 0) (names : Environment)
    (declarations : Nat) : pointRanges names facts declarations = ranges names := by
  funext index
  simp only [pointRanges, ranges]
  split
  · rename_i active
    simp only [bindingAt, empty, show ¬ index ≤ 0 by omega, ↓reduceIte]
  · rfl

private theorem binding_static (names : Environment) (declarations : Nat) (facts : ActiveFlow) (index : Nat) :
    (binding (ScalarMetadata.readingNames names declarations facts) index).isStatic = (binding names index).isStatic := by
  by_cases inside : index - 1 < names.length
  · have positive := Nat.succ_pos (index - 1)
    have bounded : index - 1 + 1 ≤ names.length := inside
    have selected := ScalarMetadata.readingNames_binding names declarations facts _ positive bounded
    simp only [binding, Nat.succ_sub_one] at selected
    unfold binding
    rw [selected, ScalarMetadata.readingBinding_static]
  · have outside : (ScalarMetadata.readingNames names declarations facts).length ≤ index - 1 := by
      rw [ScalarMetadata.readingNames_length]
      omega
    simp only [binding, List.getD_eq_getElem?_getD, List.getElem?_eq_none outside,
      List.getElem?_eq_none (Nat.le_of_not_gt inside)]

theorem projected_static (names : Environment) (declarations : Nat) (facts : ActiveFlow) (e : Integer.Expr) :
    isStatic (ScalarMetadata.readingNames names declarations facts) e = isStatic names e := by
  induction e <;> simp_all only [isStatic, binding_static]

theorem projected_atom (text : Source) (p : Nat) (names : Environment) (declarations : Nat) (facts : ActiveFlow)
    (maskFirst maskAfter : Nat) (sign : Bool) :
    atom text p (ScalarMetadata.readingNames names declarations facts) maskFirst maskAfter sign =
      atom text p names maskFirst maskAfter sign := by simp only [atom, ScalarMetadata.readingNames_lookup]

theorem projected_attribute (text : Source) (p : Nat) (names : Environment) (declarations : Nat) (facts : ActiveFlow)
    (arrays : ArrayBindings.Table) (maskFirst maskAfter : Nat) (rangeQuery : Bool) :
    ArrayAttributes.parse text p (ScalarMetadata.readingNames names declarations facts) arrays maskFirst maskAfter rangeQuery =
      ArrayAttributes.parse text p names arrays maskFirst maskAfter rangeQuery := by
  simp only [ArrayAttributes.parse, ScalarMetadata.readingNames_lookup]

theorem projected_table_atom (text : Source) (names : Environment) (declarations : Nat) (facts : ActiveFlow)
    (arrays : ArrayBindings.Table) (maskFirst maskAfter : Nat) :
    ArrayGrammar.tableAtom text (ScalarMetadata.readingNames names declarations facts) arrays maskFirst maskAfter =
      ArrayGrammar.tableAtom text names arrays maskFirst maskAfter := by
  funext child mode p
  simp only [ArrayGrammar.tableAtom, projected_atom, ArrayGrammar.attributeAtom, projected_attribute,
    ScalarMetadata.readingNames_lookup]

theorem projected_parse (text : Source) (names : Environment) (declarations : Nat) (facts : ActiveFlow)
    (arrays : ArrayBindings.Table) (fuel position maskFirst maskAfter : Nat) (allowSign : Bool) (mode : ArrayReadMode) :
    ArrayGrammar.parseFuel fuel text position (ScalarMetadata.readingNames names declarations facts)
      arrays maskFirst maskAfter allowSign mode =
      ArrayGrammar.parseFuel fuel text position names arrays maskFirst maskAfter allowSign mode := by
  simp only [ArrayGrammar.parseFuel, projected_table_atom]

/-- The scalar and array syntax names come from the original binding table;
every recursively checked scalar identity fetches its bounds from the flow. -/
def read (text : Source) (position : Nat) (names : Environment) (facts : ActiveFlow) (declarations : Nat)
    (arrays : ArrayBindings.Table) (maskFirst maskAfter : Nat) (allowSign : Bool)
    (initials : ArrayBindings.Initials) (elaborating : Bool) (mode : ArrayReadMode) : Result :=
  Native.summarizeIn names (ArrayBindings.viewRanges arrays.items initials elaborating (pointRanges names facts declarations))
    (ArrayGrammar.parseFuel (text.length + 1) text position names arrays maskFirst maskAfter allowSign mode)

theorem read_projected (text : Source) (position : Nat) (names : Environment) (facts : ActiveFlow) (declarations : Nat)
    (arrays : ArrayBindings.Table) (maskFirst maskAfter : Nat) (allowSign : Bool)
    (initials : ArrayBindings.Initials) (elaborating : Bool) (mode : ArrayReadMode) :
    read text position names facts declarations arrays maskFirst maskAfter allowSign initials elaborating mode =
      ArrayGrammar.read text position (ScalarMetadata.readingNames names declarations (coveringFlow names facts))
        arrays maskFirst maskAfter allowSign initials elaborating mode := by
  simp only [read, ArrayGrammar.read, Native.table_summary, projected_parse, projected_ranges]
  cases ArrayGrammar.parseFuel (text.length + 1) text position names arrays maskFirst maskAfter allowSign mode <;>
    simp only [Native.summarizeIn, projected_static]

theorem read_in_flow {names : Environment} {facts : ActiveFlow} (same : facts.count = names.length)
    (text : Source) (position declarations : Nat) (arrays : ArrayBindings.Table) (maskFirst maskAfter : Nat)
    (allowSign : Bool) (initials : ArrayBindings.Initials) (elaborating : Bool) (mode : ArrayReadMode) :
    read text position names facts declarations arrays maskFirst maskAfter allowSign initials elaborating mode =
      ArrayGrammar.read text position (ScalarMetadata.readingNames names declarations facts) arrays
        maskFirst maskAfter allowSign initials elaborating mode := by rw [read_projected, covering_full same]

theorem read_no_flow {facts : ActiveFlow} (empty : facts.count = 0) (text : Source) (position : Nat)
    (names : Environment) (declarations : Nat) (arrays : ArrayBindings.Table) (maskFirst maskAfter : Nat)
    (allowSign : Bool) (initials : ArrayBindings.Initials) (elaborating : Bool) (mode : ArrayReadMode) :
    read text position names facts declarations arrays maskFirst maskAfter allowSign initials elaborating mode =
      ArrayGrammar.read text position names arrays maskFirst maskAfter allowSign initials elaborating mode := by
  simp only [read, ArrayGrammar.read, Native.table_summary, empty_ranges empty]

/-- A successful restricted read already has the complete result returned by
an unrestricted read, including when the flat flow has a partial count. -/
theorem read_enableAll {text position names facts declarations arrays maskFirst maskAfter allowSign initials elaborating mode}
    (accepted : (read text position names facts declarations arrays maskFirst maskAfter allowSign initials elaborating mode).after ≠ 0) :
    read text position names facts declarations arrays maskFirst maskAfter allowSign initials elaborating .allElements =
      read text position names facts declarations arrays maskFirst maskAfter allowSign initials elaborating mode := by
  simpa only [read_projected] using ArrayGrammar.read_enableAll (by simpa only [read_projected] using accepted)

end Silver.ScalarExpression.FlowReader
