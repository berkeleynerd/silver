module

public import Silver.ProtectedEdgeCoverage
public import Silver.ScalarCallDirectCallees

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Locking
open PackageBindings ScalarFunctions.Occurrence

/-- Relate an intermediate native accumulator to the graph used after Main. -/
def MaskEdges (info : Metadata) (caller : Caller) (bits : RoutineSet) : Prop :=
  ∀ id, HasCallee bits id → Direct info caller id

section
variable {info : Metadata} {caller : Caller} {a b c : RoutineSet} {P Q : Prop}

theorem union_width (x y : RoutineSet) : (unionCallees x y).length = maxRoutines := by
  simp only [unionCallees, List.length_map, List.length_range]

private theorem union_bit (x y : RoutineSet) (id : Nat) (pos : 0 < id) (bound : id ≤ maxRoutines) :
    RoutineSet.get (unionCallees x y) id = (RoutineSet.get x id || RoutineSet.get y id) := by
  have inside : id - 1 < maxRoutines := by omega
  simp [unionCallees, RoutineSet.get, List.getD_eq_getElem?_getD, inside]

theorem MaskEdges.left (both : MaskEdges info caller (unionCallees a b)) :
    MaskEdges info caller a := by
  rintro id ⟨pos, bound, member⟩
  exact both id ⟨pos, bound, by rw [union_bit _ _ id pos bound, member, Bool.true_or]⟩

theorem MaskEdges.right (both : MaskEdges info caller (unionCallees a b)) :
    MaskEdges info caller b := by
  rintro id ⟨pos, bound, member⟩
  exact both id ⟨pos, bound, by rw [union_bit _ _ id pos bound, member, Bool.or_true]⟩

theorem MaskEdges.expression {e : ReadExpression} {ctx : ReadEffects.Context}
    (edges : MaskEdges info caller (ReadEffects.complete ctx e.term e.nested).directCallees) :
    ExpressionEdges info caller e := by
  intro key member id callee pos bound
  exact edges id ⟨pos, bound, (ReadEffects.complete_direct_callees id pos bound ctx e.term e.nested).mpr
    (.inl ⟨key, member, callee⟩)⟩

/-- Width flows forward so setting a procedure bit is always effective.
Coverage flows backward from the exact installed callee mask, retaining
the incoming mask for all earlier statements and output initializers. -/
def EdgeTransfer (info : Metadata) (caller : Caller) (first last : RoutineSet) (claim : Prop) : Prop :=
  first.length = maxRoutines → last.length = maxRoutines ∧
    (MaskEdges info caller last → MaskEdges info caller first ∧ claim)

namespace EdgeTransfer

theorem same (bits : RoutineSet) : EdgeTransfer info caller bits bits True :=
  fun width => ⟨width, fun edges => ⟨edges, trivial⟩⟩

theorem union (x y : RoutineSet) : EdgeTransfer info caller x (unionCallees x y) True :=
  fun _ => ⟨union_width x y, fun edges => ⟨edges.left, trivial⟩⟩

theorem sequence (head : EdgeTransfer info caller a b P) (tail : EdgeTransfer info caller b c Q) :
    EdgeTransfer info caller a c (P ∧ Q) := by
  intro width
  obtain ⟨middle, left⟩ := head width
  obtain ⟨final, right⟩ := tail middle
  refine ⟨final, fun edges => ?_⟩
  obtain ⟨prior, q⟩ := right edges
  exact ⟨(left prior).1, (left prior).2, q⟩

theorem skip (head : EdgeTransfer info caller a b True) (tail : EdgeTransfer info caller b c Q) :
    EdgeTransfer info caller a c Q := by
  intro width
  obtain ⟨final, proof⟩ := (head.sequence tail) width
  exact ⟨final, fun edges => ⟨(proof edges).1, (proof edges).2.2⟩⟩

theorem scalar (bits : RoutineSet) (ctx : ReadEffects.Context) (e : ReadExpression) :
    EdgeTransfer info caller bits
      (unionCallees bits (ReadEffects.complete ctx e.term e.nested).directCallees) (ExpressionEdges info caller e) :=
  fun _ => ⟨union_width .., fun edges => ⟨edges.left, MaskEdges.expression edges.right⟩⟩

theorem procedure (bits : RoutineSet) (id : Nat) (pos : 0 < id) (bound : id ≤ maxRoutines) :
    EdgeTransfer info caller bits (bits.set (id - 1) true) (Direct info caller id) := by
  intro width
  refine ⟨(List.length_set ..).trans width, fun edges => ?_⟩
  have called : Direct info caller id := edges id ⟨pos, bound, by
    simp only [RoutineSet.get, List.getD_eq_getElem?_getD,
      List.getElem?_set_self (by omega : id - 1 < bits.length), Option.getD_some]⟩
  refine ⟨?_, called⟩
  rintro other ⟨positive, inside, present⟩
  by_cases same : id = other
  · exact same ▸ called
  · have distinct : id - 1 ≠ other - 1 := by omega
    exact edges other ⟨positive, inside, by
      simpa only [RoutineSet.get, List.getD_eq_getElem?_getD, List.getElem?_set_ne distinct] using present⟩

end EdgeTransfer
end
end Silver.Packages.ProtectedObjects.Locking
