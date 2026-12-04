module

public import Silver.ScalarInitializerStringValue
public import Silver.ScalarInitializerStringOrdered

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.StringReader
open Occurrence Occurrence.Mixed NativeText Compose Predicate OutputStatement

private theorem single {e s piece z} (one : Steps e s [piece] z) :
    s.admits e piece.value.toValueResult ∧ z = s.append e piece.value.toValueResult := by
  cases one with
  | cons ok stop => cases stop; exact ⟨ok, rfl⟩

/-- Recover the estimate of the actual source grouping while the native scan
continues from its outer prefix. A subtree may be parenthesized on either side
of a concatenation, so its geometry is tracked independently of that prefix. -/
theorem tree_checked {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand) (bodies : Bodies)
    (flow : Flow) (caller : Caller) (checker : Checker) {test kind p v pieces}
    (tree : TextTree origin.names g test kind p v pieces)
    (metadata : NamesBoundsValid origin.names.names) (count : origin.names.names.length ≤ maxBindings)
    (bounded : p ≤ text.length + 1)
    (covered : ComponentChecks origin.names bodies flow v.value.term.components checker)
    (selected : ∀ x ∈ pieces, x.value = ValueAtom.read text origin.names x.position (integer origin g bodies flow))
    (exactLength : ∀ x ∈ pieces, Exact x.value.toValueResult.lengthSummary)
    (prior : Geometry) (valid : prior.Valid) (paid : Nat) (named : Bool) (charged : paid = 0 → prior.capacity = 0)
    (fit : prior.capacity + capacity (lengths pieces) ≤ maxSourceLength) {out : Fields}
    (scan : Steps true (prior.fields paid named) pieces out) :
    ∃ shape, shape.Valid ∧ shape.capacity = capacity (lengths pieces) ∧
      v.value.term.term.check (TextNames.ofBindings origin.names.names) caller checker flow = some shape.estimate ∧
      out = (prior.combine shape).fields out.operands (named || v.value.term.term.nonliteral) ∧ out.operands ≠ 0 := by
  induction tree generalizing prior paid named out with
  | @atom start value piece _ source atPosition _ _ =>
    obtain ⟨admitted, endAt⟩ := single scan
    have after : piece.value.after ≠ 0 := fun bad => admitted (Or.inl bad)
    have size : piece.value.staticLength ≤ maxSourceLength := by
      have available := Nat.le_of_not_gt (fun large => admitted (Or.inr (Or.inr (Or.inr (Or.inl large)))))
      exact Nat.le_trans available (Nat.sub_le ..)
    have chose := (selected piece List.mem_cons_self).trans (by rw [atPosition])
    have exactPart := exactLength piece List.mem_cons_self
    rw [chose] at after size exactPart
    obtain ⟨shape, leaf⟩ := value_original origin g bodies flow caller checker source bounded metadata count covered after size exactPart
    rw [← chose] at leaf
    have total : shape.capacity = capacity (lengths [piece]) := by
      have same := congrArg ValueResult.lengthSummary leaf.native
      rw [Geometry.atom_length] at same
      simp only [lengths, LengthSummary.add_zero, ← same]
      exact shape.estimate_capacity.symm
    refine ⟨shape, leaf.valid, total, leaf.checked, ?_, ?_⟩
    · rw [endAt]
      change (prior.fields paid named).append true piece.value.toValueResult =
        (prior.combine shape).fields (paid + piece.value.operands) (named || value.value.term.term.nonliteral)
      rw [← leaf.named]
      exact (congrArg ((prior.fields paid named).append true) leaf.native).symm.trans
        (Geometry.append_fields paid named piece.value.toValueResult valid charged (total ▸ fit))
    · rw [endAt]
      change paid + piece.value.operands ≠ 0
      have := leaf.operands
      omega
  | group opening _ _ ih =>
    exact ih (symbol_extent bounded opening).2 covered selected exactLength prior valid paid named charged fit scan
  | first _ ih => exact ih bounded covered selected exactLength prior valid paid named charged fit scan
  | @append _ left right _ a b front amp back il ir =>
    have sum : capacity (lengths (a ++ b)) = capacity (lengths a) + capacity (lengths b) := by
      rw [lengths_append, capacity_add]
    rw [sum] at fit
    obtain ⟨middle, walkLeft, walkRight⟩ := scan.split
    obtain ⟨l, lv, lc, lt, lm, paidMid⟩ := il bounded (fun c h => covered c (List.mem_append_left _ h))
      (fun x h => selected x (List.mem_append_left _ h)) (fun x h => exactLength x (List.mem_append_left _ h))
      prior valid paid named charged (by omega) walkLeft
    have room : prior.capacity + l.capacity ≤ maxSourceLength := by omega
    have midCap := Geometry.capacity_combine room
    rw [lm] at walkRight
    obtain ⟨r, rv, rc, rt, rm, paidOut⟩ := ir (symbol_extent (front.extent bounded).2 amp).2
      (fun c h => covered c (List.mem_append_right _ h)) (fun x h => selected x (List.mem_append_right _ h))
      (fun x h => exactLength x (List.mem_append_right _ h))
      (prior.combine l) (Geometry.valid_combine valid lv) middle.operands (named || left.value.term.term.nonliteral)
      (fun zero => (paidMid zero).elim) (by omega) walkRight
    have localFit : l.capacity + r.capacity ≤ maxSourceLength := by omega
    refine ⟨l.combine r, Geometry.valid_combine lv rv, (Geometry.capacity_combine localFit).trans (by omega), ?_, ?_, paidOut⟩
    · change (TextTerm.concatenate left.value.term.term right.value.term.term).check _ caller checker flow = _
      simp only [TextTerm.check, lt, rt, Bind.bind, Option.bind]
      exact Geometry.concatenate lv rv localFit
    · rw [Geometry.combine_assoc, Bool.or_assoc] at rm
      exact rm

end Silver.ScalarFunctions.Initializers.StringReader
