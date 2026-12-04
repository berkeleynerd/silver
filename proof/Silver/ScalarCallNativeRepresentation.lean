module

public import Silver.ScalarReadEffects
public import Silver.ScalarCallableVisibility

@[expose] public section

namespace Silver

/-- Function_Catalog.Formals has one source span for each index in
1 .. Formal_Count. Both offsets retain their subtypes for every role. -/
def ScalarFunctions.Visibility.FormalNamesTyped (names : List PackageBindings.NameSpan) : Prop :=
  names.length ≤ FunctionBindings.maxFormals ∧ ∀ name ∈ names, name.Typed

theorem ScalarFunctions.Visibility.FormalNamesTyped.empty :
    ScalarFunctions.Visibility.FormalNamesTyped [] :=
  ⟨Nat.zero_le _, fun _ member => False.elim (List.not_mem_nil member)⟩

/-- The present variant of Watched_Object carries a Name_Span and a scalar
kind. Its two offsets are Literal_Positions independently of source validity. -/
def ScalarReadEffects.WatchedObject.Typed : ScalarReadEffects.WatchedObject → Prop
  | none => True
  | some (name, _) => name.Typed

theorem PackageBindings.NameSpan.typed_of_valid {text : Source} {name : PackageBindings.NameSpan}
    (length : text.length ≤ maxSourceLength)
    (valid : (⟨name.first, name.after⟩ : Named.NameState).Valid text) : name.Typed := by
  rcases valid with ⟨first, after⟩ | ⟨_, ordered, last⟩
  · change name.first = 0 at first
    change name.after = 0 at after
    change name.first ≤ _ ∧ name.after ≤ _
    rw [first, after]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · exact ⟨Nat.le_trans (Nat.le_of_lt ordered) (Nat.le_trans last (Nat.succ_le_succ length)),
      Nat.le_trans last (Nat.succ_le_succ length)⟩

end Silver
