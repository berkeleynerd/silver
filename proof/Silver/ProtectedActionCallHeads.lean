module

public import Silver.ProtectedGetterHead
public import Silver.ScalarCallMixedPrimaries

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionCallHeads
open PackageBindings ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed

/-- The original ordinary head relation has no visible catalogue prefix
inside an action, whether the written spelling is bare or qualified. -/
theorem no_ordinary_head {text ctx catalog mask position callee after}
    (locked : catalog.role = .protectedAction) :
    ¬Visibility.HeadAt text ctx catalog mask position callee after := by
  rintro ⟨ref, pre, _, visible, _, _⟩
  cases pre <;> simp only [Visibility.VisiblePrefix, locked, and_false] at visible

theorem no_written_call {α : Type} {text : Text} {ctx catalog mask}
    {g : InputGrammar text.bytes α} {position kind} {call : WrittenCall α}
    (locked : catalog.role = .protectedAction) :
    ¬WrittenCallAt text ctx catalog mask g position kind call :=
  fun source => no_ordinary_head locked source.header.head

/-- A successful physical scalar primary in an action must have taken its
non-call arm. A failed call head cannot create a hypothetical source call. -/
theorem primary_leaf {file ctx catalog mask choose child kind leaf position value}
    (locked : catalog.role = .protectedAction)
    (source : PrimaryAt file ctx catalog mask choose child kind leaf position value) :
    choose position = false ∧ leaf.At position value := by
  cases source with
  | leaf selected source => exact ⟨selected, source⟩
  | call _ source => exact False.elim (no_written_call locked source)

/-- Protected getters resolve only at Main or an ordinary procedure caller;
the resolver itself excludes another acquisition inside the locked body. -/
theorem no_protected_head {scope text ctx position kind identity after}
    (locked : scope.role = .protectedAction) :
    ¬Resolution.Selected scope text ctx position kind identity after := by
  intro source
  have caller := source.slot.2.2.2.2
  simp only [locked, reduceCtorEq, or_self] at caller

end Silver.Packages.ProtectedObjects.ActionCallHeads
