module

public import Silver.ScalarCallNativeRepresentation
public import Silver.ScalarProcedureCallNativePayload
public import Silver.PredicateNativeState

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Compose Predicate PackageBindings ScalarReadEffects

/-- Writable_Identity takes the defining name from the selected Integer or
Boolean binding. The model's default cell also carries zero offsets. -/
theorem watched_typed {text : Source} {c : Predicate.Native.Context} (size : Expressions.ValidText text)
    (valid : Predicate.Native.ValidContext text c) (target : ProcedureActualResult) :
    WatchedObject.Typed (watched c.model target) := by
  unfold watched
  split
  · trivial
  split
  · change (NameSpan.mk (ScalarExpression.binding c.scalarNames target.scalar).first
      (ScalarExpression.binding c.scalarNames target.scalar).after).Typed
    simp only [ScalarExpression.binding, List.getD_eq_getElem?_getD]
    cases selected : c.scalarNames[target.scalar - 1]? with
    | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | some row =>
      have fields := valid.2.2.1.2 row (List.mem_of_getElem? selected)
      exact NameSpan.typed_of_valid size.2 (.inr ⟨fields.1, fields.2.1, fields.2.2.1⟩)
  split
  · change (NameSpan.mk (BooleanBindings.binding c.booleanNames target.flag).first
      (BooleanBindings.binding c.booleanNames target.flag).after).Typed
    simp only [BooleanBindings.binding, List.getD_eq_getElem?_getD]
    cases selected : c.booleanNames[target.flag - 1]? with
    | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | some row =>
      have fields := valid.booleans.2 row (List.mem_of_getElem? selected)
      exact NameSpan.typed_of_valid size.2 (.inr ⟨fields.1, fields.2.1, fields.2.2.1⟩)
  · trivial

/-- The replay policy obtains its watch from the writable payload of this
call. Failed targets and expression payloads carry no watch. -/
theorem payload_watch_typed {s : Site} {c : Predicate.Native.Context} (same : s.ctx = c.model)
    (size : Expressions.ValidText s.text.bytes) (valid : Predicate.Native.ValidContext s.text.bytes c)
    (read : ReadInput) (p : Nat) (formal : ProcedureBindings.Formal) :
    WatchedObject.Typed (payloadBody.eval s read p formal).object := by
  simp only [PayloadBody.eval, payloadBody, PayloadArm.eval]
  split
  · split <;> trivial
  · split
    · trivial
    · change WatchedObject.Typed (watched s.ctx (s.target p formal))
      rw [same]
      exact watched_typed size valid _

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
