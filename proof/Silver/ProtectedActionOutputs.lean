module

public import Silver.ProtectedCompletion
public import Silver.ProtectedGetterReading

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Getter
open PackageBindings ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarReadEffects ScalarExpression.Native

/-- The protected getter branch rejects an action's actual catalogue before
reading any argument. No property of the supplied argument callback is needed. -/
theorem head_action_none {text ctx catalog mask position kind}
    (locked : catalog.role = .protectedAction) :
    UserCall.implementation.head text ctx catalog mask position kind true = none := by
  cases read : UserCall.implementation.head text ctx catalog mask position kind true with
  | none => rfl
  | some header =>
    obtain ⟨id, _, selected⟩ := (header_iff.mp read).selected
    have caller := selected.slot.2.2.2.2
    simp only [locked, reduceCtorEq, or_self] at caller

theorem action_invalid (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (watch : WatchedObject) (position : Nat) (kind : FunctionBindings.ScalarKind)
    (input : FunctionBindings.Formal → Nat → NativeInput.Result)
    (locked : catalog.role = .protectedAction) :
    UserCall.implementation.eval file ctx catalog mask watch position kind input true = fullInvalid := by
  unfold UserCall.Body.eval
  rw [head_action_none locked]

end Silver.Packages.ProtectedObjects.Getter

namespace Silver.Packages.ProtectedObjects.Completion
open Compose Predicate PackageBindings ApplicationPackageBodies
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

/-- Once the actual protected-head guard rejects this action, its leading
output assignment has exactly the ordinary scalar reader's result. The
incoming acquisition flag and all accumulated callee bits survive. -/
theorem outputState_ordinary (calls : Calls) (text : Source) (catalog : Visibility.Catalog)
    (disabled : ∀ ctx position facts kind, (calls.getter text ctx position facts catalog kind).after = 0)
    (formal : Formal) (state : InitializationFrame) :
    outputState calls text catalog formal state = PackageNative.outputState calls.ordinary text catalog formal state := by
  simp [outputState, outputValue, PackageNative.outputState, disabled]

theorem outputs_ordinary (calls : Calls) (text : Source) (h : PackageHeader) (catalog : Visibility.Catalog)
    (disabled : ∀ ctx position facts kind, (calls.getter text ctx position facts catalog kind).after = 0)
    (state : InitializationFrame) :
    installOutputs calls text h catalog state = PackageNative.installOutputs calls.ordinary text h catalog state := by
  simp only [installOutputs, PackageNative.installOutputs, outputState_ordinary calls text catalog disabled]

theorem output_acquisition {calls : Calls} {text catalog formal before after}
    (disabled : ∀ ctx position facts kind, (calls.getter text ctx position facts catalog kind).after = 0)
    (read : outputState calls text catalog formal before = some after) :
    after.prefixAcquires = before.prefixAcquires := by
  rw [outputState_ordinary calls text catalog disabled] at read
  dsimp only [PackageNative.outputState] at read
  split at read
  · cases read; rfl
  · split at read
    · contradiction
    · split at read
      · contradiction
      · split at read
        · contradiction
        · cases read; rfl

/-- Rejection of every getter head means that neither the scalar output pass
nor the subsequent formal-binding pass can introduce a lock acquisition.
The incoming flag is retained even for arbitrary raw helper inputs. -/
theorem outputs_acquisition {calls : Calls} {text h catalog before after}
    (disabled : ∀ ctx position facts kind, (calls.getter text ctx position facts catalog kind).after = 0)
    (read : installOutputs calls text h catalog before = some after) :
    after.prefixAcquires = before.prefixAcquires := by
  have fold (indices : List Nat) : ∀ start out,
      indices.foldlM (fun state i => outputState calls text catalog (h.signature.info.parameterAt i) state) start =
        some out → out.prefixAcquires = start.prefixAcquires := by
    induction indices with
    | nil => intro start out same; cases same; rfl
    | cons i rest ih =>
      intro start out parsed
      obtain ⟨middle, head, tail⟩ := Option.bind_eq_some_iff.mp parsed
      exact (ih middle out tail).trans (output_acquisition disabled head)
  unfold installOutputs at read
  split at read
  · cases read; rfl
  · obtain ⟨initialized, prefixRead, rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨frame, _, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    exact fold (formalIndices h.item) before initialized prefixRead

/-- The current full return read shares the ordinary checked-return contract,
including watched-object, validity and direct-callee effects. -/
theorem return_ordinary (calls : Calls) (text : Source) (h : PackageHeader) (ctx : ParseContext)
    (scanned : ApplicationPackages.ApplicationScan) :
    checkedReturn calls text h ctx scanned = PackageNative.checkedReturn calls.ordinary text h.catalog h ctx scanned := rfl

end Silver.Packages.ProtectedObjects.Completion
