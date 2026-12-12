module

public import Silver.ApplicationPackageDeclarationsReaderExecution

@[expose] public section

namespace Silver.ApplicationPackageSourceBridge
open Compose Compose.Expressions ApplicationNative ApplicationUnits
open ApplicationAdmission ApplicationPackageDeclarations ApplicationPackageBodies

/-- Uninitialized locals and inactive table cells for the called procedures.
None of these values carries a predicate about the source or a parser result. -/
structure WrapperStorage where
  charge : Source → Nat → Compose.Expressions.Locals
  specification : ApplicationNative.Locals
  specificationBacking : Control.Backing
  signature : ApplicationNative.Locals
  signatureBacking : Control.Backing
  assertions : SignatureNative.Calls
  procedures : ApplicationPackageProcedure.ProcedureCalls
  unit : ApplicationNative.Locals
  main : ApplicationNative.Locals
  state : ApplicationNative.Locals

instance : Inhabited WrapperStorage where
  default :=
    let locals : ApplicationNative.Locals := fun ty _ => ty.default
    let cells : Control.Backing := ⟨fun _ _ => {}, fun _ _ => {}, fun _ _ => {}, fun _ _ => {}⟩
    { charge := fun _ _ ty _ => ty.default
      specification := locals, specificationBacking := cells
      signature := locals, signatureBacking := cells
      assertions := ⟨modelSignatureCalls, fun _ _ => false, fun _ _ => false⟩
      procedures := {signature := readSignature, appendFormal, completion := fun _ globals info => ⟨globals, info⟩}
      unit := locals, main := locals, state := locals }

namespace InterpretedSource
/-- Read an out-parameter observation from the native execution relation.
The callee contracts below prove existence and uniqueness on the reached domains. -/
noncomputable def returnedValue {α : Type} (returns : α → Prop) (fallback : α) : α := by
  classical
  exact if existsReturn : ∃ value, returns value then existsReturn.choose else fallback

theorem returnedValue_eq {α : Type} (returns : α → Prop) (fallback value : α)
    (determined : ∀ result, returns result ↔ result = value) :
    returnedValue returns fallback = value := by
  have existsReturn : ∃ result, returns result := ⟨value, (determined value).mpr rfl⟩
  unfold returnedValue
  rw [dite_eq_left existsReturn]
  exact (determined _).mp existsReturn.choose_spec

end InterpretedSource
end Silver.ApplicationPackageSourceBridge
