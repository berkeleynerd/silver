module

public import Silver.ProtectedActionOutputs
public import Silver.ProtectedActionOutputSource

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Completion
open Compose Predicate PackageBindings ApplicationPackageBodies
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Initializers
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

/-- The current completion invokes the original protected getter branch with
the ordinary input policy. Its argument callbacks keep the caller's facts and
catalogue and use the same input reader as the scalar output fallback. -/
noncomputable def originalGetterCalls (file : OriginalFile) (ordinary : OrdinaryCalls) : Calls where
  ordinary := ordinary
  getter := fun text ctx position facts catalog kind =>
    UserCall.implementation.eval (CatalogOperands.fileAt file text) ctx catalog
      NativeInput.ordinary.mask NativeInput.ordinary.watch position kind
      (fun formal p => ordinary.input text ctx p facts catalog formal NativeInput.ordinary []) true

/-- An action's actual catalogue makes the original getter head reject before
any argument callback runs. This supplies the output bridge's guard directly
from the source reader, for every context and cursor. -/
theorem originalGetter_action {file ordinary text catalog}
    (locked : catalog.role = .protectedAction) (ctx position facts kind) :
    ((originalGetterCalls file ordinary).getter text ctx position facts catalog kind).after = 0 := by
  change (UserCall.implementation.eval (CatalogOperands.fileAt file text) ctx catalog
    NativeInput.ordinary.mask NativeInput.ordinary.watch position kind _ true).after = 0
  rw [Getter.action_invalid _ _ _ _ _ _ _ _ locked]
  rfl

end Silver.Packages.ProtectedObjects.Completion

namespace Silver.Packages.ProtectedObjects.ActionOutputs
open Compose Predicate PackageBindings ApplicationPackageBodies
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Occurrence.Mixed.ControlNative

/-- The complete current output prefix supplies scalar-only source rows and
cannot acquire another protected object while an action is held. Both native
passes remain present, including the zero-formal case and the accumulated
callee mask. No rejected-getter premise is supplied by the caller. -/
theorem current_source {file : OriginalFile} {length reader cells base h static before after}
    (locked : h.inAction = true)
    (closed : ClosedFunctionContext (PackageBody.context before))
    (same : SameDeclarations (CatalogDeclarations.lookup h.catalog (PackageBody.context before).arrayTypes) static)
    (parsed : Completion.installOutputs
      (Completion.originalGetterCalls file (PackageBody.ordinaryCalls file length reader cells base))
      file.prefixBytes h h.catalog before = some after) :
    ∃ rows evaluated,
      PackageBody.OutputsAt file h.signature.info h.catalog static
        (formalIndices h.item) before rows evaluated ∧
      ApplicationPackageFormalStorage.Stored evaluated.frame after.frame
        (ApplicationPackageFormalStorage.chosen true h.signature.info (formalIndices h.item)) ∧
      rows.all (fun row => actionExpression row.input.value) = true ∧
      after.reads = evaluated.reads ∧ after.initialized = evaluated.initialized ∧
      after.prefixCallees = evaluated.prefixCallees ∧ after.prefixAcquires = before.prefixAcquires := by
  have role : h.catalog.role = .protectedAction := by
    simp only [PackageHeader.catalog, locked, ↓reduceIte]
  have disabled := Completion.originalGetter_action
    (file := file) (ordinary := PackageBody.ordinaryCalls file length reader cells base)
    (text := file.prefixBytes) role
  rw [Completion.outputs_ordinary _ _ _ _ disabled] at parsed
  obtain ⟨rows, evaluated, source, stored, reads, initialized, callees, acquires⟩ :=
    PackageBody.installed_sequence same parsed
  exact ⟨rows, evaluated, source, stored, expressions role source closed,
    reads, initialized, callees, acquires.trans source.acquires⟩

end Silver.Packages.ProtectedObjects.ActionOutputs
