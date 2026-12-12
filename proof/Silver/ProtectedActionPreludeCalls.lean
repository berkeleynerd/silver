module

public import Silver.ProtectedPackageReaders
public import Silver.ScalarInitializerPackageLocalSource

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Predicate ApplicationPackageBodies

/-- The declaration walk evaluates to the same complete native result. -/
theorem LocalsAt.evaluated {c text h catalog state final}
    (source : LocalsAt c text h catalog state final) :
    enteredLocals c text h catalog state = some final := by
  induction source with
  | done state opening => rw [enteredLocals, ite_eq_left opening]
  | step state final opening fresh advances _ ih =>
    rw [enteredLocals, ite_eq_right (not_not_intro opening), ite_eq_right fresh, dite_eq_left advances]
    exact ih

/-- Local declarations inspect only primitive lexical readers and the object
callback. Replacing the later statement scanner cannot change this source walk. -/
theorem LocalsAt.rebind {c d text h catalog state final}
    (source : LocalsAt c text h catalog state final)
    (primitives : c.primitives = d.primitives) (objects : c.object = d.object) :
    LocalsAt d text h catalog state final := by
  induction source with
  | done state opening => exact .done state (by simpa only [← primitives] using opening)
  | step state final opening fresh advances _ ih =>
    refine .step state final ?_ ?_ ?_ ?_
    · simpa only [← primitives] using opening
    · simpa only [← primitives] using fresh
    · simpa only [← objects] using advances
    · simpa only [objects] using ih

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative

namespace Silver.Packages.ProtectedObjects.ActionSource
open Compose Predicate ApplicationPackageBodies
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

/-- The current callback's full scanner is unused during local declarations.
Both directions retain every rejected and accepted declaration result. -/
theorem current_locals {file : OriginalFile} {length reader cells base text h catalog state final} :
    enteredLocals (PackageReaders.completionCalls file length reader cells base).ordinary
      text h catalog state = some final ↔
    enteredLocals (PackageBody.ordinaryCalls file length reader cells base)
      text h catalog state = some final := by
  constructor <;> intro read
  · exact ((enteredLocals_source read).rebind
      (d := PackageBody.ordinaryCalls file length reader cells base) rfl rfl).evaluated
  · exact ((enteredLocals_source read).rebind
      (d := (PackageReaders.completionCalls file length reader cells base).ordinary) rfl rfl).evaluated

/-- Protected getter dispatch is disabled by the actual action header. The
current output fold therefore retains the ordinary physical output result. -/
theorem current_outputs (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    (base : OrdinaryCalls) (text : Source) (h : PackageHeader) (state : InitializationFrame)
    (locked : h.inAction = true) :
    Completion.installOutputs (PackageReaders.completionCalls file length reader cells base)
      text h h.catalog state =
    PackageNative.installOutputs (PackageBody.ordinaryCalls file length reader cells base)
      text h h.catalog state := by
  have role : h.catalog.role = .protectedAction := by
    simp only [PackageHeader.catalog, locked, ↓reduceIte]
  change Completion.installOutputs
    (Completion.originalGetterCalls file (PackageReaders.ordinary file length reader cells base))
    text h h.catalog state = _
  rw [Completion.outputs_ordinary _ _ _ _
    (Completion.originalGetter_action (file := file)
      (ordinary := PackageReaders.ordinary file length reader cells base) (text := text) role)]
  rfl

end Silver.Packages.ProtectedObjects.ActionSource
