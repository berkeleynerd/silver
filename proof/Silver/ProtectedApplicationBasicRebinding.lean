module

public import Silver.ProtectedApplicationBasicOriginal
public import Silver.ScalarControlBodyReaders

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ApplicationBasic
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ControlNative

attribute [local irreducible] ProcedureCallNative.run ProcedureCallNative.originalRead

/-- The protected getter and acquiring procedure use the same original input
callback. Retaining declarations preserves that callback on every argument,
together with the complete ordinary branch and body-validity check. -/
theorem originalCalls_rebind {file} (site : BasicStatement.Site file) {bodies}
    (same : BodyDeclarations.Agree site.sources bodies) :
    originalCalls site = originalCalls {site with sources := BodyDeclarations.replace site.sources bodies} := by
  rcases site with ⟨sources, ctx, catalog, locals, before⟩
  dsimp only [originalCalls]
  rw [BodyDeclarations.procedure same, BodyDeclarations.basic same ctx catalog locals before]
  rfl

/-- Rebinding semantic bodies changes no result of the current wrapper. This
includes successful protected calls, every rejecting branch and the complete
incoming and returned masks, flow, permission and acquisition fields. -/
theorem read_rebind {file} (site : BasicStatement.Site file) {bodies}
    (same : BodyDeclarations.Agree site.sources bodies) :
    read site = read {site with sources := BodyDeclarations.replace site.sources bodies} := by
  change implementation.eval (originalCalls site) (frame site) =
    implementation.eval (originalCalls {site with sources := BodyDeclarations.replace site.sources bodies}) (frame site)
  rw [originalCalls_rebind site same]

end Silver.Packages.ProtectedObjects.ApplicationBasic
