module

public import Silver.ProtectedCurrentReading

@[expose] public section
noncomputable section

namespace Silver.ApplicationAdmission.Current
open Compose ApplicationUnits ApplicationPackageDeclarations
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers
open ScalarFunctions.Occurrence.Mixed ScalarFunctions.ExpressionFunctions.PackageNative
open MainPhysical

/-- Current package readers and full physical Main workers share the original
outer admission guards, budget policy and source callbacks. -/
def fullCalls (physical : ConditionNative.Reached.PhysicalLibrary)
    (reader : BooleanElaboration.Native.Reader) (sources : Bundle)
    (represented : sources.Representable) (cells : ArrayBindings.InitializerCells.Storage)
    (base : OrdinaryCalls) (unitAmbient mainAmbient : ApplicationNative.Locals)
    (other : Calls) (mainOther : ApplicationPackageMain.Calls) : Calls :=
  packageReaders reader (.packed sources .packageBody) (Application.bodyLength represented)
    cells base unitAmbient {other with packageMain := physicalMain physical mainOther mainAmbient}

/-- Acceptance of the original typed wrapper constructs its actual package
history and the linked routine/Main reading. No completed semantic prefix,
installed library, Main source witness or process input is assumed. -/
theorem native_reading (physical : ConditionNative.Reached.PhysicalLibrary)
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    (base : OrdinaryCalls) (unitAmbient mainAmbient : ApplicationNative.Locals)
    (other : Calls) (mainOther : ApplicationPackageMain.Calls) (locals : ApplicationNative.Locals)
    (represented : (locals .bundle "sources").Representable) :
    let sources := locals .bundle "sources"
    let callbacks := fullCalls physical reader sources represented cells base unitAmbient mainAmbient other mainOther
    let answer := Native.analyzeBody.eval (Native.modelCallees callbacks) locals
    answer.accepted = true →
      ∃ parsed : ParsedPackage reader (.packed sources .packageBody) (Application.bodyLength represented)
          cells base unitAmbient callbacks sources answer,
        Nonempty (MainReading physical parsed mainOther mainAmbient) := by
  dsimp only
  rw [Native.analyzeBody_meaning]
  intro accepted
  have trace := analyzeApplication_trace accepted
  obtain ⟨parsed⟩ := analyzed_package_history reader (.packed (locals .bundle "sources") .packageBody)
    (Application.bodyLength represented) cells base unitAmbient
    {other with packageMain := physicalMain physical mainOther mainAmbient}
    (locals .bundle "sources") represented accepted
  exact ⟨parsed, parsed.checked_reading physical mainOther ⟨represented, trace.layout⟩ mainAmbient parsed.main accepted⟩

end Silver.ApplicationAdmission.Current
