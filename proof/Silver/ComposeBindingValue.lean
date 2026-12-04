module

public import Silver.ComposeAtomAdmission
public import Silver.ScalarReadEffects

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeText

/-- The native Value_Result passed to Add_Binding carries both its admission
fields and the complete read effect from the original expression. -/
structure Atom extends Compose.ValueResult where
  reads : ScalarReadEffects.ReadEffect

end Silver.ScalarFunctions.Occurrence.Mixed.NativeText

namespace Silver.Compose

abbrev BindingValue := ScalarFunctions.Occurrence.Mixed.NativeText.Atom

def ValueResult.withReads (value : ValueResult) (reads : ScalarReadEffects.ReadEffect) : BindingValue :=
  ⟨value, reads⟩

/-- The geometry-only readers in Compose have no embedded validity query. -/
def ValueResult.withNoReads (value : ValueResult) : BindingValue :=
  value.withReads ScalarReadEffects.noReads

end Silver.Compose
