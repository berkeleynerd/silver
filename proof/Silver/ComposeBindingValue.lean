module

public import Silver.ComposeAtomAdmission
public import Silver.ScalarReadEffects

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeText

/-- The native Value_Result passed to Add_Binding carries both its admission
fields and the complete read effect from the original expression. -/
structure Atom extends Compose.ValueResult where
  reads : ScalarReadEffects.ReadEffect

/-- Complete Expression_At result, including the read effect copied by a
String declaration into its Value_Result. -/
structure Result extends Compose.ExpressionResult where
  reads : ScalarReadEffects.ReadEffect

end Silver.ScalarFunctions.Occurrence.Mixed.NativeText

namespace Silver.Compose

abbrev BindingValue := ScalarFunctions.Occurrence.Mixed.NativeText.Atom
abbrev TextResult := ScalarFunctions.Occurrence.Mixed.NativeText.Result

def ValueResult.withReads (value : ValueResult) (reads : ScalarReadEffects.ReadEffect) : BindingValue :=
  ⟨value, reads⟩

/-- Extend geometry in the value-only model, or represent an Ada aggregate
whose Reads field is explicitly No_Reads. -/
def ValueResult.withNoReads (value : ValueResult) : BindingValue :=
  value.withReads ScalarReadEffects.noReads

def ExpressionResult.withNoReads (value : ExpressionResult) : TextResult :=
  ⟨value, ScalarReadEffects.noReads⟩

end Silver.Compose
