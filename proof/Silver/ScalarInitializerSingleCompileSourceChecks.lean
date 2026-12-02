module

public import Silver.ScalarInitializerSingleCompile
public import Silver.ScalarInitializerSingleSourceChecks
public import Silver.ScalarInitializerSingleCompileMetadataSourceChecks

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single

/-- The original Output_Profile files supply the form bodies, Read_Form
contract, public selector contracts and both routine-table selections used by
Compile. The physical root and the verified native postconditions are shared
by admission, the report inputs and every invocation of this Main. -/
theorem actual_compile :
    Checked Source.outputBodyTokens ∧ SpecChecked Source.outputSpecTokens ∧
    MetadataChecked Source.outputSpecTokens Source.outputBodyTokens ∧
    ∀ (readers : FormReaders) (budget : Source → Bool) (valid : Source → Predicate.ScanResult → Prop),
      FormEquations readers budget valid → ∀ text result,
      PublicContracts (readers.bind budget) text result → result.accepts = true →
      CompileExecution budget text result :=
  ⟨actual_checked, actual_spec_checked, actual_metadata_checked,
    fun _ _ _ source _ _ wrappers accepted => accepted_compile source wrappers accepted⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
