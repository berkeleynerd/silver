module

public import Silver.ScalarWorkerPhysicalDomain
public import Silver.ScalarWorkerReaderBridge
public import Silver.ApplicationPackageProcedureStorage
public import Silver.ApplicationPackageDeclarationsReaderImports

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Physical
open Compose ApplicationUnits ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageSourceBridge (WrapperStorage)
open ScalarFunctions.Initializers.MainPhysical.Application
open StaticTasks

variable {ctx : CurrentTools.Context} {sources : Bundle}

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem original (units : ApplicationUnits.Native.Calls) (checked : ApplicationUnits.InterpretedSource units)
    (valid : sources.Valid) (kind : UnitKind) :
    (units.unitPrefix sources kind).bytes = sources.prefix kind :=
  congrArg ApplicationUnits.Native.SourceValue.bytes
    (ApplicationUnits.interpreted_prefix units checked sources valid kind)

/-- This direct Package_Signature_At call is a declaration, outside the
protected member loop. It retains both outputs on every return path. -/
def Signature (units : ApplicationUnits.Native.Calls) (storage : WrapperStorage) (s : Admission.Start ctx sources)
    (wanted : SignatureResult) : Prop :=
  SignatureNative.Current.body.Exec
    (SignatureNative.Current.functions {storage.assertions with base := modelSignatureCalls}
      ApplicationPackageNames.scopedNameFresh)
    {storage.procedures with appendFormal := appendFormal} storage.signatureBacking
    (SignatureNative.Current.inputLocals storage.signature
      (units.unitPrefix sources .packageSpecification).bytes s.spec.exports s.spec.info false false)
    (fun store => wanted = SignatureNative.projectResult store)

theorem signature_iff (units : ApplicationUnits.Native.Calls) (checked : ApplicationUnits.InterpretedSource units)
    (storage : WrapperStorage) (s : Admission.Start ctx sources)
    (wanted : SignatureResult) : Signature units storage s wanted ↔ wanted = s.signature := by
  unfold Signature
  rw [original units checked s.valid]
  exact signature_reader_exec ..

def ImportedSignature (units : ApplicationUnits.Native.Calls) (storage : WrapperStorage)
    (s : Admission.Start ctx sources) (calls : NameLibraries) (wanted : SignatureResult) : Prop :=
  SignatureNative.Current.body.Exec
    (SignatureNative.Current.functions
      ({storage.assertions with base := calls.signatureValidity modelSignatureCalls} : SignatureNative.Calls)
      (SignatureNative.Current.freshName calls.header.names))
    {storage.procedures with appendFormal := appendFormal} storage.signatureBacking
    (SignatureNative.Current.inputLocals storage.signature
      (units.unitPrefix sources .packageSpecification).bytes s.spec.exports s.spec.info false false)
    (fun store => wanted = SignatureNative.projectResult store)

/-- The same result with the interpreted lexical, scope and type
libraries, for any assertion dictionary and inactive storage. -/
theorem signature_imported (units : ApplicationUnits.Native.Calls) (checked : ApplicationUnits.InterpretedSource units)
    (storage : WrapperStorage)
    (s : Admission.Start ctx sources) (calls : NameLibraries) (wanted : SignatureResult) :
    ImportedSignature units storage s calls wanted ↔ wanted = s.signature := by
  unfold ImportedSignature
  have size := specification_prefix_valid sources s.valid .packageSpecification
  have first := SpecificationMetadataTypes.start ctx.booleans.condition size {units := sources.units}
    (specification_seed_typed sources s.valid.1)
  rw [s.entered] at first
  have spec := Specification.read_typed ctx.booleans.condition size s.first.exports first.2 s.first.info first.1
  rw [s.declared] at spec
  rw [original units checked s.valid]
  exact signature_imported_reader_exec calls storage.assertions storage.procedures storage.signatureBacking
    storage.signature _ size s.spec.exports spec.2 s.spec.info false wanted

theorem names_eq (units : ApplicationUnits.Native.Calls) (checked : ApplicationUnits.InterpretedSource units)
    (s : Admission.Start ctx sources) (c : Native.Lexical.Library) :
    ScalarReader.Bridge.readDeclarations c (units.unitPrefix sources .packageSpecification).bytes
      s.frame.position s.signature.info = s.names := by
  rw [original units checked s.valid]
  exact ScalarReader.Bridge.declarations_eq c (specification_prefix_valid sources s.valid .packageSpecification)
    s.frame.position s.signature.info

theorem valid_body (units : ApplicationUnits.Native.Calls) (checked : ApplicationUnits.InterpretedSource units)
    (valid : sources.Valid) :
    Names.ValidText (units.unitPrefix sources .packageBody).bytes := by
  rw [original units checked valid]
  exact specification_prefix_valid sources valid .packageBody

theorem workers_eq (units : ApplicationUnits.Native.Calls) (checked : ApplicationUnits.InterpretedSource units)
    (s : Admission.Start ctx sources) (c : Native.Lexical.Library)
    (result : CompletionResult) :
    ScalarReader.Bridge.readCompletions c (units.unitPrefix sources .packageBody).bytes
      (valid_body units checked s.valid) result.globals.position result.info s.names =
    ScalarReader.completions (sources.prefix .packageBody) result.globals.position result.info s.names := by
  rw [ScalarReader.Bridge.completions_eq, original units checked s.valid]

end Silver.Packages.ProtectedObjects.ScalarWorkers.Physical
