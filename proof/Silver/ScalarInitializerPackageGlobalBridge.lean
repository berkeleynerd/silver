module

public import Silver.ApplicationPackageDeclarationsObjectEquations
public import Silver.ApplicationPackageDeclarationsObjectSourceRequirements
public import Silver.ScalarExpressionNativeEquations
public import Silver.ScalarInitializerPackageGlobalProjection
public import Silver.ScalarInitializerPackageLocalExecution

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageObjectNative
open Compose ScalarExpression ScalarExpression.Native
open Occurrence ApplicationPackageDeclarations

/-- The omitted flow, execution context and catalogue satisfy the native
Read_Integer_Expression and tail-worker frame preconditions. -/
theorem global_inputs {text : Source} {names : ScalarExpression.Environment} {first after : Nat}
    (valid : ValidText text) (named : ValidEnvironment text names) (mask : ValidMask text first after) :
    OutputReader.TailContracts.FrameDomain text { names := [], dynamicFirst := 0, dynamicAfter := 0 }
      (valueFrame names first after {} [] true) :=
  ⟨rfl, valid, named, mask, ArrayBindings.ValidTable.emptyItems (ArrayBindings.valid_empty_types text),
    FunctionBindings.valid_empty text, IntegerSubtypes.valid_empty text, Nat.zero_le _, fun allowed => False.elim (allowed rfl)⟩

/-- The global Integer branch passes the declaration's two masks, omits the
array table and supplies Elaborating => True. Read_Integer_Expression returns
this value and its empty read effect at every legal cursor, including rejection. -/
theorem global_integer (calls : Native.Calls) (reader : OutputReader.FlatReader.Physical)
    (declarations : PhysicalEquations calls reader) {text : Source} {names : ScalarExpression.Environment} {first after p : Nat}
    (valid : ValidText text) (named : ValidEnvironment text names) (mask : ValidMask text first after)
    (within : p ≤ text.length + 1) :
    reader.expressionAt (valueFrame names first after {} [] true) text p true .allElements =
      ⟨calls.readExpression text p names first after true {} [] true .allElements, ScalarReadEffects.noReads⟩ := by
  obtain ⟨_, _, _, _, arrays, _⟩ := global_inputs valid named mask
  have initials : ArrayBindings.ValidInitials [] := by simp [ArrayBindings.ValidInitials]
  have source := declarations.declarations text valid names first after {} [] true named mask arrays initials
  have result := OutputReader.FlatReader.physical_default_table reader absentUserCall valid named mask arrays initials
    true true .allElements within source.bodies source.returns source.workers
  exact PackageNoCalls.of_fields (declarations.expression text valid p names first after true {} [] true .allElements
    within named mask arrays initials).symm (congrArg FullResult.reads result)

/-- One physical reader accounts for every global Integer call in the
importing library, with the original scalar result projection. -/
theorem global_integers (calls : Native.Calls) (equations : Native.Equations calls) :
    ∃ reader : OutputReader.FlatReader.Physical, ∀ {text : Source} {names : ScalarExpression.Environment} {first after p : Nat},
      ValidText text → ValidEnvironment text names → ValidMask text first after → p ≤ text.length + 1 →
      reader.expressionAt (valueFrame names first after {} [] true) text p true .allElements =
        ⟨calls.readExpression text p names first after true {} [] true .allElements, ScalarReadEffects.noReads⟩ := by
  obtain ⟨reader, declarations⟩ := equations.physical
  exact ⟨reader, fun valid names mask within => global_integer calls reader declarations valid names mask within⟩

/-- With both trailing arguments omitted, the current tree projects through
the original value callbacks on arbitrary parser states and source bytes.
Rejected declarations also return an empty mask. -/
theorem global_callback (base : ObjectNative.Calls) (other : Calls) (text : Source) (frame : ParserState)
    (info : PackageBindings.Metadata) (prior : ApplicationNative.Locals) :
    run {other with base := base.raw} text frame info false PackageNoCalls.noFunctions =
      ⟨ObjectNative.body.eval base.get (ObjectNative.inputLocals prior text frame info false), PackageBindings.emptyStateSet⟩ := by
  rw [global_projection, ObjectNative.denotation]

/-- In the ordinary local loop, the original five-argument object call passes
its active catalogue and the caller consumes both fields of its return. -/
theorem completion_local {profile scalarSpec} (source : ObjectSourceChecks.Checked profile scalarSpec)
    (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    (other : ExpressionFunctions.PackageNative.OrdinaryCalls) (frame : ParserState)
    (info : PackageBindings.Metadata) (catalog : Visibility.Catalog) :
    let calls := PackagePhysical.calls file reader cells
    let value := (PackagePhysical.withObjects file length reader cells other).object file.prefixBytes frame info true catalog
    (⟨value.result, value.reads⟩ : Result) =
      ((parsed calls (initial calls file.prefixBytes frame info true catalog)).map (finish calls)).getD {} :=
  source.stages _ _ _ _ true catalog

end Silver.ScalarFunctions.Initializers.PackageObjectNative
