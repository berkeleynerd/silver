module

public import Silver.ScalarControlBodyRebinding
public import Silver.ScalarControlOrdinarySourceTrace
public import Silver.ScalarCallCatalogDeclarations
public import Silver.ScalarInitializerReachedReaders

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.ClosedPhysical
open Predicate Compose Occurrence Occurrence.Mixed ExpressionFunctions ApplicationPackages

/-- A closed routine has no dynamic command-line name. The two native source
offsets are both zero and every other field is the physical body context. -/
def nativeContext (c : ParseContext) : Predicate.Native.Context :=
  ⟨c.names, 0, 0, c.scalarNames, c.declarationCount, c.arrayNames, c.subtypeHiding,
    c.booleanNames, c.trueHidden, c.falseHidden, c.elaborating, c.maskFirst, c.maskAfter,
    c.pure, c.outerIntegerHidden, c.arrayTypes, c.contextFirst, c.packageFirst, c.packageAfter,
    c.ioHidden, c.argumentsHidden, c.procedureEffects⟩

theorem nativeContext_model (c : ParseContext) (closed : c.hasArguments = false) : (nativeContext c).model = c := by
  cases c
  cases closed
  rfl

noncomputable def machine (file : OriginalFile) (ctx : ParseContext) (tables : Visibility.Catalog → Bodies) :
    ControlNative.Ordinary.OriginalBody file :=
  ⟨nativeContext ctx, ⟨tables, fun initials c facts => c.flow facts initials, fun _ c => initializerLengths file.prefixBytes c⟩,
    localLayout⟩

/-- The actual closed routine fixes its original file, native offsets,
preceding declarations, installed procedures, starting scan, stop and mode.
The statement decoder retains all of these operands across nested calls. -/
abbrev SourceTrace (file : OriginalFile) (ctx : ParseContext) (cat : Visibility.Catalog)
    (procedures : ProcedureBindings.Metadata) (static : Bodies) (before : ApplicationScan)
    (stop : BodyStop) (required : Bool) (code : ControlBlocks.Block) : Prop :=
  let tables := ControlNative.Ordinary.atCatalog (fun c => CatalogDeclarations.lookup c ctx.arrayTypes) cat static
  ControlNative.Ordinary.SourceTrace (machine file ctx tables) ⟨file.prefixBytes, ctx, cat, procedures⟩ before stop required code

theorem SourceTrace.unique {file ctx cat procedures static before stop required left right}
    (a : SourceTrace file ctx cat procedures static before stop required left)
    (b : SourceTrace file ctx cat procedures static before stop required right) : left = right :=
  ControlNative.Ordinary.SourceTrace.unique a b

end Silver.ScalarFunctions.Initializers.ClosedPhysical
