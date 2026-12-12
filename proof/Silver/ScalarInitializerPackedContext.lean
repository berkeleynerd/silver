module

public import Silver.ScalarCallPhysicalLibrary
public import Silver.ScalarInitializerPackedToolAssurance
public import Silver.ScalarInitializerPackedNativeCalls
public import Silver.ProtectedPackedOuter
public import Silver.StaticBooleanActualSource
public import Silver.ScalarInitializerPackagePhysicalReaders
public import Silver.ScalarCallReachedDeclarations

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Predicate Occurrence Occurrence.Mixed
open ConditionNative ConditionNative.Reached
open BooleanElaboration.Native.SourceImports
open Silver.ApplicationPackageOriginal.OriginalTools (Tools)

/-- Static_Boolean_Relation passes the scalar names explicitly and omits
Exec_Context. It calls the same physical Integer implementation on its own
default argument frame. -/
structure PackedReaders where
  physical : PhysicalLibrary

theorem PackedReaders.defaults (r : PackedReaders) (text : Source) (valid : Expressions.ValidText text)
    (names : ScalarExpression.Environment) (named : ScalarExpression.ValidEnvironment text names) :
    (∀ mode, ScalarExpression.Native.OutputReader.FlatReader.BodyEquations r.physical.integer r.physical.user
      (Current.integerFrame names) text mode) ∧
    (∀ mode, ScalarExpression.Native.OutputReader.FlatReader.Returns r.physical.integer
      (Current.integerFrame names) text mode) ∧
    (∀ mode, ScalarExpression.Native.OutputReader.TailContracts.Refines
      (r.physical.integer.readers mode) (r.physical.integer.groups mode) (Current.integerFrame names) text) :=
  r.physical.rawInteger _ _ _ (ScalarExpression.Native.OutputReader.FlatReader.default_frame_contracts valid named
    (first := 0) (after := 0) (Or.inl ⟨rfl, rfl⟩)
    (ArrayBindings.ValidTable.emptyItems (ArrayBindings.valid_empty_types text))
    (show ArrayBindings.ValidInitials [] by simp [ArrayBindings.ValidInitials]) true)

def PackedReaders.static (r : PackedReaders) : Current.Library :=
  Current.Library.fromSource BooleanElaboration.Native.SourceChecks.actual_checked Predicate.Native.modelCalls
    (by constructor <;> intros <;> rfl) ⟨r.physical.integer, r.physical.user, r.defaults⟩

/-- The native frame fixes the source bytes, caller context, cells, catalogue
and policy. Its flow comes from these cells at every subsequent condition. -/
def packedSite (file : OriginalFile) (context : Predicate.Native.Context)
    (cells : ArrayBindings.InitializerCells.Storage) (catalog : Visibility.Catalog) (policy : NativeInput.Policy)
    (definitions : List Definition) (packages : List Packages.SummaryRoutineEntry) (capture : ScalarFunctions.Frame) : Site file :=
  ⟨context, cells, catalog, policy, fun f => ArrayBindings.InitializerCells.flow context.model f cells,
    definitions, packages, capture⟩

theorem packedSite_facts {file ctx cells catalog policy definitions packages capture}
    (tables : Tables (packedSite file ctx cells catalog policy definitions packages capture)) :
    InvocationFacts (packedSite file ctx cells catalog policy definitions packages capture) :=
  ⟨tables, fun _ _ _ => rfl⟩

/-- Return both physical scalar results as seen by the native caller on its
catalogue. The earlier executable declarations and catalogue agree on just
the information that the original reader consults. -/
theorem packed_catalogue_operands (r : PackedReaders) {file : OriginalFile} (s : Site file)
    (facts : InvocationFacts s)
    (same : SameDeclarations (CatalogDeclarations.lookup s.catalog s.context.model.arrayTypes) s.bodies)
    (p : Nat) (flow : ActiveFlow) (count : Nat) (started : file.first ≤ p)
    (legal : s.inputs.outputDomain p flow count) :
    let calls := NativeInput.callsAt file s.context.model s.catalog s.policy flow s.model
      (CatalogDeclarations.lookup s.catalog s.context.model.arrayTypes) s.lengths
    r.physical.integerAt s.inputs flow p = calls.integer p ∧
      ((r.physical.out.read .condition s.inputs p flow count).value,
       (r.physical.out.read .condition s.inputs p flow count).reads) = calls.boolean p := by
  dsimp only
  rw [NativeInput.callsAt_declarations file s.context.model s.catalog s.policy flow s.model s.lengths same]
  exact r.physical.callsAt s facts p flow count started legal

theorem packed_catalogue_input (r : PackedReaders) {file : OriginalFile} (s : Site file)
    (facts : InvocationFacts s)
    (same : SameDeclarations (CatalogDeclarations.lookup s.catalog s.context.model.arrayTypes) s.bodies)
    (formal : FunctionBindings.Formal) (p : Nat) (flow : ActiveFlow) (started : file.first ≤ p)
    (legal : s.inputs.outputDomain p flow flow.count) :
    NativeInput.implementation.eval (r.physical.inputCalls file s.inputs flow) formal p =
      NativeInput.implementation.eval (NativeInput.callsAt file s.context.model s.catalog s.policy flow s.model
        (CatalogDeclarations.lookup s.catalog s.context.model.arrayTypes) s.lengths) formal p := by
  rw [NativeInput.callsAt_declarations file s.context.model s.catalog s.policy flow s.model s.lengths same]
  exact r.physical.input_callsAt s facts formal p flow started legal

/-- The original Entered/Analyze call sets the same packed argument in every
reader. The static and executable scalar helpers come from one library. -/
noncomputable def PackedReaders.context (r : PackedReaders) (outer : OuterReaders) (base : Imports)
    (ambient : ApplicationNative.Locals) (storage : ApplicationPackageSourceBridge.WrapperStorage) : CurrentTools.Context :=
  ⟨outer.install base, r.physical, r.static, Source.outputBodyTokens,
    BooleanElaboration.Native.SourceChecks.actual_checked, ambient, storage.unit, storage.main⟩

theorem PackedReaders.admitted (r : PackedReaders) (outer : OuterReaders) (base : Imports)
    (units : ApplicationUnits.Native.Calls) (source : ApplicationUnits.InterpretedSource units)
    (storage : ApplicationPackageSourceBridge.WrapperStorage) (ambient : ApplicationNative.Locals)
    (sources : ApplicationUnits.Bundle) (represented : sources.Representable) :
    let ctx := r.context outer base ambient storage
    let actual := CurrentOuter.callees outer units storage (ctx.callbacks sources represented)
    (ApplicationAdmission.Native.analyzeBody.eval actual (ctx.locals sources)).accepted = true →
      ctx.Admitted sources := by
  dsimp only
  intro accepted
  exact ⟨represented, (congrArg ApplicationAdmission.AnalysisResult.accepted
    (CurrentOuter.analyze outer units source storage
      ((r.context outer base ambient storage).callbacks sources represented) rfl rfl rfl
      ((r.context outer base ambient storage).locals sources) represented)).symm.trans accepted⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
