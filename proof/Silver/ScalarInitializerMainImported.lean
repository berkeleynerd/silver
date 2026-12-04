module

public import Silver.ScalarInitializerMainSourceExecution
public import Silver.ApplicationPackageMainInitializerEntry

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Occurrence Occurrence.Mixed MainWalk ApplicationPackageMain

/-- Public scalar rows already occupy their original native slots before the
first Main declaration. Both the parser and execution start with those rows. -/
def importedFacts (state : ParserState) : Facts :=
  let ranges := ScalarExpression.ranges state.scalarNames
  initialFacts ranges ranges (ScalarMetadata.analysis state.scalarNames state.scalarNames.length)
    (ArrayBindings.booleanAnalysis state.arrayNames.names (BooleanBindings.analysis state.booleanNames))

theorem importedFits {state : ParserState} (args : Inputs) (values : Frame)
    (fitting : Integer.Fits (ScalarExpression.ranges state.scalarNames) values.integers) :
    (importedFacts state).Fits args (freshStores values) := initialFacts_fits _ _ fitting fitting fitting

theorem importedStored {file : OriginalFile} {state : ParserState} {schema globals bits}
    (entry : DeclarationEntry file.prefixBytes state) (arrays : state.arrayNames = {})
    (dynamic : state.dynamicFirst = 0) (names : state.names = []) :
    StoredPrefix file (mainContext schema globals bits false) state (importedFacts state) := by
  have bounded : state.scalarNames.length ≤ ArrayBindings.scalarLimit := entry.native.base.2.2.2.2.2.1.1
  have captured : CapturedPrefix Integer.emptyRanges (importedFacts state) := by
    refine ⟨(fun _ member => by cases member), ?_⟩
    intro i above
    change ScalarExpression.ranges state.scalarNames i = none
    have outside : ¬(0 < i ∧ i ≤ state.scalarNames.length) := by omega
    simp only [ScalarExpression.ranges, ite_eq_right outside]
  refine ⟨⟨captured, ?_, ?_, bounded, fun _ _ => rfl, ⟨rfl, rfl⟩⟩, ⟨entry.native.base.booleans.1, rfl⟩,
    ⟨?_, entry.native.base.arrays.1, ?_⟩, ⟨?_, ?_, entry.native.bounds⟩, entry.native.base.2.2.2.2.2.2.2.1,
    ?_, ⟨?_, entry.native.ready, ?_⟩⟩
  · rw [arrays]
    intro _ member
    cases member
  · change ArrayBindings.integerNames state.arrayNames.names = []
    rw [arrays]
    rfl
  · change state.arrayNames.used = 0
    rw [arrays]
  · intro item member
    change item ∈ state.arrayNames.names at member
    rw [arrays] at member
    cases member
  · change (fun _ => none) = TextNames.ofBindings state.names
    rw [names]
    funext i
    simp [TextNames.ofBindings, Bindings.BindingEnvironment.get]
  · rw [names]; exact Nat.zero_le _
  · simp [mainContext, entryContext, Compose.booleanDeclarationFacts, Predicate.ActiveFlow.initial, dynamic]
  · simp [mainContext, dynamic]
  · rw [names]; intro _ member; cases member

/-- Project the native parser, its two empty local callable tables and all
completed package ordinals into the actual first Main declaration frame. -/
theorem importedFrame {file : OriginalFile} {info : PackageBindings.Metadata} {state : ParserState}
    {prior : ExpressionFunctions.Prefix} {option : Option Source}
    (entry : DeclarationEntry file.prefixBytes state) (locals : prior.locals = [])
    (slots : prior.PackageSlots info) (count : prior.routines.length = info.completed)
    (within : info.completed ≤ info.routines.length) (first : file.first ≤ state.position)
    (origins : ScalarsFrom file.first state.scalarNames) :
    SourceFrame (originalMain file info.stateSchema .empty {} option info)
      ⟨state, importedFacts state, prior, .empty⟩ := by
  refine ⟨⟨entry.native.base, MainCatalog.entry file.prefixBytes entry.functions entry.procedures locals slots count within, ?_⟩,
    first, origins⟩
  unfold MainCatalog.ProcedureTable
  rw [entry.procedures]
  rfl

end Silver.ScalarFunctions.Initializers.MainPhysical
