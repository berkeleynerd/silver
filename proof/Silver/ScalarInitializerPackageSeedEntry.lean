module

public import Silver.ScalarInitializerPackageSeedFlags
public import Silver.ScalarInitializerPackageStored
public import Silver.ScalarInitializerPackageFrontier
public import Silver.ApplicationPackageEntrySeedRows

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageSeed
open Occurrence Compose Packages PackageFlags PackageStored ApplicationPackageFrameLayout
open ApplicationPackageObjectRows ApplicationPackageInitializers ApplicationPackageRoutineClosedFrames

def integerAnalysis (info : PackageBindings.Metadata) (specLength : Nat)
    (exports frame : ParserState) (address : Nat → Address) (ranges : Integer.Ranges) : Integer.Analysis :=
  let get := fun field i => flag info .integer scalarReference field specLength exports.scalarNames frame.scalarNames (address i)
  ⟨ranges, get (·.mutable), get (·.isStatic), get refinable⟩

def booleanAnalysis (info : PackageBindings.Metadata) (specLength : Nat)
    (exports frame : ParserState) (address : Nat → Address) : Boolean.Analysis :=
  let get := fun field i => flag info .boolean booleanReference field specLength exports.booleanNames frame.booleanNames (address i)
  ⟨get (fun _ => true), get (·.mutable)⟩

/-- Private state uses its declared invocation domains. Source-recovered
flags and source-byte locals are viewed through each subsequent declaration's
own compact layout. -/
def context (info : PackageBindings.Metadata) (specLength : Nat) (exports frame : ParserState) : EntryContext :=
  packageContext info.stateSchema
    (integerAnalysis info specLength exports frame .global info.stateSchema.integerRanges)
    (booleanAnalysis info specLength exports frame .global)

def ranges (info : PackageBindings.Metadata) (inputs : List InputBinding) (seeds : List ConstantSeed) : SharedRanges :=
  seedRanges ⟨info.stateSchema.integerRanges, inputRangesFrom Integer.emptyRanges inputs⟩ seeds

/-- The abstract entry installs both the readable formals' full domains and
all specification constants' singletons. Lookup flags come from the same
reached native rows, independently of the invocation's concrete values. -/
def facts (info : PackageBindings.Metadata) (specLength : Nat) (exports frame : ParserState)
    (inputs : List InputBinding) (seeds : List ConstantSeed) : Facts :=
  let locals := (ranges info inputs seeds).locals
  initialFacts locals locals (integerAnalysis info specLength exports frame .local locals)
    (booleanAnalysis info specLength exports frame .local)

/-- A checked seed execution supplies the exact local stores after formal
binding. Each Boolean value comes from its original constant seed, and the
incoming global store is retained on every fitting invocation. -/
theorem execution {info : PackageBindings.Metadata} (specLength : Nat) (exports frame : ParserState)
    {inputs : List InputBinding} {values : List Value} {seeds : List ConstantSeed} {globals : Frame}
    (valid : info.stateSchema.Valid) (captured : info.stateSchema.Fits globals)
    (bindings : ∀ item ∈ inputs, item.Valid) (actuals : ArgumentsFit (inputs.map InputBinding.domain) values)
    (original : ∀ seed ∈ seeds, seed.Valid) :
    let start : SharedState := ⟨globals, bindInputs emptyFrame inputs values⟩
    let out := initializeLocals start (seeds.map ConstantSeed.initializer)
    InitializersSafe start (seeds.map ConstantSeed.initializer) ∧
      checkedInitializeLocals start (seeds.map ConstantSeed.initializer) = some out ∧ out.globals = globals ∧
      (facts info specLength exports frame inputs seeds).Fits (packageInputs globals) (freshStores out.locals) := by
  dsimp only
  have entered := invocation_inputs_full_domain valid captured bindings actuals
  obtain ⟨safe, fits, executed⟩ :=
    checkInitializers_sound (constant_seeds_check seeds _ original) (constant_seeds_readable seeds) entered
  exact ⟨safe, executed, initializeLocals_globals _ _, initialFacts_fits _ _ fits.2 fits.2 fits.2⟩

/-- Transfer ranges and source order into every reader flag and the fresh
suffix used by the next declaration. Both stores retain defining-byte identities
when Hide_Outer compacts the parser's slot tables. -/
theorem stored {info : PackageBindings.Metadata} (specLength : Nat) (exports frame : ParserState)
    (inputs : List InputBinding) (seeds : List ConstantSeed) (bound : Nat)
    (order : FrameOrder frame) (closed : Tables frame)
    (ordered : ∀ b ∈ inputs, beforeCursor frame.position b.target)
    (separated : specLength < frame.position) (within : frame.position ≤ bound + 1)
    (seedBounds : ∀ seed ∈ seeds, seed.identity ≤ specLength)
    (rows : ScalarRangeRows info (ranges info inputs seeds) frame.scalarNames)
    (outside : LocalRangesBound bound (ranges info inputs seeds)) :
    let ctx := context info specLength exports frame
    let start := facts info specLength exports frame inputs seeds
    Stored bound info ctx (initializationContext frame 0 0) start ∧ Frontier frame.position start := by
  dsimp only
  have scalarBefore (row : ScalarExpression.Binding) (member : row ∈ frame.scalarNames) : row.first < frame.position :=
    order.1.before _ (List.mem_map_of_mem member)
  have bitBefore (row : BooleanBindings.Binding) (member : row ∈ frame.booleanNames) : row.first < frame.position :=
    order.2.before _ (List.mem_map_of_mem member)
  have scalarClear (field : ScalarExpression.Binding → Bool) (i : Nat) (later : frame.position ≤ i) :=
    flag_clear info .integer scalarReference field specLength exports.scalarNames frame.scalarNames separated scalarBefore later
  have bitClear (field : BooleanBindings.Binding → Bool) (i : Nat) (later : frame.position ≤ i) :=
    flag_clear info .boolean booleanReference field specLength exports.booleanNames frame.booleanNames separated bitBefore later
  have scalarRows (field : ScalarExpression.Binding → Bool) :=
    flag_rows info .integer scalarReference field specLength exports.scalarNames frame.scalarNames order.1.ordered
  have flagRows (field : BooleanBindings.Binding → Bool) :=
    flag_rows info .boolean booleanReference field specLength exports.booleanNames frame.booleanNames order.2.ordered
  have globalRanges : (ranges info inputs seeds).globals = info.stateSchema.integerRanges := seedRanges_globals _ _
  have same : (⟨info.stateSchema.integerRanges, (ranges info inputs seeds).locals⟩ : SharedRanges) = ranges info inputs seeds := by
    rw [← globalRanges]
  constructor
  · constructor
    · exact closed.arrayNames
    · rfl
    · change decide (frame.dynamicFirst ≠ 0) = false
      simp only [closed.dynamicFirst, ne_eq, not_true_eq_false, decide_false]
    · change frame.names.shape = Bindings.emptyShape
      rw [closed.names, empty_names_shape]
    · exact same.symm ▸ rows
    · exact outside
    · exact scalarRows (·.isStatic)
    · exact fun i large => scalarClear (·.isStatic) i (by omega)
    · exact scalarRows refinable
    · exact fun i large => scalarClear refinable i (by omega)
    · exact flagRows (fun _ => true)
    · exact fun i large => bitClear (fun _ => true) i (by omega)
    · exact flagRows (·.mutable)
    · exact fun i large => bitClear (·.mutable) i (by omega)
  · refine ⟨rfl, ?_, fun i later => bitClear (fun _ => true) i later⟩
    intro i later
    change (seedRanges _ seeds).locals i = none
    rw [seedRanges_other (fun seed member => Nat.ne_of_lt (by have := seedBounds seed member; omega))]
    exact (parameter_frontier ordered .empty {}).integers i later

end Silver.ScalarFunctions.Initializers.PackageSeed
