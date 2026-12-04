module

public import Silver.ScalarInitializerOrder
public import Silver.PackageInitializationRanges

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages Integer

def emptyFrame : Frame := ⟨emptyStore, Boolean.emptyStore⟩

def freshStores (frame : Frame) : Stores := ⟨frame, fun _ => .canonical []⟩

/-- At routine entry the existing parameters already occupy their own cells.
The new local arrays, Strings and Characters are allocated by this invocation. -/
def initialFacts (ranges body : Ranges) (scalars : Integer.Analysis) (booleans : Boolean.Analysis) : Facts :=
  ⟨ranges, body, scalars, booleans, fun _ => none, fun _ => .singleton 0, 0, []⟩

theorem initialFacts_fits (args : Inputs) {ranges body : Ranges} {scalars : Integer.Analysis} (booleans : Boolean.Analysis)
    {frame : Frame} (captured : Integer.Fits ranges frame.integers) (atBody : Integer.Fits body frame.integers)
    (declared : Integer.Fits scalars.declared frame.integers) :
    (initialFacts ranges body scalars booleans).Fits args (freshStores frame) :=
  by
    refine ⟨captured, atBody, declared, ?_, ?_, ?_⟩
    · intro _ _ h; cases h
    · intro _ h; cases h
    · intro _ h; cases h

def emptyFacts : Facts := initialFacts emptyRanges emptyRanges .empty {}

theorem emptyFacts_fits (args : Inputs) : emptyFacts.Fits args (freshStores emptyFrame) :=
  initialFacts_fits _ _ (empty_fits _) (empty_fits _) (empty_fits _)

def localLayout : FrameLayout := ⟨Address.local, Address.local⟩

def closedBodies (earlier : Frame → Bodies) (globals : Frame) : Bodies
  | .localFunction id => earlier globals (.localFunction id)
  | .packageFunction _ => none

theorem EarlierBodiesReady.closed {schema : StateSchema} {earlier : Frame → Bodies} (ready : EarlierBodiesReady schema earlier) :
    EarlierBodiesReady schema (closedBodies earlier) := by
  constructor
  · intro f g id
    cases id with
    | localFunction i => exact ready.declarations f g (.localFunction i)
    | packageFunction => rfl
  · intro frame fit id body selected allowed
    cases id with
    | localFunction i => exact ready.sound fit (id := .localFunction i) selected allowed
    | packageFunction => cases selected

/-- Main-local routines initialize their closed locals before the parameter
frame is bound. Source selection still uses the entire formal-name mask. -/
def Declaration.closedLocal (d : Declaration) (formalNames : List PackageBindings.NameSpan) : Declaration :=
  {d with scope := {d.scope with
    layout := localLayout
    catalog := {d.scope.catalog with role := .closedLocal, library := {}, formals := formalNames}
    earlier := closedBodies d.scope.earlier}}

def closedContext : EntryContext := ⟨[], .empty, emptyRanges, {}, entryContext, false⟩
def closedInputs : Inputs := ⟨[], true, emptyFrame⟩

theorem closedInputs_fit : closedInputs.Fits closedContext :=
  by
    refine ⟨?_, empty_fits _, ⟨false, entryContext_allows _⟩, ?_, Nat.zero_le _⟩
    · intro _ h; cases h
    · simp [closedInputs, Bindings.Printable]

/-- No caller parameter, outer local, or private frame enters this computation.
An invocation starts at fresh storage and may select earlier closed functions. -/
theorem closed_local_execution (formals : List PackageBindings.NameSpan) (source : List Declaration) {final : Facts}
    (wellFormed : Formed closedContext emptyFacts (source.map (·.closedLocal formals)))
    (checked : checkDeclarations closedContext emptyFacts (source.map (·.closedLocal formals)) = some final) :
    ∃ out, executeDeclarations closedInputs (freshStores emptyFrame) (source.map (·.closedLocal formals)) = some out ∧
      final.Fits closedInputs out ∧ Trace closedContext closedInputs emptyFacts (freshStores emptyFrame)
        (source.map (·.closedLocal formals)) final out := by
  obtain ⟨out, done, fits, _, trace⟩ := ordered_execution closedInputs_fit wellFormed checked (emptyFacts_fits _)
  exact ⟨out, done, fits, trace⟩

/-- Main starts after call-free package elaboration. Selecting the input bytes
and their validity happens at runtime and can change the resulting snapshots. -/
def mainInputs (schema : StateSchema) (input : Source) (valid : Bool) : Inputs := ⟨input, valid, initialState schema⟩

/-- The initial values of imported static constants are already fixed by
call-free package elaboration. Other visible package cells keep their domains. -/
def mainRanges (schema : StateSchema) (static : Mutability) : Ranges := fun i =>
  (schema.integerRanges i).map fun bounds => if static i then .singleton ((initialState schema).integers i) else bounds

theorem mainRanges_fit {schema : StateSchema} (valid : schema.Valid) (static : Mutability) :
    Integer.Fits (mainRanges schema static) (initialState schema).integers := by
  intro i b found
  obtain ⟨domain, present, rfl⟩ := Option.map_eq_some_iff.mp found
  split
  · exact (Interval.singleton_contains ..).mpr rfl
  · exact schema.integerRanges_fits valid (initialState_fits valid) i domain present

def mainContext (schema : StateSchema) (globalAnalysis : Integer.Analysis) (globalBooleans : Boolean.Analysis)
    (hasArguments : Bool) : EntryContext :=
  ⟨schema, globalAnalysis, mainRanges schema globalAnalysis.static, globalBooleans,
    if hasArguments then PathFacts.Context.initial maxSourceLength else entryContext, hasArguments⟩

theorem main_execution {schema : StateSchema} (validSchema : schema.Valid) (globalAnalysis : Integer.Analysis)
    (globalBooleans : Boolean.Analysis) (hasArguments valid : Bool) (input : Source)
    (printable : Bindings.Printable input) (capacity : input.length ≤ maxSourceLength)
    (invalid : valid = false → input = []) (withoutArguments : hasArguments = false → valid = true ∧ input = [])
    {items : List Declaration} {final : Facts}
    (formed : Formed (mainContext schema globalAnalysis globalBooleans hasArguments) emptyFacts items)
    (checked : checkDeclarations (mainContext schema globalAnalysis globalBooleans hasArguments) emptyFacts items = some final) :
    let args := mainInputs schema input valid
    ∃ out, executeDeclarations args (freshStores emptyFrame) items = some out ∧ final.Fits args out ∧
      Trace (mainContext schema globalAnalysis globalBooleans hasArguments) args emptyFacts (freshStores emptyFrame) items final out := by
  let ctx := mainContext schema globalAnalysis globalBooleans hasArguments
  let args := mainInputs schema input valid
  have globals := initialState_fits validSchema
  have entry : args.Fits ctx := by
    refine ⟨globals, mainRanges_fit validSchema _, ⟨false, ?_⟩, printable, capacity⟩
    change (if hasArguments then PathFacts.Context.initial maxSourceLength else entryContext).Allows valid input.length false
    cases hasArguments with
    | false =>
      obtain ⟨rfl, rfl⟩ := withoutArguments rfl
      exact entryContext_allows _
    | true =>
      cases valid with
      | false => rw [invalid rfl]; exact PathFacts.Context.initial_invalid _ _
      | true => exact PathFacts.Context.initial_valid capacity _
  obtain ⟨out, done, fits, _, trace⟩ := ordered_execution entry formed checked (emptyFacts_fits _)
  exact ⟨out, done, fits, trace⟩

def packageContext (schema : StateSchema) (globalAnalysis : Integer.Analysis) (globalBooleans : Boolean.Analysis) : EntryContext :=
  ⟨schema, globalAnalysis, schema.integerRanges, globalBooleans, entryContext, false⟩

def packageInputs (globals : Frame) : Inputs := ⟨[], true, globals⟩

def parameterBooleans (bindings : List InputBinding) (mutable : Nat → Bool) : Boolean.Analysis :=
  bindings.foldl (fun before binding => match binding.target, binding.domain with
    | .boolean i, .boolean => before.initialize i (mutable i)
    | _, _ => before) {}

def parameterFacts (bindings : List InputBinding) (analysis : Integer.Analysis) (booleans : Boolean.Analysis) : Facts :=
  let ranges := inputRangesFrom emptyRanges bindings
  initialFacts ranges ranges {analysis with declared := ranges, static := immutable} (parameterBooleans bindings booleans.mutable)

theorem packageInputs_fit {schema : StateSchema} {globals : Frame} (valid : schema.Valid) (captured : schema.Fits globals)
    (analysis : Integer.Analysis) (booleans : Boolean.Analysis) :
    (packageInputs globals).Fits (packageContext schema analysis booleans) :=
  ⟨captured, schema.integerRanges_fits valid captured, ⟨false, entryContext_allows _⟩,
    by simp [packageInputs, Bindings.Printable], Nat.zero_le _⟩

/-- Readable package formals are installed first, over their full admitted
domains. Each declaration views the current captures and locals through its own
resolved layout. The evaluator closes over this invocation's actual globals. -/
theorem package_local_execution {schema : StateSchema} {globals : Frame} (valid : schema.Valid) (captured : schema.Fits globals)
    (globalAnalysis localAnalysis : Integer.Analysis) (globalBooleans localBooleans : Boolean.Analysis)
    {bindings : List InputBinding} {values : List Value} (validInputs : ∀ item ∈ bindings, item.Valid)
    (inputs : ArgumentsFit (bindings.map InputBinding.domain) values) {items : List Declaration} {final : Facts}
    (formed : Formed (packageContext schema globalAnalysis globalBooleans) (parameterFacts bindings localAnalysis localBooleans) items)
    (checked : checkDeclarations (packageContext schema globalAnalysis globalBooleans)
      (parameterFacts bindings localAnalysis localBooleans) items = some final) :
    let args := packageInputs globals
    let start := freshStores (bindInputs emptyFrame bindings values)
    ∃ out, executeDeclarations args start items = some out ∧ final.Fits args out ∧
      Trace (packageContext schema globalAnalysis globalBooleans) args (parameterFacts bindings localAnalysis localBooleans)
        start items final out := by
  have bound := (invocation_inputs_full_domain valid captured validInputs inputs).2
  have fitting : (parameterFacts bindings localAnalysis localBooleans).Fits (packageInputs globals)
      (freshStores (bindInputs emptyFrame bindings values)) := initialFacts_fits _ _ bound bound bound
  obtain ⟨out, done, fits, _, trace⟩ := ordered_execution (packageInputs_fit valid captured _ _) formed checked fitting
  exact ⟨out, done, fits, trace⟩

/-- An existing checked package-local prefix can feed the same ordered suffix.
Reuse the actual checked prefix execution and carry its current local store;
mutable entry widening and declared-domain checks use the enclosing analysis. -/
theorem after_package_prefix {ctx : EntryContext} {globals start : Frame} {initial finalRanges : SharedRanges}
    {prior : List LocalInitializer} (checkedPrefix : checkInitializers initial prior = some finalRanges)
    (readable : ∀ item ∈ prior, item.Readable) (initialFit : initial.Fits ⟨globals, start⟩)
    (entry : (packageInputs globals).Fits ctx) {body : Ranges} {analysis : Integer.Analysis} (booleans : Boolean.Analysis)
    (bodyRefined : finalRanges.locals.Refines body) (declaredRefined : finalRanges.locals.Refines analysis.declared)
    {items : List Declaration} {final : Facts}
    (formed : Formed ctx (initialFacts finalRanges.locals body analysis booleans) items)
    (checked : checkDeclarations ctx (initialFacts finalRanges.locals body analysis booleans) items = some final) :
    ∃ middle out, checkedInitializeLocals ⟨globals, start⟩ prior = some middle ∧ middle.globals = globals ∧
      executeDeclarations (packageInputs globals) (freshStores middle.locals) items = some out ∧
      final.Fits (packageInputs globals) out := by
  obtain ⟨_, fit, done⟩ := checkInitializers_sound checkedPrefix readable initialFit
  have reached := initialFacts_fits (packageInputs globals) booleans fit.2 (bodyRefined.fits fit.2) (declaredRefined.fits fit.2)
  obtain ⟨out, executed, fits, _⟩ := ordered_execution entry formed checked reached
  exact ⟨_, out, done, initializeLocals_globals _ _, executed, fits⟩

end Silver.ScalarFunctions.Initializers
