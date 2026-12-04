module

public import Silver.ScalarInitializerSinglePhysicalArrays
public import Silver.ScalarInitializerCatalogOperands
public import Silver.ScalarCallPhysicalLibrary
public import Silver.PredicateAdapter

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached
open ArrayBindings.InitializerCells

/-- Argument checks inspect the native signature rows. The declaration
equality below erases the unused executions before running the parsed code. -/
def signatureRow (signature : Signature) : Definition :=
  ⟨signature, [], [], [], [], [], .integer (.literal 0)⟩

def signatureRows (catalog : Visibility.Catalog) (types : ArrayBindings.TypeEnvironment) : List Definition :=
  (catalogSignatures catalog.locals types).map signatureRow

theorem signatureRows_match (catalog : Visibility.Catalog) (types : ArrayBindings.TypeEnvironment) :
    catalogSignatures catalog.locals types = (signatureRows catalog types).map Definition.signature := by
  simp [signatureRows, List.map_map, Function.comp_def, signatureRow]

theorem localDeclaration (catalog : Visibility.Catalog) (types : ArrayBindings.TypeEnvironment)
    (defs : List Definition) (packages : List Packages.SummaryRoutineEntry) (capture : ScalarFunctions.Frame)
    (locals : catalogSignatures catalog.locals types = defs.map Definition.signature) (id : Nat) :
    (CatalogDeclarations.lookup catalog types (.localFunction id)).map Body.declaration =
      (selectedBodies catalog defs packages capture (.localFunction id)).map Body.declaration := by
  cases id with
  | zero => cases defs <;> rfl
  | succ i =>
    have fields := localFrom_signature .empty 1 defs (i + 1)
    rw [← locals] at fields
    change (localFrom .empty 1 defs (i + 1)).map Body.signature =
      (catalog.locals.items.map (fun item => signatureModel catalog.locals item types))[i]? at fields
    rw [List.getElem?_map] at fields
    cases row : catalog.locals.items[i]? <;> cases body : localFrom .empty 1 defs (i + 1) <;>
      simp [row, body] at fields
    all_goals simp [CatalogDeclarations.lookup, selectedBodies, CatalogDeclarations.declarationBody,
      Body.declaration, sourceSignature, FunctionBindings.signature, List.getD_eq_getElem?_getD, *]

def initializerContext (state : ParserState) (first after : Nat) : Predicate.Native.Context :=
  let c := initializationContext state first after
  {Adapter.contextOf ⟨state, false, false⟩ with
    scalarNames := state.scalarNames
    elaborating := true
    maskFirst := c.maskFirst
    maskAfter := c.maskAfter}

theorem initializerContext_valid {text : Source} {state : ParserState} (valid : OuterReadiness.ValidState text state)
    {first after : Nat} (mask : (⟨(initializationContext state first after).maskFirst,
      (initializationContext state first after).maskAfter⟩ : Named.NameState).Valid text) :
    Predicate.Native.ValidContext text (initializerContext state first after) := by
  exact ⟨valid.base.2.1, valid.base.2.2.1, valid.base.2.2.2.2.2.1, valid.ready.contextReady valid.base.2.2.2.2.2.1.1,
    valid.base.2.2.2.2.2.2.1.1, valid.base.booleans, mask, valid.bounds, valid.base.unit⟩

def initializerSite (file : OriginalFile) (state : ParserState) (cells : Storage) (first after : Nat)
    (catalog : Visibility.Catalog) (policy : NativeInput.Policy) (defs : List Definition)
    (packages : List Packages.SummaryRoutineEntry) (capture : ScalarFunctions.Frame) : ConditionNative.Reached.Site file :=
  let c := initializerContext state first after
  ⟨c, cells, catalog, policy, fun f => flow c.model f cells, defs, packages, capture⟩

theorem initializerFacts {file : OriginalFile} {ctx state before args stores} (original : file.Valid)
    (stored : StoredPrefix file ctx state before) (fit : before.Fits args stores) (first after : Nat)
    (catalog : Visibility.Catalog) (policy : NativeInput.Policy) (defs : List Definition)
    (packages : List Packages.SummaryRoutineEntry) (capture : ScalarFunctions.Frame)
    (localMatch : catalogSignatures catalog.locals state.arrayNames.types = defs.map Definition.signature)
    (packageMatch : packages.map Packages.SummaryRoutineEntry.summary = ApplicationPackageCalls.completedEnvironment catalog.library) :
    InvocationFacts (initializerSite file state before.cells first after catalog policy defs packages capture) := by
  let s := initializerSite file state before.cells first after catalog policy defs packages capture
  refine ⟨⟨storedReachedContext original stored s.bodies first after,
    localMatch, packageMatch, stored.arrays.environment.1, ?_, ?_⟩, fun _ _ _ => rfl⟩
  · intro f _
    exact (projectRanges_scalar _ _ _ _ (Nat.zero_le _)).trans (ActiveFlow.ranges_zero f.values)
  · intro f _ item member nominal
    exact stored.arrayActual fit first after f member nominal

/-- Observe all fields returned to the enclosing declaration or statement.
The native argument reader is compared at each original formal. -/
def ReaderCallsAt (w : PhysicalWorkers) (file : OriginalFile) (inputs : Workers.Inputs)
    (f : ActiveFlow) (p : Nat) (source : NativeInput.Calls) : Prop :=
  w.integerAt inputs f p = source.integer p ∧
    (let result := w.out.read .condition inputs p f f.count
     (result.value, result.reads) = source.boolean p) ∧
    ∀ formal, NativeInput.implementation.eval (w.inputCalls file inputs f) formal p =
      NativeInput.implementation.eval source formal p

attribute [local irreducible] NativeInput.callsAt reachedSource selectedBodies

theorem readerCallsAt_catalogue (physical : PhysicalLibrary) {file : OriginalFile} (s : ConditionNative.Reached.Site file)
    (facts : InvocationFacts s) (f : ActiveFlow) (p : Nat) (start : file.first ≤ p)
    (domain : s.inputs.outputDomain p f f.count)
    (declared : SameDeclarations (CatalogDeclarations.lookup s.catalog s.context.model.arrayTypes) s.bodies) :
    ReaderCallsAt physical.toPhysicalWorkers file s.inputs f p
      (NativeInput.callsAt file s.context.model s.catalog s.policy f s.model
        (CatalogDeclarations.lookup s.catalog s.context.model.arrayTypes) s.lengths) := by
  rw [NativeInput.callsAt_declarations file s.context.model s.catalog s.policy f s.model s.lengths declared]
  have actual := physical.callsAt s facts p f f.count start domain
  exact ⟨actual.1, actual.2, fun formal => physical.input_callsAt s facts formal p f start domain⟩

/-- These are the native reader arguments for a header, including its
raw array cells. Both independently supplied masks are preserved. -/
def HeaderReaders (w : PhysicalWorkers) (file : OriginalFile) (state : ParserState) (cells : Storage)
    (catalog : Visibility.Catalog) : Prop :=
  ∀ first after, let c := initializationContext state first after
    (⟨c.maskFirst, c.maskAfter⟩ : Named.NameState).Valid file.prefixBytes →
    ∀ (mask : PackageBindings.NameSpan), (⟨mask.first, mask.after⟩ : Named.NameState).Valid file.prefixBytes →
    ∀ p, file.first ≤ p → p ≤ file.prefixBytes.length + 1 →
      let inputs : Workers.Inputs := ⟨file.prefixBytes, initializerContext state first after, cells, catalog, {mask}⟩
      let f := booleanDeclarationFacts state
      let original := CatalogOperands.calls file c catalog mask f cells
      ReaderCallsAt w file inputs f p original

theorem headerReaders (physical : PhysicalLibrary) {file : OriginalFile} {ctx state before args stores}
    (original : file.Valid) (legal : Expressions.ValidText file.prefixBytes) (parser : Expressions.ValidState file.prefixBytes state)
    (stored : StoredPrefix file ctx state before) (fit : before.Fits args stores) (typed : ArrayBindings.Native.StorageType before.cells)
    (catalog : Visibility.Catalog) (defs : List Definition) (packages : List Packages.SummaryRoutineEntry) (capture : ScalarFunctions.Frame)
    (localValid : FunctionBindings.ValidMetadata file.prefixBytes catalog.locals)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes catalog.subtypes)
    (within : catalog.library.completed ≤ catalog.library.routines.length) (libraryTyped : catalog.library.Typed)
    (formals : Visibility.FormalNamesTyped catalog.formals)
    (localMatch : catalogSignatures catalog.locals state.arrayNames.types = defs.map Definition.signature)
    (packageMatch : packages.map Packages.SummaryRoutineEntry.summary = ApplicationPackageCalls.completedEnvironment catalog.library)
    (declared : SameDeclarations (CatalogDeclarations.lookup catalog state.arrayNames.types) (selectedBodies catalog defs packages capture)) :
    HeaderReaders physical.toPhysicalWorkers file state before.cells catalog := by
  intro first after c mask policyName policyValid p start bound
  let s := initializerSite file state before.cells first after catalog {mask := policyName} defs packages capture
  let f := booleanDeclarationFacts state
  let valid : OuterReadiness.ValidState file.prefixBytes state := ⟨parser, stored.reader.scalars, stored.texts.metadata⟩
  have allowed : s.inputs.valid :=
    ⟨legal, initializerContext_valid valid mask, localValid, subtypes, within, policyValid, typed, libraryTyped, formals, True.intro⟩
  have flowValid : Predicate.Native.ValidFlow s.context f :=
    ⟨boolean_declaration_facts_bounded state, stored.reader.scalars.initial parser.2.2.2.2.2.1 _⟩
  have domain : s.inputs.outputDomain p f f.count := ⟨allowed, bound, flowValid, rfl⟩
  have facts : InvocationFacts s := initializerFacts original stored fit first after catalog _ defs packages capture localMatch packageMatch
  exact readerCallsAt_catalogue physical s facts f p start domain declared

end Silver.ScalarFunctions.Initializers.MainPhysical
