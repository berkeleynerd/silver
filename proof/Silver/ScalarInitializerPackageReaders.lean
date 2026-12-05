module

public import Silver.ScalarInitializerPackageStored
public import Silver.ScalarInitializerCatalogOperands

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageStored
open Occurrence Occurrence.Mixed Predicate Packages

def initial (ctx : EntryContext) (native : ParseContext) : ActiveFlow :=
  ActiveFlow.initial native.scalarNames ctx.path

noncomputable def readers (file : OriginalFile) (native : ParseContext)
    (ctx : EntryContext) (s : Scope) (before : Facts) (mask : PackageBindings.NameSpan) :=
  reachedSource file native s.catalog mask
    (fun f => ArrayBindings.InitializerCells.flow native f before.cells)
    (s.earlier (initialState ctx.schema)) (initializerLengths file.prefixBytes native)

theorem Stored.initialFlow {bound info ctx native before} (stored : Stored bound info ctx native before)
    (s : Scope) (addresses : s.layout = ApplicationPackageFrameLayout.layout bound info native) :
    ArrayBindings.InitializerCells.flow native (initial ctx native) before.cells = s.flow ctx before := by
  rw [stored.flow s addresses]
  rw [initial, ArrayBindings.InitializerCells.flow_initial]
  simp only [stored.arrays, ArrayBindings.InitializerCells.projectRanges, ArrayBindings.viewNames,
    List.map_nil, ArrayBindings.integerNames, List.filter_nil, ArrayBindings.covers,
    List.any_nil, Bool.false_eq_true, ↓reduceIte]

theorem initialZero (ctx : EntryContext) (native : ParseContext) (cells : ArrayBindings.InitializerCells.Storage) :
    (ArrayBindings.InitializerCells.flow native (initial ctx native) cells).scalars 0 = none := by
  rw [initial, ArrayBindings.InitializerCells.flow_initial]
  simp only [ArrayBindings.InitializerCells.projectRanges_scalar _ _ _ _ (Nat.zero_le _)]
  rfl

attribute [local irreducible] reachedSource NativeInput.callsAt checkInteger checkBoolean

/-- Package_Object_At's Integer reader observes the physical catalogue, while
the declaration evaluator uses the checked earlier bodies. Declaration equality
and the stored rows give the same cursor, interval, static flag and validity query. -/
theorem Stored.integerRead {file : OriginalFile} {bound info ctx native before}
    (stored : Stored bound info ctx native before) (s : Scope)
    (addresses : s.layout = ApplicationPackageFrameLayout.layout bound info native)
    (matched : SameDeclarations (CatalogDeclarations.lookup s.catalog native.arrayTypes)
      (s.earlier (initialState ctx.schema))) (mask : PackageBindings.NameSpan)
    (p : Nat) (bounded : p ≤ file.prefixBytes.length + 1) :
    OperandReading.fields ((CatalogOperands.calls file native s.catalog mask (initial ctx native) before.cells).integer p) =
      NativeInteger.Operand.fromSource (s.caller ctx before)
        (checkInteger ((readers file native ctx s before mask).integer .allElements (initial ctx native))
          (s.caller ctx before) (s.earlier (initialState ctx.schema)) p (s.flow ctx before)) := by
  rw [CatalogOperands.calls, NativeInput.callsAt_declarations _ _ _ _ _ _ _ matched]
  have physical := OperandReading.integer native s.catalog {mask := mask} (initial ctx native)
    (fun f => ArrayBindings.InitializerCells.flow native f before.cells)
    (s.earlier (initialState ctx.schema)) (initializerLengths file.prefixBytes native) p bounded (initialZero ctx native before.cells)
  have caller := (stored.reader s addresses).integerResult
    ((readers file native ctx s before mask).integer .allElements (initial ctx native))
    (s.earlier (initialState ctx.schema)) p
    (ArrayBindings.InitializerCells.flow native (initial ctx native) before.cells)
  exact physical.trans ((stored.initialFlow s addresses) ▸ caller)

/-- The condition cursor is preserved for the full Boolean grammar, including
short-circuit branches and nested call actuals in the initializer. -/
theorem Stored.booleanRead {file : OriginalFile} {bound info ctx native before}
    (stored : Stored bound info ctx native before) (s : Scope)
    (addresses : s.layout = ApplicationPackageFrameLayout.layout bound info native)
    (matched : SameDeclarations (CatalogDeclarations.lookup s.catalog native.arrayTypes)
      (s.earlier (initialState ctx.schema))) (mask : PackageBindings.NameSpan)
    (env : ReachedContext (file := file) native (fun f => ArrayBindings.InitializerCells.flow native f before.cells)
      (s.earlier (initialState ctx.schema)) (initializerLengths file.prefixBytes native))
    (within : ctx.path.Bounded) (p : Nat) (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1) :
    ((CatalogOperands.calls file native s.catalog mask (initial ctx native) before.cells).boolean p).1.after =
      NativeBoolean.cursor (checkBoolean
        (conditionOperand ((readers file native ctx s before mask).condition .allElements) (initial ctx native))
        (s.caller ctx before) (s.earlier (initialState ctx.schema)) p (s.flow ctx before)) := by
  rw [CatalogOperands.calls, NativeInput.callsAt_declarations _ _ _ _ _ _ _ matched]
  have compatible : ScalarMetadata.OverlayCompatible native.scalarNames native.declarationCount (initial ctx native) :=
    ScalarMetadata.initial_compatible ..
  have physical := OperandReading.boolean native s.catalog {mask := mask} (initial ctx native)
    (fun f => ArrayBindings.InitializerCells.flow native f before.cells)
    (s.earlier (initialState ctx.schema)) (initializerLengths file.prefixBytes native)
    env compatible within p started bounded
  have caller := congrArg NativeBoolean.cursor ((stored.reader s addresses).booleanResult
    (conditionOperand ((readers file native ctx s before mask).condition .allElements) (initial ctx native))
    (s.earlier (initialState ctx.schema)) p
    (ArrayBindings.InitializerCells.flow native (initial ctx native) before.cells))
  exact (congrArg Prod.fst physical).trans ((stored.initialFlow s addresses) ▸ caller)

/-- Both grammars retain the original unit-relative sites and readable actuals
under the stored source-identity caller. This is derived from reached readers,
not supplied as an extra certificate for an accepted declaration. -/
theorem Stored.original {file : OriginalFile} {bound info ctx native before}
    (stored : Stored bound info ctx native before) (s : Scope)
    (addresses : s.layout = ApplicationPackageFrameLayout.layout bound info native)
    (mask : PackageBindings.NameSpan)
    (env : ReachedContext (file := file) native (fun f => ArrayBindings.InitializerCells.flow native f before.cells)
      (s.earlier (initialState ctx.schema)) (initializerLengths file.prefixBytes native))
    (within : ctx.path.Bounded) (closed : native.procedureEffects = false) :
    ((readers file native ctx s before mask).integer .allElements (initial ctx native)).Original
      (s.caller ctx before) ExpressionActual.integer ∧
    (conditionOperand ((readers file native ctx s before mask).condition .allElements) (initial ctx native)).Original
      (s.caller ctx before) ExpressionActual.boolean := by
  have family : (readers file native ctx s before mask).Valid native
      (fun f => ArrayBindings.InitializerCells.flow native f before.cells) (s.earlier (initialState ctx.schema)) := by
    unfold readers reachedSource
    exact reachedDepth_valid env _
  have compatible : ScalarMetadata.OverlayCompatible native.scalarNames native.declarationCount (initial ctx native) :=
    ScalarMetadata.initial_compatible ..
  have same := stored.reader s addresses
  have validity : (callerAt native).validityAllowed = (s.caller ctx before).validityAllowed := by
    change (native.hasArguments || native.procedureEffects) = ctx.hasArguments
    rw [closed, Bool.or_false]
    exact stored.arguments
  constructor
  · intro p value start bounded read
    exact originalCaller validity same.names same.bits
      (family.integer .allElements _ compatible within start bounded read)
  · rintro p value start bounded ⟨reading, read, rfl⟩
    exact originalCaller validity same.names same.bits
      ((family.condition .allElements) start bounded compatible within read).source

/-- Native declaration invariants supply the reached reader's full domain.
The physical cell model has the required join/refinement equations even before
any particular initializer has been accepted. -/
theorem Stored.context {file : OriginalFile} {bound info ctx native before}
    (stored : Stored bound info ctx native before) (bodies : Bodies)
    (original : file.Valid) (names : Compose.NamesBoundsValid native.names)
    (headers : ScalarMetadata.HeaderReady native.scalarNames)
    (capacity : native.scalarNames.length ≤ ArrayBindings.scalarLimit)
    (elaborating : native.elaborating = true)
    (lengths : ∀ name ∈ native.names, name.staticLength ≤ maxSourceLength) :
    ReachedContext (file := file) native (fun f => ArrayBindings.InitializerCells.flow native f before.cells)
      bodies (initializerLengths file.prefixBytes native) := by
  have scalar : ScalarMetadata.ContextReady native.scalarNames native.declarationCount native.elaborating := by
    rw [stored.declarations, elaborating]
    exact headers.contextReady capacity
  exact ⟨original, names, scalar,
    fun a b => ArrayBindings.InitializerCells.flow_join native a b _,
    (fun f i op threshold truth low => ArrayBindings.InitializerCells.flow_refine native f _ i op threshold truth
      (Nat.le_trans low capacity)), fun _ => rfl, fun _ _ => rfl, initializerLengths_valid _ lengths⟩

end Silver.ScalarFunctions.Initializers.PackageStored
