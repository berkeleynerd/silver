module

public import Silver.ScalarInitializerPackageLocalDomains

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackagePhysical
open Occurrence Occurrence.Mixed Compose Predicate Packages ExpressionFunctions PackageStored
open PackageObjectNative ApplicationPackageRoutineClosedFrames

/-- The physical name and type scans fix the masked frame for the RHS. The
original scalar reader fixes its syntax, derived fields, site, and environment. -/
noncomputable def readLocalDeclaration (file : OriginalFile) (reader : BooleanElaboration.Native.Reader)
    (cells : ArrayBindings.InitializerCells.Storage) (bound : Nat) (info : PackageBindings.Metadata)
    (ctx : EntryContext) (before : Facts) (catalog : Visibility.Catalog) (prior : Prefix)
    (state : ParserState) (following : Nat) : Option Declaration := do
  let c := calls file reader cells
  let named ← nameStep c (initial c file.prefixBytes state info true catalog)
  let typed ← typeStep c named
  let span : ApplicationUnits.Span := ⟨state.position, following⟩
  let native := initializationContext typed.result.object.frame typed.first typed.last
  let scope : Scope := ⟨ApplicationPackageFrameLayout.layout bound info native,
    {catalog with subtypes := typed.result.object.frame.subtypeNames}, prior.bodies, []⟩
  let mutable := decide (typed.constantEnd = 0)
  match typed.result.object.mark.kind with
  | .integer => (integerOperand file ctx before scope typed).map (originalInteger file span scope typed.first mutable typed.constraint.bounds)
  | .boolean => (booleanOperand file ctx before scope typed).map (originalBoolean file span scope typed.first mutable)

/-- The header selectors do not read the Boolean callback or pooled array
storage. Each actual invocation therefore reconstructs the same local row. -/
theorem readLocalDeclaration_callbacks {file reader cells other otherCells bound info ctx before catalog prior state following} :
    readLocalDeclaration file reader cells bound info ctx before catalog prior state following =
      readLocalDeclaration file other otherCells bound info ctx before catalog prior state following := rfl

/-- Facts carried by the physical local-declaration loop. Source identities
retain snapshots when the compact native rows are hidden or extended. -/
structure LocalState (bound : Nat) (info : PackageBindings.Metadata) (ctx : EntryContext)
    (state : ParserState) (before : Facts) : Prop where
  stored : Stored bound info ctx (initializationContext state 0 0) before
  tables : Tables state
  capacity : state.scalarNames.length ≤ ArrayBindings.scalarLimit
  rows : RowsBefore state.position state
  frontier : Frontier state.position before

attribute [local irreducible] checkInteger checkBoolean scalarValue booleanValue

/-- One successful physical Package_Object_At call produces its original
checked declaration and the complete invariant for the following cursor.
Initializer success, its term and its effects are all conclusions. -/
theorem local_step {file : OriginalFile} {bound info ctx state before catalog prior}
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    (valid : file.Valid) (start : file.first ≤ state.position)
    (position : state.position ≤ file.prefixBytes.length + 1) (extent : file.prefixBytes.length ≤ bound)
    (stored : LocalState bound info ctx state before) (path : ctx.path = entryContext)
    (library : catalog.library = info) (role : catalog.role = .packageRoutine ∨ catalog.role = .protectedAction)
    (known : SameDeclarations (CatalogDeclarations.lookup catalog state.arrayNames.types)
      (prior.bodies (initialState ctx.schema)))
    (safe : prior.Valid ctx.schema) (summaries : prior.StoredReads info)
    (capacity : info.states.length ≤ PackageBindings.maxStates)
    (globals : ∀ i, 0 < i → i ≤ info.states.length → (info.stateAt i).name.first < state.position)
    (accepted : (run (calls file reader cells) file.prefixBytes state info true catalog).object.frame.position ≠ 0) :
    let result := run (calls file reader cells) file.prefixBytes state info true catalog
    state.position < result.object.frame.position ∧ result.object.frame.position ≤ file.prefixBytes.length + 1 ∧
    ∃ (d : Declaration) (a : d.target.Abstract),
      readLocalDeclaration file reader cells bound info ctx before catalog prior state result.object.frame.position = some d ∧
      d.site = file.site ⟨state.position, result.object.frame.position⟩ ∧
      d.Form ctx before ∧ d.admit ctx before = some a ∧ d.PackageShape prior ∧
      LocalState bound info ctx result.object.frame (d.next ctx before a) ∧
      (∀ cell ∈ d.packageReads prior, cell ∈ info.effectCells result.reads) ∧
      result.object.frame.directCallees = PackageBindings.unionCallees state.directCallees d.packageCallees := by
  dsimp only
  let call := calls file reader cells
  obtain ⟨named, typed, value, first, second, parsed, done, advances⟩ := source accepted
  have header := local_header reader rfl first second
  have typedOriginal : typed.original = state :=
    (congrArg PackageObjectNative.Frame.original (type_header second)).trans
      (congrArg PackageObjectNative.Frame.original (name_header first))
  have window := local_window reader rfl first second
  have domain := local_domains reader rfl stored.tables stored.capacity stored.rows first second
  have saved := local_stored (s := initial call file.prefixBytes state info true catalog)
    stored.stored rfl rfl first second
  have arrays := local_arrays reader rfl first second
  have later : state.position ≤ typed.first := by
    rw [header.2.2.2.2.1]
    exact skipAt_advances _ _ position (by rw [← header.2.2.2.2.1]; exact Nat.ne_of_gt window.1)
  have valueHead : {value with result := typed.result, constraint := typed.constraint} = typed := by
    split at parsed
    · exact scalar_header parsed
    · exact boolean_header parsed
  have valueText : value.text = file.prefixBytes := by
    have same := congrArg PackageObjectNative.Frame.text valueHead
    change value.text = typed.text at same
    exact same.trans header.1
  have live : (finish call value).object.frame.position ≠ 0 := done ▸ accepted
  have ending := finish_window (s := value) rfl live
  rw [valueText] at ending
  refine ⟨done ▸ advances, done ▸ ending.2.1, ?_⟩
  let span : ApplicationUnits.Span := ⟨state.position, (finish call value).object.frame.position⟩
  have inside : file.Contains span := ⟨start, advances, ending.2.1⟩
  have begins : span.first < typed.result.object.initFirst :=
    Nat.lt_of_le_of_lt later (Nat.lt_trans window.2.1 window.2.2.1)
  let native := initializationContext typed.result.object.frame typed.first typed.last
  let scope : Scope := ⟨ApplicationPackageFrameLayout.layout bound info native,
    {catalog with subtypes := typed.result.object.frame.subtypeNames}, prior.bodies, []⟩
  have visible : scope.catalog = {typed.catalog with subtypes := typed.result.object.frame.subtypeNames} := by
    rw [header.2.2.2.1]
  have matched : SameDeclarations (CatalogDeclarations.lookup scope.catalog typed.result.object.frame.arrayNames.types)
      (scope.earlier (initialState ctx.schema)) := by
    change SameDeclarations (CatalogDeclarations.lookup catalog typed.result.object.frame.arrayNames.types)
      (prior.bodies (initialState ctx.schema))
    rw [arrays]
    exact known
  have flowPath : ctx.path = (booleanDeclarationFacts typed.result.object.frame).path := by
    rw [path]
    simp only [booleanDeclarationFacts, domain.1.dynamicFirst, ne_eq, not_true_eq_false, ↓reduceIte, ActiveFlow.initial]
    rfl
  have pathBound : ctx.path.Bounded := by
    rw [path]
    exact Nat.zero_le _
  have grammar := local_context reader cells valid stored.stored stored.tables stored.capacity stored.rows first second
    (scope.earlier (initialState ctx.schema))
  have bounds : typed.result.object.initFirst ≤ file.prefixBytes.length + 1 := by
    simpa only [header.1] using window.2.2.2
  have endBound : value.result.object.initAfter ≤ span.after := Nat.le_of_lt ending.1
  have fresh := stored.frontier.fresh later
  have freshRows := domain.2.2.2.fresh later
  have address (kind) : ApplicationPackageFrameLayout.rowAddress info kind ⟨typed.first, typed.last, 0, 0⟩ = .local typed.first :=
    local_address globals later
  have identity : typed.first ≤ bound := by
    have last := bounds
    have nameBefore := Nat.lt_trans window.2.1 window.2.2.1
    omega
  have next : ∃ (d : Declaration) (a : d.target.Abstract),
      readLocalDeclaration file reader cells bound info ctx before catalog prior state span.after = some d ∧
      d.site = file.site span ∧ d.Form ctx before ∧ d.admit ctx before = some a ∧ d.PackageShape prior ∧
      Stored bound info ctx (initializationContext value.result.object.frame typed.first typed.last) (d.next ctx before a) ∧
      Tables value.result.object.frame ∧ value.result.object.frame.scalarNames.length ≤ ArrayBindings.scalarLimit ∧
      RowsBefore span.after value.result.object.frame ∧ Frontier span.after (d.next ctx before a) ∧
      (∀ cell ∈ d.packageReads prior, cell ∈ info.effectCells value.result.reads) ∧
      value.result.object.frame.directCallees = PackageBindings.unionCallees typed.original.directCallees d.packageCallees := by
    cases kind : typed.result.object.mark.kind with
    | integer =>
      rw [ite_eq_left kind] at parsed
      let g := (readers file native ctx scope before ⟨typed.first, typed.last⟩).integer .allElements (PackageStored.initial ctx native)
      have observed := integer_read saved scope rfl matched flowPath ⟨window.1, window.2.1⟩
        typed.result.object.initFirst bounds reader cells
      have raw : scalarValue call typed =
          call.integer file.prefixBytes typed.result.object.frame typed.result.object.initFirst typed.first typed.last scope.catalog := by
        simp only [scalarValue, header.2.2.1, ↓reduceIte, header.1, ← visible]
      rw [← raw] at observed
      have progress := scalar_cursor g _ _ rfl (by funext a b; exact ApplicationPackageCalls.includedCheck_model a b)
        observed bounds parsed
      have written : typed.first < span.after :=
        Nat.lt_trans window.2.1 (Nat.lt_trans window.2.2.1 (Nat.lt_trans progress.1 ending.1))
      obtain ⟨v, original, form, admitted, shape, kept, effects, callees⟩ := scalar_row reader cells scope prior span
        header.1 header.2.2.1 visible library role rfl saved rfl matched flowPath ⟨window.1, window.2.1⟩
        grammar pathBound (Prefix.ready safe) capacity summaries inside begins bounds endBound fresh.1 identity freshRows.1 (address .integer) parsed
      refine ⟨originalInteger file span scope typed.first (decide (typed.constantEnd = 0)) typed.constraint.bounds v, v.bounds, ?_, rfl, form, admitted, shape, kept, scalar_tables domain.1 parsed,
        scalar_capacity domain.2.2.1 rfl parsed, scalar_rows domain.2.2.2 (Nat.le_of_lt advances) written rfl parsed, ?_, effects, callees⟩
      · simp only [readLocalDeclaration, first, bind, Option.bind, second, kind]
        exact congrArg (Option.map (originalInteger file span scope typed.first (decide (typed.constantEnd = 0)) typed.constraint.bounds)) original
      · exact stored.frontier.integer (Nat.le_of_lt advances) written _ _ _
    | boolean =>
      simp only [kind, reduceCtorEq, ↓reduceIte] at parsed
      let g := conditionOperand ((readers file native ctx scope before ⟨0, 0⟩).condition .allElements) (PackageStored.initial ctx native)
      have observed := boolean_read saved scope rfl matched flowPath grammar pathBound typed.result.object.initFirst
        (Nat.le_trans start (Nat.le_of_lt begins)) bounds reader cells
      have raw : (booleanValue call typed).1 =
          (call.boolean file.prefixBytes typed.result.object.frame typed.result.object.initFirst typed.first typed.last scope.catalog).1.after := by
        simp only [booleanValue, booleanFields, header.2.2.1, ↓reduceIte, header.1, ← visible]
      rw [← raw] at observed
      have progress := boolean_cursor g _ _ observed bounds parsed
      have written : typed.first < span.after :=
        Nat.lt_trans window.2.1 (Nat.lt_trans window.2.2.1 (Nat.lt_trans progress.1 ending.1))
      obtain ⟨v, original, form, admitted, shape, kept, effects, callees⟩ := boolean_row reader cells scope prior span
        header.1 header.2.2.1 visible library role rfl saved rfl matched flowPath grammar pathBound (Prefix.ready safe)
        capacity summaries inside begins bounds endBound fresh.2 identity freshRows.2 (address .boolean) parsed
      refine ⟨originalBoolean file span scope typed.first (decide (typed.constantEnd = 0)) v, (), ?_, rfl, form, admitted, shape, kept, boolean_tables domain.1 parsed,
        boolean_capacity domain.2.2.1 parsed, boolean_rows domain.2.2.2 (Nat.le_of_lt advances) written parsed, ?_, effects, callees⟩
      · simp only [readLocalDeclaration, first, bind, Option.bind, second, kind]
        exact congrArg (Option.map (originalBoolean file span scope typed.first (decide (typed.constantEnd = 0)))) original
      · exact stored.frontier.boolean (Nat.le_of_lt advances) written _ _
  obtain ⟨d, a, decoded, site, form, admitted, shape, kept, tables, cap, rows, frontier, effects, callees⟩ := next
  rw [← done]
  refine ⟨d, a, decoded, site, form, admitted, shape,
    ⟨finish_stored kept live, finish_tables tables live, finish_capacity cap live, finish_rows rows live, frontier⟩, ?_, ?_⟩
  · rw [finish_reads live]
    exact effects
  · rw [finish_callees live, callees, typedOriginal]

end Silver.ScalarFunctions.Initializers.PackagePhysical
