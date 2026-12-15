module

public import Silver.ScalarInitializerPackageDeclarationRows
public import Silver.ScalarInitializerPackageReadCoverage

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackagePhysical
open Occurrence Occurrence.Mixed Predicate Compose Packages PackageStored ExpressionFunctions
open PackageObjectNative

attribute [local irreducible] scalarValue booleanValue checkInteger checkBoolean integerResult reachedSource

noncomputable def integerOperand (file : OriginalFile) (ctx : EntryContext) (before : Facts)
    (scope : Scope) (s : PackageObjectNative.Frame) : Option CheckedInteger :=
  let native := initializationContext s.result.object.frame s.first s.last
  let g := (readers file native ctx scope before ⟨s.first, s.last⟩).integer .allElements (PackageStored.initial ctx native)
  checkInteger g (scope.caller ctx before) (scope.earlier (initialState ctx.schema)) s.result.object.initFirst (scope.flow ctx before)

noncomputable def booleanOperand (file : OriginalFile) (ctx : EntryContext) (before : Facts)
    (scope : Scope) (s : PackageObjectNative.Frame) : Option CheckedBoolean :=
  let native := initializationContext s.result.object.frame s.first s.last
  let g := conditionOperand ((readers file native ctx scope before ⟨0, 0⟩).condition .allElements) (PackageStored.initial ctx native)
  checkBoolean g (scope.caller ctx before) (scope.earlier (initialState ctx.schema)) s.result.object.initFirst (scope.flow ctx before)

/-- A successful physical Integer branch constructs one original checked row,
preserves the stored initializer state, and covers its complete read footprint.
The callback, semantic term and effect table all use this same parsing result. -/
theorem scalar_row {file : OriginalFile} {bound info ctx before}
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    {s out : PackageObjectNative.Frame} (scope : Scope) (prior : Prefix) (span : ApplicationUnits.Span)
    (text : s.text = file.prefixBytes) (localObject : s.localObject = true)
    (catalog : scope.catalog = {s.catalog with subtypes := s.result.object.frame.subtypeNames})
    (library : scope.catalog.library = info) (role : scope.catalog.role = .packageRoutine ∨ scope.catalog.role = .protectedAction)
    (bodies : scope.earlier = prior.bodies)
    (stored : Stored bound info ctx (initializationContext s.result.object.frame s.first s.last) before)
    (layout : scope.layout = ApplicationPackageFrameLayout.layout bound info (initializationContext s.result.object.frame s.first s.last))
    (matched : SameDeclarations (CatalogDeclarations.lookup scope.catalog s.result.object.frame.arrayNames.types)
      (scope.earlier (initialState ctx.schema)))
    (path : ctx.path = (booleanDeclarationFacts s.result.object.frame).path)
    (mask : 0 < s.first ∧ s.first < s.last)
    (env : ReachedContext (file := file) (initializationContext s.result.object.frame s.first s.last)
      (fun f => ArrayBindings.InitializerCells.flow (initializationContext s.result.object.frame s.first s.last) f before.cells)
      (scope.earlier (initialState ctx.schema)) (initializerLengths file.prefixBytes (initializationContext s.result.object.frame s.first s.last)))
    (pathBound : ctx.path.Bounded) (earlier : EarlierBodiesReady ctx.schema scope.earlier)
    (capacity : info.states.length ≤ PackageBindings.maxStates) (summaries : prior.StoredReads info)
    (within : file.Contains span) (starts : span.first < s.result.object.initFirst)
    (bounded : s.result.object.initFirst ≤ file.prefixBytes.length + 1)
    (ends : out.result.object.initAfter ≤ span.after)
    (freshCell : before.FreshInteger s.first) (inside : s.first ≤ bound)
    (freshRow : ∀ old ∈ s.result.object.frame.scalarNames, old.first ≠ s.first)
    (address : ApplicationPackageFrameLayout.rowAddress info .integer ⟨s.first, s.last, 0, 0⟩ = .local s.first)
    (read : scalarStep (calls file reader cells) s = some out) :
    ∃ value : CheckedInteger, integerOperand file ctx before scope s = some value ∧
      let d := originalInteger file span scope s.first (decide (s.constantEnd = 0)) s.constraint.bounds value
      d.Form ctx before ∧ d.admit ctx before = some value.bounds ∧ d.PackageShape prior ∧
        Stored bound info ctx (initializationContext out.result.object.frame s.first s.last) (d.next ctx before value.bounds) ∧
        (∀ cell ∈ d.packageReads prior, cell ∈ info.effectCells out.result.reads) ∧
        out.result.object.frame.directCallees = PackageBindings.unionCallees s.original.directCallees d.packageCallees := by
  let c := initializationContext s.result.object.frame s.first s.last
  let g := (readers file c ctx scope before ⟨s.first, s.last⟩).integer .allElements (PackageStored.initial ctx c)
  have raw : scalarValue (calls file reader cells) s =
      (calls file reader cells).integer file.prefixBytes s.result.object.frame s.result.object.initFirst s.first s.last scope.catalog := by
    simp only [scalarValue, localObject, ↓reduceIte, text, ← catalog]
  have observed := integer_read stored scope layout matched path mask s.result.object.initFirst bounded reader cells
  rw [← raw] at observed
  have original : g.Original (scope.caller ctx before) ExpressionActual.integer :=
    (stored.original scope layout ⟨s.first, s.last⟩ env pathBound rfl).1
  obtain ⟨value, checked, form, admitted, next⟩ := scalar_declaration scope g span stored rfl rfl
    (by funext a b; exact ApplicationPackageCalls.includedCheck_model a b)
    observed original earlier within starts bounded ends freshCell inside freshRow address read
  have shapes : PackageShape.GrammarShape g ReadEffects.Locality.integerScalar :=
    (PackageReaderShapes.source stored.arrays (PackageReaderShapes.lengths file.prefixBytes c)).integer
      .allElements (PackageStored.initial ctx c)
  have shaped := integer_shape (span := span) (i := s.first) (mutable := decide (s.constantEnd = 0)) (domain := s.constraint.bounds) bodies shapes bounded checked
  have full := integer_full (file := file) stored scope layout matched path mask s.result.object.initFirst reader cells
  rw [← raw] at full
  have nonzero : (scalarValue (calls file reader cells) s).after ≠ 0 := by
    intro zero
    simp only [scalarStep, zero, decide_true, Bool.true_or, ↓reduceIte] at read
    contradiction
  have effects := checked_integer_effects checked (by rw [← full]; exact nonzero)
  have exactReads : out.result.reads = (ReadEffects.complete ⟨c, scope.catalog, none⟩
      (.integer value.original.value.term) value.original.value.entries).stateReads := by
    rw [scalar_reads read, full, effects]
  refine ⟨value, checked, form, admitted, shaped, next, ?_, ?_⟩
  · rw [← library]
    exact integer_covered (library.symm ▸ layout) role (library.symm ▸ capacity) (library.symm ▸ summaries) exactReads
  · change out.result.object.frame.directCallees = PackageBindings.unionCallees s.original.directCallees
      (ReadEffects.directCallees (.integer value.original.value.term) value.original.value.entries)
    rw [scalar_callees read, full, effects, ReadEffects.complete_callees]

/-- The physical Boolean branch retains its original condition, all nested
actual reads and its actual runtime snapshot; Boolean_Value is never used as
an initializer oracle for a local declaration. -/
theorem boolean_row {file : OriginalFile} {bound info ctx before}
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    {s out : PackageObjectNative.Frame} (scope : Scope) (prior : Prefix) (span : ApplicationUnits.Span)
    (text : s.text = file.prefixBytes) (localObject : s.localObject = true)
    (catalog : scope.catalog = {s.catalog with subtypes := s.result.object.frame.subtypeNames})
    (library : scope.catalog.library = info) (role : scope.catalog.role = .packageRoutine ∨ scope.catalog.role = .protectedAction)
    (bodies : scope.earlier = prior.bodies)
    (stored : Stored bound info ctx (initializationContext s.result.object.frame s.first s.last) before)
    (layout : scope.layout = ApplicationPackageFrameLayout.layout bound info (initializationContext s.result.object.frame s.first s.last))
    (matched : SameDeclarations (CatalogDeclarations.lookup scope.catalog s.result.object.frame.arrayNames.types)
      (scope.earlier (initialState ctx.schema)))
    (path : ctx.path = (booleanDeclarationFacts s.result.object.frame).path)
    (env : ReachedContext (file := file) (initializationContext s.result.object.frame s.first s.last)
      (fun f => ArrayBindings.InitializerCells.flow (initializationContext s.result.object.frame s.first s.last) f before.cells)
      (scope.earlier (initialState ctx.schema)) (initializerLengths file.prefixBytes (initializationContext s.result.object.frame s.first s.last)))
    (pathBound : ctx.path.Bounded) (earlier : EarlierBodiesReady ctx.schema scope.earlier)
    (capacity : info.states.length ≤ PackageBindings.maxStates) (summaries : prior.StoredReads info)
    (within : file.Contains span) (starts : span.first < s.result.object.initFirst)
    (bounded : s.result.object.initFirst ≤ file.prefixBytes.length + 1)
    (ends : out.result.object.initAfter ≤ span.after)
    (freshCell : before.booleans.initialized s.first = false) (inside : s.first ≤ bound)
    (freshRow : ∀ old ∈ s.result.object.frame.booleanNames, old.first ≠ s.first)
    (address : ApplicationPackageFrameLayout.rowAddress info .boolean ⟨s.first, s.last, 0, 0⟩ = .local s.first)
    (read : booleanStep (calls file reader cells) s = some out) :
    ∃ value : CheckedBoolean, booleanOperand file ctx before scope s = some value ∧
      let d := originalBoolean file span scope s.first (decide (s.constantEnd = 0)) value
      d.Form ctx before ∧ d.admit ctx before = some () ∧ d.PackageShape prior ∧
        Stored bound info ctx (initializationContext out.result.object.frame s.first s.last) (d.next ctx before ()) ∧
        (∀ cell ∈ d.packageReads prior, cell ∈ info.effectCells out.result.reads) ∧
        out.result.object.frame.directCallees = PackageBindings.unionCallees s.original.directCallees d.packageCallees := by
  let c := initializationContext s.result.object.frame s.first s.last
  let conditions := (readers file c ctx scope before ⟨0, 0⟩).condition .allElements
  let g := conditionOperand conditions (PackageStored.initial ctx c)
  have raw : booleanValue (calls file reader cells) s =
      (((calls file reader cells).boolean file.prefixBytes s.result.object.frame s.result.object.initFirst s.first s.last scope.catalog).1.after,
       ((calls file reader cells).boolean file.prefixBytes s.result.object.frame s.result.object.initFirst s.first s.last scope.catalog).2.stateReads) := by
    simp only [booleanValue, booleanFields, localObject, ↓reduceIte, text, ← catalog]
  have observed : (booleanValue (calls file reader cells) s).1 = NativeBoolean.cursor
      (checkBoolean g (scope.caller ctx before) (scope.earlier (initialState ctx.schema)) s.result.object.initFirst (scope.flow ctx before)) := by
    rw [raw]
    exact boolean_read stored scope layout matched path env pathBound s.result.object.initFirst
      (Nat.le_trans within.1 (Nat.le_of_lt starts)) bounded reader cells
  have original : g.Original (scope.caller ctx before) ExpressionActual.boolean :=
    (stored.original scope layout ⟨0, 0⟩ env pathBound rfl).2
  obtain ⟨value, checked, form, admitted, next⟩ := boolean_declaration scope g span stored localObject
    observed original earlier within starts bounded ends freshCell inside freshRow address read
  have shapes : PackageShape.GrammarShape g ReadEffects.Locality.booleanScalar := by
    rintro p value ⟨reading, source, rfl⟩
    exact (PackageReaderShapes.source stored.arrays (PackageReaderShapes.lengths file.prefixBytes c)).condition .allElements source
  have shaped := boolean_shape (span := span) (i := s.first) (mutable := decide (s.constantEnd = 0)) bodies shapes bounded checked
  have full := boolean_full (file := file) stored scope matched path s.result.object.initFirst reader cells
  have effects := checked_boolean_effects (origin := ⟨c, scope.catalog, none⟩) checked
  have exactReads : out.result.reads = (ReadEffects.complete ⟨c, scope.catalog, none⟩
      (.boolean value.original.value.term) value.original.value.entries).stateReads := by
    rw [boolean_reads read, raw, full]
    exact congrArg ScalarReadEffects.ReadEffect.stateReads effects
  refine ⟨value, checked, form, admitted, shaped, next, ?_, ?_⟩
  · rw [← library]
    exact boolean_covered (library.symm ▸ layout) role (library.symm ▸ capacity) (library.symm ▸ summaries) exactReads
  · rw [boolean_callees localObject read, text, ← catalog, full]
    change PackageBindings.unionCallees _ _ = PackageBindings.unionCallees _
      (ReadEffects.directCallees (.boolean value.original.value.term) value.original.value.entries)
    exact congrArg (PackageBindings.unionCallees s.original.directCallees)
      ((congrArg ScalarReadEffects.ReadEffect.directCallees effects).trans
        (ReadEffects.complete_callees ..))

end Silver.ScalarFunctions.Initializers.PackagePhysical
