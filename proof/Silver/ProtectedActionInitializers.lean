module

public import Silver.ProtectedActionExpressions
public import Silver.ProtectedActionSyntax
public import Silver.ScalarInitializerPackagePhysicalRows

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionInitializers
open Compose Predicate ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Initializers

theorem integer {text : Source} {grammar : Grammar text IntegerOperand}
    {caller bodies position flow value}
    (bounded : position ≤ text.length + 1)
    (allowed : ActionExpressions.GrammarOnly grammar actionInteger)
    (read : checkInteger grammar caller bodies position flow = some value) :
    ActionExpressions.ParsedOnly actionInteger value.original := by
  obtain ⟨parsed, original, rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨bounds, _, same⟩ := Option.bind_eq_some_iff.mp rest
  cases same
  exact allowed ((grammar.recognizes bounded).mp original)

theorem boolean {text : Source} {grammar : Grammar text BooleanOperand}
    {caller bodies position flow value}
    (bounded : position ≤ text.length + 1)
    (allowed : ActionExpressions.GrammarOnly grammar actionBoolean)
    (read : checkBoolean grammar caller bodies position flow = some value) :
    ActionExpressions.ParsedOnly actionBoolean value.original := by
  obtain ⟨parsed, original, rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨flows, _, same⟩ := Option.bind_eq_some_iff.mp rest
  cases same
  exact allowed ((grammar.recognizes bounded).mp original)

/-- The physical initializer readers use the original private catalogue and
closed local frame, so their checked operands have no call occurrences. -/
theorem integer_operand {file : OriginalFile} {ctx before scope state value}
    (locked : scope.catalog.role = .protectedAction)
    (closed : ClosedFunctionContext
      (initializationContext state.result.object.frame state.first state.last))
    (bounded : state.result.object.initFirst ≤ file.prefixBytes.length + 1)
    (read : PackagePhysical.integerOperand file ctx before scope state = some value) :
    ActionExpressions.ParsedOnly actionInteger value.original := by
  let native := initializationContext state.result.object.frame state.first state.last
  have effects : native.argumentEffectsAllowed = false := by
    change ((initializationContext state.result.object.frame state.first state.last).hasArguments || false) = false
    rw [closed.noArguments]
    rfl
  have allowed := ActionExpressions.source (file := file) (mask := ⟨state.first, state.last⟩)
    (model := fun f => ArrayBindings.InitializerCells.flow native f before.cells)
    (bodies := scope.earlier (initialState ctx.schema))
    locked closed.noArrays closed.pure effects (ActionExpressions.lengths closed.noNames)
  exact integer bounded (allowed.integer _ _) read

theorem boolean_operand {file : OriginalFile} {ctx before scope state value}
    (locked : scope.catalog.role = .protectedAction)
    (closed : ClosedFunctionContext
      (initializationContext state.result.object.frame state.first state.last))
    (bounded : state.result.object.initFirst ≤ file.prefixBytes.length + 1)
    (read : PackagePhysical.booleanOperand file ctx before scope state = some value) :
    ActionExpressions.ParsedOnly actionBoolean value.original := by
  let native := initializationContext state.result.object.frame state.first state.last
  have effects : native.argumentEffectsAllowed = false := by
    change ((initializationContext state.result.object.frame state.first state.last).hasArguments || false) = false
    rw [closed.noArguments]
    rfl
  have allowed := ActionExpressions.source (file := file) (mask := ⟨0, 0⟩)
    (model := fun f => ArrayBindings.InitializerCells.flow native f before.cells)
    (bodies := scope.earlier (initialState ctx.schema))
    locked closed.noArrays closed.pure effects (ActionExpressions.lengths closed.noNames)
  apply boolean bounded (grammar := conditionOperand
    ((PackageStored.readers file native ctx scope before ⟨0, 0⟩).condition .allElements)
    (PackageStored.initial ctx native)) _ read
  rintro position parsed ⟨condition, original, rfl⟩
  exact allowed.condition _ original

theorem integer_row {file span scope index mutable domain value}
    (allowed : ActionExpressions.ParsedOnly actionInteger value.original) :
    let d := originalInteger file span scope index mutable domain value
    (d.scope.entries.isEmpty && actionInitializer d.target d.rhs) = true := by
  change (value.original.value.entries.isEmpty && actionInteger value.original.value.term) = true
  simp only [allowed.2, List.isEmpty_nil, Bool.true_and]
  exact allowed.1

theorem boolean_row {file span scope index mutable value}
    (allowed : ActionExpressions.ParsedOnly actionBoolean value.original) :
    let d := originalBoolean file span scope index mutable value
    (d.scope.entries.isEmpty && actionInitializer d.target d.rhs) = true := by
  change (value.original.value.entries.isEmpty && actionBoolean value.original.value.term) = true
  simp only [allowed.2, List.isEmpty_nil, Bool.true_and]
  exact allowed.1

end Silver.Packages.ProtectedObjects.ActionInitializers
