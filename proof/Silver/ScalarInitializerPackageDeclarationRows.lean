module

public import Silver.ScalarInitializerPackageInstallation
public import Silver.ScalarInitializerPackageReaders

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageObjectNative
open Occurrence Occurrence.Mixed Predicate Compose Packages PackageStored ApplicationPackageFrameLayout

attribute [local irreducible] checkInteger checkBoolean scalarValue booleanValue

/-- Recover the original semantic row from the actual scalar branch. The
reader equation covers rejection as well as success; successful initializer
checking is a conclusion of the native branch, not an added premise. -/
theorem scalar_declaration {file : OriginalFile} {bound info ctx before}
    {calls : Calls} {s out : Frame} (scope : Scope)
    (g : Grammar file.prefixBytes IntegerOperand) (span : ApplicationUnits.Span)
    (stored : Stored bound info ctx (initializationContext s.result.object.frame s.first s.last) before)
    (append : calls.base.appendScalar = fun names row => names ++ [row])
    (empty : calls.base.empty = Integer.Interval.isEmpty)
    (included : calls.base.included = Integer.Interval.included)
    (observed : OperandReading.fields (scalarValue calls s) = NativeInteger.Operand.fromSource (scope.caller ctx before)
      (checkInteger g (scope.caller ctx before) (scope.earlier (initialState ctx.schema))
        s.result.object.initFirst (scope.flow ctx before)))
    (source : g.Original (scope.caller ctx before) ExpressionActual.integer)
    (earlier : EarlierBodiesReady ctx.schema scope.earlier)
    (within : file.Contains span) (starts : span.first < s.result.object.initFirst)
    (bounded : s.result.object.initFirst ≤ file.prefixBytes.length + 1)
    (ends : out.result.object.initAfter ≤ span.after)
    (placed : before.FreshInteger s.first) (inside : s.first ≤ bound)
    (fresh : ∀ old ∈ s.result.object.frame.scalarNames, old.first ≠ s.first)
    (localRow : rowAddress info .integer ⟨s.first, s.last, 0, 0⟩ = .local s.first)
    (read : scalarStep calls s = some out) :
    ∃ value, checkInteger g (scope.caller ctx before) (scope.earlier (initialState ctx.schema))
        s.result.object.initFirst (scope.flow ctx before) = some value ∧
      let d := originalInteger file span scope s.first (decide (s.constantEnd = 0)) s.constraint.bounds value
      d.Form ctx before ∧ d.admit ctx before = some value.bounds ∧
        Stored bound info ctx (initializationContext out.result.object.frame s.first s.last)
          (d.next ctx before value.bounds) := by
  obtain ⟨value, checked, _, bounds, static, inRange, after, _⟩ :=
    scalar_checked empty included observed read
  have original := original_integer_row scope (decide (s.constantEnd = 0)) within starts bounded
    (after ▸ ends) source earlier placed checked inRange
  have installed := scalar_stored stored append value.original.value.term (scope.caller ctx before)
    static inside fresh localRow read
  rw [bounds] at installed
  exact ⟨value, checked, original.2.2.1, original.2.2.2, installed⟩

/-- Boolean local rows likewise obtain their actual source term from a
nonzero native condition cursor. No Boolean_Value placeholder is evaluated. -/
theorem boolean_declaration {file : OriginalFile} {bound info ctx before}
    {calls : Calls} {s out : Frame} (scope : Scope)
    (g : Grammar file.prefixBytes BooleanOperand) (span : ApplicationUnits.Span)
    (stored : Stored bound info ctx (initializationContext s.result.object.frame s.first s.last) before)
    (localObject : s.localObject = true)
    (observed : (booleanValue calls s).1 = NativeBoolean.cursor
      (checkBoolean g (scope.caller ctx before) (scope.earlier (initialState ctx.schema))
        s.result.object.initFirst (scope.flow ctx before)))
    (source : g.Original (scope.caller ctx before) ExpressionActual.boolean)
    (earlier : EarlierBodiesReady ctx.schema scope.earlier)
    (within : file.Contains span) (starts : span.first < s.result.object.initFirst)
    (bounded : s.result.object.initFirst ≤ file.prefixBytes.length + 1)
    (ends : out.result.object.initAfter ≤ span.after)
    (placed : before.booleans.initialized s.first = false) (inside : s.first ≤ bound)
    (fresh : ∀ old ∈ s.result.object.frame.booleanNames, old.first ≠ s.first)
    (localRow : rowAddress info .boolean ⟨s.first, s.last, 0, 0⟩ = .local s.first)
    (read : booleanStep calls s = some out) :
    ∃ value, checkBoolean g (scope.caller ctx before) (scope.earlier (initialState ctx.schema))
        s.result.object.initFirst (scope.flow ctx before) = some value ∧
      let d := originalBoolean file span scope s.first (decide (s.constantEnd = 0)) value
      d.Form ctx before ∧ d.admit ctx before = some () ∧
        Stored bound info ctx (initializationContext out.result.object.frame s.first s.last)
          (d.next ctx before ()) := by
  obtain ⟨value, checked, _, after⟩ := boolean_checked observed read
  have original := original_boolean_row scope (decide (s.constantEnd = 0)) within starts bounded
    (after ▸ ends) source earlier placed checked
  have installed := boolean_stored stored value.original.value.term (scope.caller ctx before)
    localObject inside fresh localRow read
  exact ⟨value, checked, original.2.2.1, original.2.2.2, installed⟩

end Silver.ScalarFunctions.Initializers.PackageObjectNative
