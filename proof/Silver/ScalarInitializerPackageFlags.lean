module

public import Silver.ScalarInitializerDeclarations
public import Silver.ApplicationPackageFrameLayout

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageFlags
open Packages ApplicationPackageFrameLayout

/-- Initialization flags follow original source identities when Hide_Outer
compacts the native scalar or Boolean table. -/
def Rows (info : PackageBindings.Metadata) (kind : FunctionBindings.ScalarKind)
    (reference : α → Row) (field : α → Bool) (globals locals : Nat → Bool) (names : List α) : Prop :=
  ∀ row ∈ names, (match rowAddress info kind (reference row) with
    | .global i => globals i | .local i => locals i) = field row

def Bounded (bound : Nat) (locals : Nat → Bool) : Prop :=
  ∀ i, bound < i → locals i = false

def nativeField (field : α → Bool) (fallback : α) (names : List α) (i : Nat) : Bool :=
  decide (0 < i ∧ i ≤ names.length) && field (names.getD (i - 1) fallback)

/-- Every active compact slot has the flag of its persistent local/global
identity. Inactive native slots map past the source, where no local exists. -/
theorem Rows.view {info kind} {reference : α → Row} {field : α → Bool}
    {globals locals : Nat → Bool} {names : List α} {bound : Nat}
    (rows : Rows info kind reference field globals locals names)
    (outside : Bounded bound locals) (fallback : α) :
    viewField (slotAddress bound info kind (names.map reference)) globals locals = nativeField field fallback names := by
  funext i
  by_cases live : 0 < i ∧ i ≤ names.length
  · have within : i - 1 < names.length := by omega
    have mapped : 0 < i ∧ i ≤ (names.map reference).length := by simpa only [List.length_map] using live
    have chosen := rows names[i - 1] (List.getElem_mem within)
    simp only [viewField, slotAddress, mapped, ↓reduceIte, nativeField, live, decide_true,
      Bool.true_and, and_self, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem within, Option.map_some, Option.getD_some]
    cases address : rowAddress info kind (reference names[i - 1]) <;>
      simpa only [address] using chosen
  · have missing : ¬(0 < i ∧ i ≤ (names.map reference).length) := by simpa only [List.length_map] using live
    simp only [viewField, slotAddress, missing, ↓reduceIte, nativeField, live, decide_false, Bool.false_and]
    exact outside _ (by omega)

theorem Rows.retain {info kind} {reference : α → Row} {field : α → Bool}
    {globals locals names retained} (rows : Rows info kind reference field globals locals names)
    (kept : retained.Sublist names) : Rows info kind reference field globals locals retained :=
  fun row member => rows row (kept.subset member)

/-- Adding the new source-local flag preserves every prior retained row.
The native table may have compacted before this append. -/
theorem Rows.append {info kind} {reference : α → Row} {field : α → Bool}
    {globals locals names} (rows : Rows info kind reference field globals locals names) (new : α)
    (fresh : ∀ row ∈ names, (reference row).first ≠ (reference new).first)
    (localName : rowAddress info kind (reference new) = .local (reference new).first) :
    Rows info kind reference field globals (Integer.put locals (reference new).first (field new)) (names ++ [new]) := by
  intro row member
  rcases List.mem_append.mp member with prior | added
  · have original := rows row prior
    unfold rowAddress at original ⊢
    cases found : stateIndex info kind (reference row) with
    | none =>
      simpa only [found, Integer.put, fresh row prior, ↓reduceIte] using original
    | some identity => simpa only [found] using original
  · cases List.mem_singleton.mp added
    simp only [localName, Integer.put, ↓reduceIte]

theorem Bounded.put {bound locals identity} (outside : Bounded bound locals)
    (within : identity ≤ bound) (value : Bool) : Bounded bound (Integer.put locals identity value) := by
  intro other high
  rw [Integer.put, ite_eq_right (by omega : other ≠ identity)]
  exact outside other high


def scalarReference (row : ScalarExpression.Binding) : Row :=
  ⟨row.first, row.after, row.qualifierFirst, row.qualifierAfter⟩

def booleanReference (row : BooleanBindings.Binding) : Row :=
  ⟨row.first, row.after, row.qualifierFirst, row.qualifierAfter⟩

def refinable (row : ScalarExpression.Binding) : Bool :=
  row.mutable || decide (row.bounds.lower < row.bounds.upper)

theorem scalar_static {info globals locals bound} {ctx : Predicate.ParseContext}
    (rows : Rows info .integer scalarReference (·.isStatic) globals locals ctx.scalarNames)
    (outside : Bounded bound locals) :
    viewField (layout bound info ctx).integers globals locals = Predicate.ScalarMetadata.staticness ctx.scalarNames :=
  rows.view outside ScalarExpression.emptyBinding

theorem scalar_refinable {info globals locals bound} {ctx : Predicate.ParseContext}
    (rows : Rows info .integer scalarReference refinable globals locals ctx.scalarNames)
    (outside : Bounded bound locals) :
    viewField (layout bound info ctx).integers globals locals =
      Predicate.ScalarMetadata.refinable ctx.scalarNames ctx.scalarNames.length := by
  change viewField (slotAddress bound info .integer (ctx.scalarNames.map scalarReference)) globals locals = _
  rw [rows.view outside ScalarExpression.emptyBinding]
  funext i
  by_cases live : 0 < i ∧ i ≤ ctx.scalarNames.length
  · simp only [nativeField, Predicate.ScalarMetadata.refinable, Predicate.ScalarMetadata.readsFlowBounds,
      live, and_self, decide_true, Bool.true_and, Nat.not_lt.mpr live.2, decide_false, Bool.or_false,
      refinable, ScalarExpression.binding]
    rfl
  · simp only [nativeField, Predicate.ScalarMetadata.refinable, live, decide_false, Bool.false_and]

theorem boolean_initialized {info globals locals bound} {ctx : Predicate.ParseContext}
    (rows : Rows info .boolean booleanReference (fun _ => true) globals locals ctx.booleanNames)
    (outside : Bounded bound locals) :
    viewField (layout bound info ctx).booleans globals locals = (BooleanBindings.analysis ctx.booleanNames).initialized := by
  change viewField (slotAddress bound info .boolean (ctx.booleanNames.map booleanReference)) globals locals = _
  rw [rows.view outside ({} : BooleanBindings.Binding)]
  funext i
  simp only [nativeField, Bool.and_true, BooleanBindings.analysis]

theorem boolean_mutable {info globals locals bound} {ctx : Predicate.ParseContext}
    (rows : Rows info .boolean booleanReference (·.mutable) globals locals ctx.booleanNames)
    (outside : Bounded bound locals) :
    viewField (layout bound info ctx).booleans globals locals = (BooleanBindings.analysis ctx.booleanNames).mutable :=
  rows.view outside ({} : BooleanBindings.Binding)

end Silver.ScalarFunctions.Initializers.PackageFlags
