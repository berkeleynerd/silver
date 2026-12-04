module

public import Silver.ApplicationUnits
public import Silver.ScalarAssociations

@[expose] public section

/-! Original-source identities shared by Integer and Boolean call operands.
Formal order is computed from the written actuals and keeps each payload paired
with its original span. -/
namespace Silver.ScalarFunctions.Occurrence

structure Site where
  unit : ApplicationUnits.UnitKind
  span : ApplicationUnits.Span
  deriving DecidableEq, Repr

inductive Callee
  | localFunction (identity : Nat)
  | packageFunction (identity : Nat)
  deriving DecidableEq, Repr

structure Key where
  site : Site
  kind : FunctionBindings.ScalarKind
  callee : Callee
  deriving DecidableEq, Repr

def Site.width (site : Site) : Nat := site.span.after - site.span.first

/-- A nested call starts past its enclosing designator and stays in its unit. -/
def Site.Nested (inner outer : Site) : Prop :=
  inner.unit = outer.unit ∧ outer.span.first < inner.span.first ∧
    inner.span.first < inner.span.after ∧ inner.span.after ≤ outer.span.after

instance (inner outer : Site) : Decidable (inner.Nested outer) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem Site.Nested.width_lt {inner outer : Site} (nested : inner.Nested outer) :
    inner.width < outer.width := by
  obtain ⟨_, _, _, _⟩ := nested
  unfold width
  omega

/-- Offset both endpoints of a one-based, half-open span together. -/
def Site.inPool (site : Site) (bundle : ApplicationUnits.Bundle) : ApplicationUnits.Span :=
  let offset := (bundle.units site.unit).first - 1
  ⟨offset + site.span.first, offset + site.span.after⟩

def Site.fromPool (unit : ApplicationUnits.UnitKind) (bundle : ApplicationUnits.Bundle)
    (span : ApplicationUnits.Span) : Site :=
  let offset := (bundle.units unit).first - 1
  ⟨unit, ⟨span.first - offset, span.after - offset⟩⟩

theorem Site.fromPool_inPool (site : Site) (bundle : ApplicationUnits.Bundle) :
    fromPool site.unit bundle (site.inPool bundle) = site := by
  cases site with
  | mk unit span => cases span; simp [inPool, fromPool]

theorem Site.inPool_bounds {site : Site} {bundle : ApplicationUnits.Bundle}
    (valid : bundle.Valid) (start : 0 < site.span.first)
    (ordered : site.span.first < site.span.after)
    (finish : site.span.after ≤ (bundle.unitSource site.unit).length + 1) :
    (bundle.units site.unit).first ≤ (site.inPool bundle).first ∧
      (site.inPool bundle).first < (site.inPool bundle).after ∧
      (site.inPool bundle).after ≤ (bundle.units site.unit).after := by
  have bounds := bundle.span_bounds valid site.unit
  rw [bundle.unitSource_length valid site.unit] at finish
  unfold inPool
  dsimp only
  omega

structure Payload (α : Type) where
  span : ApplicationUnits.Span
  value : α

structure Entry (α : Type) where
  key : Key
  written : List (ScalarAssociations.Entry (Payload α))

/-- A second interpretation of the same source occurrence makes lookup fail,
even if only one interpretation agrees with the requested declaration or kind. -/
def lookup (entries : List (Entry α)) (key : Key) : Option (Entry α) :=
  match entries.filter (fun entry => decide (entry.key.site = key.site)) with
  | [entry] => if entry.key = key then some entry else none
  | _ => none

theorem lookup_iff {entries : List (Entry α)} {key : Key} {entry : Entry α} :
    lookup entries key = some entry ↔
      entries.filter (fun item => decide (item.key.site = key.site)) = [entry] ∧ entry.key = key := by
  unfold lookup
  generalize entries.filter (fun item => decide (item.key.site = key.site)) = hits
  cases hits with
  | nil => simp
  | cons first rest =>
    cases rest with
    | nil =>
      by_cases same : first.key = key
      · simp only [same, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true]
        exact ⟨fun equal => ⟨equal, equal ▸ same⟩, And.left⟩
      · simp only [same, ↓reduceIte, reduceCtorEq, List.cons.injEq, and_true, false_iff]
        rintro ⟨rfl, equal⟩
        exact same equal
    | cons => simp

theorem lookup_mem {entries : List (Entry α)} {key : Key} {entry : Entry α}
    (found : lookup entries key = some entry) : entry ∈ entries := by
  have filtered := (lookup_iff.mp found).1
  have member : entry ∈ entries.filter (fun item => decide (item.key.site = key.site)) := by
    rw [filtered]
    exact List.mem_cons_self
  exact (List.mem_filter.mp member).1

/-- The selected source slots must be a permutation of the called formal slice.
The existing association reader then supplies its canonical formal order. -/
def formalOrder (first count : Nat) :
    List (ScalarAssociations.Entry α) → Option (List (ScalarAssociations.Entry α))
  | [] => if count = 0 then some [] else none
  | head :: tail =>
    let written := head :: tail
    if (written.map Prod.fst).Perm (List.range' first count) then
      some (ScalarAssociations.arrange head.2 written first count)
    else none

theorem formalOrder_spec {first count : Nat} {written ordered : List (ScalarAssociations.Entry α)}
    (found : formalOrder first count written = some ordered) :
    written.Perm ordered ∧ ordered.map Prod.fst = List.range' first count := by
  cases written with
  | nil =>
    simp only [formalOrder] at found
    split at found
    · rename_i zero
      cases found
      simp [zero]
    · contradiction
  | cons head tail =>
    simp only [formalOrder] at found
    split at found
    · rename_i complete
      cases found
      have unique := complete.nodup_iff.mpr List.nodup_range'
      exact ⟨ScalarAssociations.arrange_permutation head.2 unique complete,
        ScalarAssociations.arrange_keys _ _ _ _⟩
    · contradiction

theorem formalOrder_complete {first count : Nat} {written : List (ScalarAssociations.Entry α)}
    (complete : (written.map Prod.fst).Perm (List.range' first count)) :
    ∃ ordered, formalOrder first count written = some ordered := by
  cases written with
  | nil =>
    have zero := complete.length_eq
    simp only [List.map_nil, List.length_nil, List.length_range'] at zero
    exact ⟨[], by simp [formalOrder, ← zero]⟩
  | cons head tail =>
    exact ⟨ScalarAssociations.arrange head.2 (head :: tail) first count,
      by simp only [formalOrder, complete, ↓reduceIte]⟩

end Silver.ScalarFunctions.Occurrence
