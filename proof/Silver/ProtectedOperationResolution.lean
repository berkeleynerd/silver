module

public import Silver.ScalarCallableVisibility

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Resolution
open PackageBindings ScalarFunctions.Visibility

/-- The native loop returns the first matching member in its protected
completion prefix. A name in the ordinary package suffix never participates. -/
def firstMatching (test : Nat → Bool) (first : Nat) : Nat → Option Nat
  | 0 => none
  | count + 1 => if test first then some first else firstMatching test (first + 1) count

def FirstIn (test : Nat → Bool) (first count identity : Nat) : Prop :=
  first ≤ identity ∧ identity < first + count ∧ test identity = true ∧
    ∀ other, first ≤ other → other < identity → test other = false

theorem firstMatching_iff (test : Nat → Bool) (first count identity : Nat) :
    firstMatching test first count = some identity ↔ FirstIn test first count identity := by
  induction count generalizing first with
  | zero =>
    constructor
    · intro impossible
      contradiction
    · rintro ⟨lo, hi, _⟩
      omega
  | succ count ih =>
    rw [firstMatching]
    by_cases hit : test first = true
    · rw [ite_eq_left hit]
      constructor
      · rintro same
        cases Option.some.inj same
        exact ⟨by omega, by omega, hit, fun _ lower upper => by omega⟩
      · rintro ⟨lo, _, _, skipped⟩
        have eq : identity = first := by
          apply Classical.byContradiction
          intro apart
          have := skipped first (Nat.le_refl _) (by omega)
          simp [hit] at this
        simp [eq]
    · rw [ite_eq_right hit, ih]
      have missed := Bool.eq_false_iff.mpr hit
      constructor
      · rintro ⟨lo, hi, matchId, skipped⟩
        refine ⟨by omega, by omega, matchId, ?_⟩
        intro other lower upper
        by_cases here : other = first
        · simpa only [here] using missed
        · exact skipped other (by omega) upper
      · rintro ⟨lo, hi, matchId, skipped⟩
        have apart : first ≠ identity := fun eq => hit (eq.symm ▸ matchId)
        exact ⟨by omega, by omega, matchId, fun other lower upper => skipped other (by omega) upper⟩

/-- Fields read by Protected_Operation_At in addition to the existing
function catalogue. They retain the original object declaration span and the
number of protected signatures in the shared routine table. -/
structure Scope where
  catalog : Catalog
  object : NameSpan
  protectedCount : Nat
  allowsProtected : Bool

def Scope.limit (scope : Scope) : Nat :=
  min scope.catalog.library.completed scope.protectedCount

def Scope.matchesSlot (scope : Scope) (text : Text) (member : NameSpan)
    (kind : RoutineKind) (identity : Nat) : Bool :=
  let routine := scope.catalog.library.routineAt identity
  decide (routine.kind = kind) && sameName text member routine.specName

def thirdMember (bytes : Source) (after : Nat) : NameSpan :=
  let first := Compose.skipAt bytes (Compose.fixedAfter bytes after "." false)
  ⟨first, Compose.nameAfter bytes first⟩

def member (scope : Scope) (text : Text) (ctx : Predicate.ParseContext) (position : Nat) : Option NameSpan :=
  let cat := scope.catalog
  if !scope.allowsProtected || (cat.role != .main && cat.role != .packageRoutine) || scope.object == {} then none
  else
    let ref := QualifiedNames.read text.bytes position
    let firstName := qualifier ref
    let second := ScalarFunctions.Visibility.member ref
    if ref.after = 0 ∨ hidden text ctx cat firstName {} = true then none
    else if cat.role = .main then
      if sameName text firstName ⟨cat.library.nameFirst, cat.library.nameAfter⟩ &&
          sameName text second scope.object then some (thirdMember text.bytes ref.after) else none
    else if sameName text firstName scope.object then some second else none

def read (scope : Scope) (text : Text) (ctx : Predicate.ParseContext)
    (position : Nat) (kind : RoutineKind) : Option (Nat × Nat) := do
  let selected ← member scope text ctx position
  if selected.after ≤ position then none
  else
    let identity ← firstMatching (scope.matchesSlot text selected kind) 1 scope.limit
    return (identity, selected.after)

/-- Each accepted path starts at the actual original qualifier and uses the
nearest visible binding. Main consumes three names; the package wrapper consumes
two. Every preceding active candidate is explicitly ruled out. -/
structure Selected (scope : Scope) (text : Text) (ctx : Predicate.ParseContext)
    (position : Nat) (kind : RoutineKind) (identity after : Nat) : Prop where
  writableContext : scope.allowsProtected = true
  owner : scope.object ≠ {}
  head : let ref := QualifiedNames.read text.bytes position
    ref.after ≠ 0 ∧ Clear text ctx scope.catalog (qualifier ref) {} ∧
    ∃ selected, ((scope.catalog.role = .main ∧
        sameName text (qualifier ref) ⟨scope.catalog.library.nameFirst, scope.catalog.library.nameAfter⟩ = true ∧
        sameName text (ScalarFunctions.Visibility.member ref) scope.object = true ∧
        selected = thirdMember text.bytes ref.after) ∨
      (scope.catalog.role = .packageRoutine ∧ sameName text (qualifier ref) scope.object = true ∧
        selected = ScalarFunctions.Visibility.member ref)) ∧
      after = selected.after ∧ position < after ∧ FirstIn (scope.matchesSlot text selected kind) 1 scope.limit identity

private theorem member_iff {scope : Scope} {text ctx position selected} :
    member scope text ctx position = some selected ↔
    scope.allowsProtected = true ∧ scope.object ≠ {} ∧
    let ref := QualifiedNames.read text.bytes position
    ref.after ≠ 0 ∧ Clear text ctx scope.catalog (qualifier ref) {} ∧
    ((scope.catalog.role = .main ∧
        sameName text (qualifier ref) ⟨scope.catalog.library.nameFirst, scope.catalog.library.nameAfter⟩ = true ∧
        sameName text (ScalarFunctions.Visibility.member ref) scope.object = true ∧
        selected = thirdMember text.bytes ref.after) ∨
      (scope.catalog.role = .packageRoutine ∧ sameName text (qualifier ref) scope.object = true ∧
        selected = ScalarFunctions.Visibility.member ref)) := by
  cases role : scope.catalog.role <;>
    simp [member, role, ← hidden_false_iff, Option.ite_none_right_eq_some, eq_comm (a := selected),
      and_assoc, and_left_comm, and_comm]

theorem read_iff {scope text ctx position kind identity after} :
    read scope text ctx position kind = some (identity, after) ↔ Selected scope text ctx position kind identity after := by
  constructor
  · intro result
    obtain ⟨s, received, result⟩ := Option.bind_eq_some_iff.mp result
    split at result
    · contradiction
    · rename_i advances
      obtain ⟨id, found, equal⟩ := Option.bind_eq_some_iff.mp result
      cases Option.some.inj equal
      obtain ⟨eligible, owner, real, visible, qualification⟩ := member_iff.mp received
      exact ⟨eligible, owner, real, visible, s, qualification, rfl, by omega, (firstMatching_iff ..).mp found⟩
  · rintro ⟨eligible, owner, real, visible, s, qualification, rfl, advanced, first⟩
    have received := member_iff.mpr ⟨eligible, owner, real, visible, qualification⟩
    simp only [read, Option.bind_eq_bind, received, Option.bind_some, Nat.not_le_of_gt advanced, ↓reduceIte,
      (firstMatching_iff ..).mpr first]
    rfl

end Silver.Packages.ProtectedObjects.Resolution
