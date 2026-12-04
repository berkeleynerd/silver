module

public import Silver.ScalarInitializerEntries

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageStored
open Occurrence Packages

/-- Package locals use defining source bytes as identities. At the current
declaration cursor no later local has been initialized, and this scalar-only
frame has allocated no array cells. -/
structure Frontier (cursor : Nat) (facts : Facts) : Prop where
  arrays : facts.integerArrays = []
  integers : ∀ i, cursor ≤ i → facts.captured i = none
  booleans : ∀ i, cursor ≤ i → facts.booleans.initialized i = false

theorem Frontier.mono {cursor next facts} (before : Frontier cursor facts) (advance : cursor ≤ next) :
    Frontier next facts :=
  ⟨before.arrays, fun i later => before.integers i (Nat.le_trans advance later),
    fun i later => before.booleans i (Nat.le_trans advance later)⟩

theorem Frontier.fresh {cursor facts i} (before : Frontier cursor facts) (later : cursor ≤ i) :
    facts.FreshInteger i ∧ facts.booleans.initialized i = false :=
  ⟨Facts.freshInteger_package before.arrays (before.integers i later), before.booleans i later⟩

/-- Each physical semicolon moves past the installed defining byte. The
captured interval remains available to subsequent initializers, while all
identities at or after their cursor are still fresh. -/
theorem Frontier.integer {cursor next facts i mutable domain} (before : Frontier cursor facts)
    (advance : cursor ≤ next) (written : i < next) (caller : Caller) (rhs : IntegerOperand) (bounds : Integer.Interval) :
    Frontier next ((Target.integer i mutable domain).installFacts facts caller rhs bounds) := by
  refine ⟨before.arrays, ?_, fun j later => before.booleans j (Nat.le_trans advance later)⟩
  intro j later
  have different : j ≠ i := by omega
  change Integer.put facts.captured i (some bounds) j = none
  simp only [Integer.put, different, ↓reduceIte]
  exact before.integers j (Nat.le_trans advance later)

theorem Frontier.boolean {cursor next facts i mutable} (before : Frontier cursor facts)
    (advance : cursor ≤ next) (written : i < next) (caller : Caller) (rhs : BooleanOperand) :
    Frontier next ((Target.boolean i mutable).installFacts facts caller rhs ()) := by
  refine ⟨before.arrays, fun j later => before.integers j (Nat.le_trans advance later), ?_⟩
  intro j later
  have different : j ≠ i := by omega
  change (facts.booleans.initialize i mutable).initialized j = false
  rw [(Boolean.Analysis.initialize_other _ _ _ _ different).1]
  exact before.booleans j (Nat.le_trans advance later)

def beforeCursor (cursor : Nat) : Cell → Prop
  | .integer i | .boolean i => i < cursor

private theorem ranges_clear {cursor : Nat} {bindings : List InputBinding} (ordered : ∀ b ∈ bindings, beforeCursor cursor b.target)
    (ranges : Integer.Ranges) (clear : ∀ i, cursor ≤ i → ranges i = none) :
    ∀ i, cursor ≤ i → inputRangesFrom ranges bindings i = none := by
  induction bindings generalizing ranges with
  | nil => exact clear
  | cons b rest ih =>
    apply ih (fun item member => ordered item (List.mem_cons_of_mem _ member))
    intro i later
    have old := ordered b List.mem_cons_self
    cases b with
    | mk target domain =>
      cases target with
      | integer identity =>
        have different : i ≠ identity := by
          change identity < cursor at old
          omega
        cases domain with
        | integer bounds =>
          simp only [extendRanges, Integer.put, different, ↓reduceIte]
          exact clear i later
        | boolean | array => exact clear i later
      | boolean identity => cases domain <;> exact clear i later

private theorem booleans_clear {cursor : Nat} {bindings : List InputBinding} (ordered : ∀ b ∈ bindings, beforeCursor cursor b.target)
    (flags : Boolean.Analysis) (mutable : Nat → Bool) (clear : ∀ i, cursor ≤ i → flags.initialized i = false) :
    ∀ i, cursor ≤ i →
      (bindings.foldl (fun before binding => match binding.target, binding.domain with
        | .boolean j, .boolean => before.initialize j (mutable j)
        | _, _ => before) flags).initialized i = false := by
  induction bindings generalizing flags with
  | nil => exact clear
  | cons b rest ih =>
    apply ih (fun item member => ordered item (List.mem_cons_of_mem _ member))
    intro i later
    have old := ordered b List.mem_cons_self
    cases b with
    | mk target domain =>
      cases target with
      | integer identity => cases domain <;> exact clear i later
      | boolean identity =>
        have different : i ≠ identity := by
          change identity < cursor at old
          omega
        cases domain with
        | integer | array => exact clear i later
        | boolean =>
          change (flags.initialize identity (mutable identity)).initialized i = false
          rw [(Boolean.Analysis.initialize_other _ _ _ _ different).1]
          exact clear i later

/-- Source-ordered formal bindings establish the initial package frontier;
no particular formal values, initializer success or routine call is assumed. -/
theorem parameter_frontier {cursor : Nat} {bindings : List InputBinding} (ordered : ∀ b ∈ bindings, beforeCursor cursor b.target)
    (analysis : Integer.Analysis) (booleans : Boolean.Analysis) :
    Frontier cursor (parameterFacts bindings analysis booleans) := by
  refine ⟨rfl, ranges_clear ordered Integer.emptyRanges (fun _ _ => rfl), ?_⟩
  exact booleans_clear ordered {} booleans.mutable (fun _ _ => rfl)

end Silver.ScalarFunctions.Initializers.PackageStored
