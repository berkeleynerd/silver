module

public import Silver.PackageInitializationRanges

@[expose] public section

namespace Silver.ApplicationPackageInitializers
open Packages

inductive ConstantSeed where
  | integer (identity : Nat) (value : Int)
  | boolean (identity : Nat) (value : Bool)
  deriving DecidableEq, Repr

def ConstantSeed.identity : ConstantSeed → Nat
  | .integer identity _ | .boolean identity _ => identity

def ConstantSeed.value : ConstantSeed → ScalarFunctions.Value
  | .integer _ value => .integer value
  | .boolean _ value => .boolean value

def ConstantSeed.Valid : ConstantSeed → Prop
  | .integer _ value => Integer.InRange value
  | .boolean _ _ => True

def constantLayout : FrameLayout := ⟨Address.local, Address.local⟩

def ConstantSeed.initializer : ConstantSeed → LocalInitializer
  | .integer identity value =>
      ⟨.integer identity, .integer (.singleton value), .integer (.snapshot value), constantLayout, .empty, {}⟩
  | .boolean identity value =>
      ⟨.boolean identity, .boolean, .boolean (.booleanLiteral value), constantLayout, .empty, {}⟩

theorem ConstantSeed.readable (seed : ConstantSeed) : seed.initializer.Readable := by
  cases seed <;> constructor <;> trivial

theorem ConstantSeed.evaluate (seed : ConstantSeed) (state : SharedState) :
    seed.initializer.value.evaluate (scalarState (state.view constantLayout)) = seed.value := by
  cases seed <;> rfl

theorem ConstantSeed.check {seed : ConstantSeed} (valid : seed.Valid) (ranges : SharedRanges) :
    seed.initializer.check ranges = some (seed.initializer.declare ranges) := by
  cases seed with
  | integer identity value =>
    have bounded : (Integer.Interval.singleton value).Bounded := ⟨valid, valid⟩
    have inferred : (Integer.Expr.snapshot value).infer (ranges.view constantLayout) =
        some (Integer.Interval.singleton value) := by
      have nonempty : (Integer.Interval.singleton value).isEmpty = false := by
        simp only [Integer.Interval.singleton, Integer.Interval.isEmpty, Int.lt_irrefl, decide_false]
      simp only [Integer.Expr.infer, Integer.accepted, Integer.checked, nonempty,
        Bool.false_eq_true, ite_false, bounded, ite_true]
    change ((Integer.Expr.snapshot value).infer (ranges.view constantLayout)).bind
      (fun bounds => if !bounds.isEmpty && bounds.included (.singleton value) then
        some {ranges with locals := Integer.put ranges.locals identity (some bounds)} else none) =
      some {ranges with locals := Integer.put ranges.locals identity (some (.singleton value))}
    rw [inferred]
    simp [Integer.Interval.included, Integer.Interval.isEmpty, Integer.Interval.singleton]
  | boolean identity value => rfl

theorem constant_seeds_check (seeds : List ConstantSeed) (ranges : SharedRanges)
    (valid : ∀ seed ∈ seeds, seed.Valid) :
    checkInitializers ranges (seeds.map ConstantSeed.initializer) =
      some (initializerDomains ranges (seeds.map ConstantSeed.initializer)) := by
  induction seeds generalizing ranges with
  | nil => rfl
  | cons seed rest ih =>
    simp only [List.map_cons, checkInitializers, initializerDomains,
      seed.check (valid seed List.mem_cons_self), Option.bind_some]
    exact ih _ (fun next member => valid next (List.mem_cons_of_mem _ member))

theorem constant_seeds_readable (seeds : List ConstantSeed) :
    ∀ item ∈ seeds.map ConstantSeed.initializer, item.Readable := by
  intro item member
  obtain ⟨seed, _, rfl⟩ := List.mem_map.mp member
  exact seed.readable

end Silver.ApplicationPackageInitializers
