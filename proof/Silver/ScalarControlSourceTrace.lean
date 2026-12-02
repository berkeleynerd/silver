module

public import Silver.ScalarControlBlockAppend

@[expose] public section

/-! A finite unfolding of a source decoder. The application and ordinary
readers choose different native child calls; both assemble the same kinds of
statement blocks from the source-selected positions and successors. -/
namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.SourceTree
open Predicate ControlBlocks

inductive Node (Site : Type)
  | leaf (code : Block)
  | follow (child : Site)
  | sequence (head tail : Site)
  | conditional (guard : Control.Arm) (yes no : Site)
  | iteration (inner : ParseContext) (index : Nat) (header : Loops.Header) (body : Site)

def Node.read {Site} (child : Site → Option Block) : Node Site → Option Block
  | .leaf code => some code
  | .follow site => child site
  | .sequence head tail => (child head).bind fun x => (child tail).map x.append
  | .conditional guard yes no => (child yes).bind fun y => (child no).map (fun n => .conditional guard y n .empty)
  | .iteration inner index header body => (child body).map (fun v => .iteration inner index header v .empty)

def read {Site} (step : Site → Option (Node Site)) : Nat → Site → Option Block
  | 0, _ => none
  | fuel + 1, site => (step site).bind (Node.read (read step fuel))

private theorem pair_preserved {Site : Type} {a b : Site → Option Block}
    (same : ∀ key value, a key = some value → b key = some value)
    (join : Block → Block → Block) (one two : Site) {result}
    (hit : ((a one).bind fun x => (a two).map (join x)) = some result) :
    ((b one).bind fun x => (b two).map (join x)) = some result := by
  obtain ⟨x, first, tail⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨y, second, rfl⟩ := Option.map_eq_some_iff.mp tail
  rw [same _ _ first, same _ _ second]; rfl

theorem Node.preserves {Site} (n : Node Site) {a b : Site → Option Block}
    (same : ∀ key value, a key = some value → b key = some value)
    {value} (hit : n.read a = some value) : n.read b = some value := by
  cases n with
  | leaf => exact hit
  | follow site => exact same site value hit
  | sequence head tail => exact pair_preserved same Block.append head tail hit
  | conditional guard yes no => exact pair_preserved same (fun y n => .conditional guard y n .empty) yes no hit
  | iteration inner index header body =>
    obtain ⟨parsed, found, rfl⟩ := Option.map_eq_some_iff.mp
      (show (a body).map (fun code => Block.iteration inner index header code .empty) = some value from hit)
    simp only [Node.read, same _ _ found]; rfl

theorem read_more {Site} (step : Site → Option (Node Site)) {n m}
    (room : n ≤ m) : ∀ site value, read step n site = some value → read step m site = some value := by
  induction n generalizing m with
  | zero => intro _ _ missing; contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      intro site value found
      obtain ⟨node, selected, inside⟩ := Option.bind_eq_some_iff.mp found
      apply Option.bind_eq_some_iff.mpr
      exact ⟨node, selected, node.preserves (ih (Nat.le_of_succ_le_succ room)) inside⟩

def Trace {Site} (step : Site → Option (Node Site)) (site : Site) (code : Block) : Prop :=
  ∃ fuel, read step fuel site = some code

theorem Trace.unique {Site step site a b} (left : @Trace Site step site a) (right : Trace step site b) : a = b := by
  obtain ⟨i, one⟩ := left
  obtain ⟨j, two⟩ := right
  exact Option.some.inj ((read_more step (Nat.le_max_left i j) site a one).symm.trans
    (read_more step (Nat.le_max_right i j) site b two))

theorem Trace.leaf {Site step site code} (selected : step site = some (.leaf code : Node Site)) :
    Trace step site code :=
  ⟨1, by rw [read, selected]; rfl⟩

theorem Trace.follow {Site step site child code} (selected : step site = some (.follow child : Node Site))
    (part : Trace step child code) : Trace step site code := by
  obtain ⟨fuel, hit⟩ := part
  exact ⟨fuel+1, by rw [read, selected]; exact hit⟩

theorem Trace.sequence {Site step site head tail one two} (selected : step site = some (.sequence head tail : Node Site))
    (a : Trace step head one) (b : Trace step tail two) : Trace step site (one.append two) := by
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  refine ⟨max i j + 1, ?_⟩
  rw [read, selected]
  change ((read step _ head).bind fun v => (read step _ tail).map v.append) = _
  rw [read_more step (Nat.le_max_left i j) _ _ x, read_more step (Nat.le_max_right i j) _ _ y]; rfl

theorem Trace.conditional {Site step site guard yes no one two}
    (selected : step site = some (.conditional guard yes no : Node Site)) (a : Trace step yes one) (b : Trace step no two) :
    Trace step site (.conditional guard one two .empty) := by
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  refine ⟨max i j + 1, ?_⟩
  rw [read, selected]
  change ((read step _ yes).bind fun v => (read step _ no).map (fun w => Block.conditional guard v w .empty)) = _
  rw [read_more step (Nat.le_max_left i j) _ _ x, read_more step (Nat.le_max_right i j) _ _ y]; rfl

theorem Trace.iteration {Site step site inner index header body code}
    (selected : step site = some (.iteration inner index header body : Node Site)) (a : Trace step body code) :
    Trace step site (.iteration inner index header code .empty) := by
  obtain ⟨fuel, hit⟩ := a
  refine ⟨fuel+1, ?_⟩
  rw [read, selected]
  change ((read step fuel body).map (fun v => Block.iteration inner index header v .empty)) = _
  rw [hit]; rfl

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.SourceTree
