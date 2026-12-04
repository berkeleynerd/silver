module

public import Silver.ScalarControlSourceTrace

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.SourceTree
open ControlBlocks

/-- The same source-selected nodes and block, recording a property of each
actual scanner invocation, including the two children of every branch. -/
inductive CheckedTrace {Key : Type} (step : Key → Option (Node Key)) (legal : Key → Prop) : Key → Block → Prop
  | leaf {key code} : legal key → step key = some (.leaf code) → CheckedTrace step legal key code
  | follow {key child code} : legal key → step key = some (.follow child) → CheckedTrace step legal child code →
      CheckedTrace step legal key code
  | sequence {key head tail a b} : legal key → step key = some (.sequence head tail) →
      CheckedTrace step legal head a → CheckedTrace step legal tail b → CheckedTrace step legal key (a.append b)
  | conditional {key guard yes no a b} : legal key → step key = some (.conditional guard yes no) →
      CheckedTrace step legal yes a → CheckedTrace step legal no b → CheckedTrace step legal key (.conditional guard a b .empty)
  | iteration {key inner index header body code} : legal key → step key = some (.iteration inner index header body) →
      CheckedTrace step legal body code → CheckedTrace step legal key (.iteration inner index header code .empty)

theorem CheckedTrace.source {Key step legal key code} (trace : @CheckedTrace Key step legal key code) : Trace step key code := by
  induction trace with
  | leaf _ pick => exact .leaf pick
  | follow _ pick _ child => exact .follow pick child
  | sequence _ pick _ _ left right => exact .sequence pick left right
  | conditional _ pick _ _ left right => exact .conditional pick left right
  | iteration _ pick _ child => exact .iteration pick child

def Node.Children {Key} (P : Key → Prop) : Node Key → Prop
  | .leaf _ => True
  | .follow child | .iteration _ _ _ child => P child
  | .sequence a b | .conditional _ a b => P a ∧ P b

def CheckedFrom {Key} (step : Key → Option (Node Key)) (legal : Key → Prop) (key : Key) : Prop :=
  ∀ code, Trace step key code → CheckedTrace step legal key code

theorem check_children {Key step legal key} (top : legal key)
    (children : ∀ node, step key = some node → node.Children (CheckedFrom step legal)) :
    @CheckedFrom Key step legal key := by
  intro code trace
  obtain ⟨fuel, selected⟩ := trace
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    obtain ⟨node, find, inside⟩ := Option.bind_eq_some_iff.mp selected
    have next := children node find
    cases node with
    | leaf x => cases Option.some.inj inside; exact .leaf top find
    | follow k => exact .follow top find (next _ ⟨fuel, inside⟩)
    | sequence a b | conditional _ a b =>
      obtain ⟨x, one, rest⟩ := Option.bind_eq_some_iff.mp inside
      obtain ⟨y, two, rfl⟩ := Option.map_eq_some_iff.mp rest
      first
        | exact .sequence top find (next.1 _ ⟨fuel, one⟩) (next.2 _ ⟨fuel, two⟩)
        | exact .conditional top find (next.1 _ ⟨fuel, one⟩) (next.2 _ ⟨fuel, two⟩)
    | iteration _ _ _ k =>
      obtain ⟨x, nested, rfl⟩ := Option.map_eq_some_iff.mp inside
      exact .iteration top find (next _ ⟨fuel, nested⟩)

theorem check_node {Key step legal key node} (top : legal key) (find : step key = some node)
    (children : node.Children (CheckedFrom step legal)) : @CheckedFrom Key step legal key :=
  check_children top (fun _ read => Option.some.inj (find.symm.trans read) ▸ children)

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.SourceTree
