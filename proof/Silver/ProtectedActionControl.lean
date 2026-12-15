module

public import Silver.ScalarControlApplicationSourceTrace

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionControl
open Compose Predicate ApplicationPackages
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlBlocks
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open SourceTree (Node)

/-- A physical action can contain conditionals and basic statements, but no
iteration at any depth. Procedure exclusion is the separate caller flag. -/
def LoopFree : Block → Prop
  | .empty => True
  | .basic _ rest | .procedure _ rest => LoopFree rest
  | .conditional _ yes no rest => LoopFree yes ∧ LoopFree no ∧ LoopFree rest
  | .iteration .. => False

theorem LoopFree.append {first rest : Block} (one : LoopFree first) (two : LoopFree rest) :
    LoopFree (first.append rest) := by
  induction first with
  | empty => exact two
  | basic _ _ ih | procedure _ _ ih => exact ih one
  | conditional _ _ _ _ _ _ ih => exact ⟨one.1, one.2.1, ih one.2.2⟩
  | iteration => exact False.elim one

private theorem basic_loop_free {file} {site : BasicStatement.Site file} {code : Block}
    (read : site.block = some code) : LoopFree code := by
  classical
  unfold BasicStatement.Site.block at read
  split at read
  · obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp read
    cases same
    trivial
  · split at read
    · cases Option.some.inj read
      trivial
    · contradiction

def Locked : SourceSite → Prop
  | .range scope _ _ | .statement scope _ | .arms scope _ | .alternative scope _ =>
    scope.catalog.role = .protectedAction

def Closed : Node SourceSite → Prop
  | .leaf code => LoopFree code
  | .follow child => Locked child
  | .sequence one two | .conditional _ one two => Locked one ∧ Locked two
  | .iteration .. => False

private theorem statement_closed {file} {p : Ordinary.OriginalBody file} {scope before node}
    (locked : scope.catalog.role = .protectedAction)
    (read : sourceStatement p scope before = some node) : Closed node := by
  dsimp only [sourceStatement] at read
  cases selected : select scope before with
  | invalid => simp only [selected, reduceCtorEq] at read
  | basic =>
    simp only [selected] at read
    obtain ⟨code, original, same⟩ := Option.map_eq_some_iff.mp read
    cases same
    exact basic_loop_free original
  | loop => exact False.elim ((selected_loop_ordinary selected) locked)
  | conditional =>
    simp only [selected] at read
    obtain ⟨result, _, next⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨finished, _, exit⟩ := Option.bind_eq_some_iff.mp next
    split at exit
    · contradiction
    · cases Option.some.inj exit
      exact locked

private theorem source_closed {file} {p : Ordinary.OriginalBody file} {site node}
    (locked : Locked site) (read : sourceStep p site = some node) : Closed node := by
  cases site with
  | range scope before endAt =>
    change sourceRange p scope before endAt = some node at read
    dsimp only [sourceRange] at read
    split at read
    · cases Option.some.inj read
      trivial
    · split at read
      · cases Option.some.inj read
        exact ⟨locked, locked⟩
      · contradiction
  | statement => exact statement_closed locked read
  | arms scope state =>
    change sourceArms p scope state = some node at read
    dsimp only [sourceArms] at read
    obtain ⟨item, _, next⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨guard, _, exit⟩ := Option.bind_eq_some_iff.mp next
    cases finished : exitArm scope item with
    | failed => simp only [finished, reduceCtorEq] at exit
    | finished last =>
      simp only [finished] at exit
      cases Option.some.inj exit
      exact ⟨locked, locked⟩
    | continued next =>
      simp only [finished] at exit
      cases Option.some.inj exit
      exact ⟨locked, locked⟩
  | alternative scope state =>
    change sourceAlternative p scope state = some node at read
    dsimp only [sourceAlternative] at read
    split at read
    · cases Option.some.inj read
      trivial
    · cases Option.some.inj read
      exact locked

private theorem read_closed {node : Node SourceSite} (closed : Closed node)
    {read : SourceSite → Option Block}
    (child : ∀ site code, Locked site → read site = some code → LoopFree code)
    {code : Block} (parsed : node.read read = some code) : LoopFree code := by
  cases node with
  | leaf value => cases Option.some.inj parsed; exact closed
  | follow site => exact child site code closed parsed
  | sequence one two =>
    obtain ⟨first, head, rest⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨last, tail, same⟩ := Option.map_eq_some_iff.mp rest
    cases same
    exact (child one first closed.1 head).append (child two last closed.2 tail)
  | conditional guard yes no =>
    obtain ⟨left, first, rest⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨right, second, same⟩ := Option.map_eq_some_iff.mp rest
    cases same
    exact ⟨child yes left closed.1 first, child no right closed.2 second, True.intro⟩
  | iteration => exact False.elim closed

private theorem original_read_loop_free {file} (p : Ordinary.OriginalBody file) (fuel : Nat)
    (site : SourceSite) (code : Block) (locked : Locked site)
    (read : SourceTree.read (sourceStep p) fuel site = some code) : LoopFree code := by
  induction fuel generalizing site code with
  | zero => contradiction
  | succ fuel ih =>
    obtain ⟨node, selected, parsed⟩ := Option.bind_eq_some_iff.mp read
    exact read_closed (source_closed locked selected) ih parsed

/-- Every branch of the original finite source traversal remains in the
action catalogue. The loop guard therefore excludes iterations throughout
the resulting executable block, without a syntactic assumption on that block. -/
theorem source_loop_free {file} {p : Ordinary.OriginalBody file} {scope before after code}
    (locked : scope.catalog.role = .protectedAction)
    (source : SourceTrace p scope before after code) : LoopFree code := by
  obtain ⟨fuel, read⟩ := source
  exact original_read_loop_free p fuel (.range scope before after.scan.position) code locked read

end Silver.Packages.ProtectedObjects.ActionControl
