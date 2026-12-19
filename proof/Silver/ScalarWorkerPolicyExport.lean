module

public import Silver.ScalarWorkerPolicyWidths
public import Silver.ScalarWorkerPolicyIdentity

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Report.Graph
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Ali (Bytes Line)
open StaticTasks.Graph.Native (check canonical)
open StaticTasks.Graph (graphTag)

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

/-- Unit names, protected type operation names, ordinary function names
and task type names distinguish different external declarations. -/
def Different (n : Names) := ∀ a b : Entity, a.name n false = b.name n false → a = b

variable {n : Names} {main : Bool}

private theorem select (sized : Widths n) (unique : Different n)
    (e : Entity) (owner : main = true → e = .root) :
    selectedOwner n main (e.name n main).toList = some e := by
  let test := fun x : Entity =>
    (!main || x == .root) && check (e.name n main).toList (x.name n main).toList
  change entities.find? test = some e
  have good : test e = true := by
    refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
    · cases main
      · rfl
      · rw [owner rfl]; rfl
    · rw [check, Ali.Native.match_capture, Ali.matchesWord, decide_eq_true_eq, String.length_toList]
      exact ⟨sized.owner e main, rfl⟩
  cases found : entities.find? test with
  | none => exact False.elim ((List.find?_eq_none.mp found) e (by cases e <;> decide) good)
  | some x =>
    have passed := List.find?_some found
    obtain ⟨valid, matched⟩ := Bool.and_eq_true_iff.mp passed
    rw [check, Ali.Native.match_capture, Ali.matchesWord, decide_eq_true_eq] at matched
    have same : e.name n main = x.name n main := by
      simpa only [String.ofList_toList] using congrArg String.ofList matched.2
    cases main
    · exact congrArg some (unique e x same).symm
    · have root : x = .root := by simpa only [Bool.not_true, Bool.false_or, beq_iff_eq] using valid
      rw [root, owner rfl]

def ownerLine (n : Names) (main : Bool) (e : Entity) (stage : Stage) (xs : List String) :=
  graphTag.toList :: stage.tag.toList :: (e.name n main).toList :: xs.map String.toList

def sharedLine (k : Shared) (xs : List String) :=
  graphTag.toList :: k.tag.toList :: xs.map String.toList

/-- Each visibility record is opaque. All other GG rows give the
original external name and the producer's actual sequence of operands.
The physical row determines the tail, including every field after the
first five. There is no supplied parser state. -/
inductive Encoding (n : Names) (main : Bool) : Line → Event → Prop
  | scope (extra : Line) :
      Encoding n main (graphTag.toList :: "EK_FLOW_SCOPE".toList :: extra) .scope
  | marker (k : Shared) (xs : List String) :
      Encoding n main (sharedLine k xs) (.marker k xs)
  | owned (e : Entity) (stage : Stage) (xs : List String) :
      Encoding n main (ownerLine n main e stage xs)
        (.owned e stage xs (StaticTasks.Graph.Entries.progress (ownerLine n main e stage xs)))

theorem allowed_marker (k : Shared) :
    check k.tag.toList (Ali.Tag.word .finish) = false ∧
    check k.tag.toList "EK_FLOW_SCOPE".toList = false ∧
    shared.find? (fun item => check k.tag.toList item.tag.toList) = some k := by
  cases k <;> decide

theorem allowed_stage (stage : Stage) (active : stage ≠ .empty) :
    check stage.tag.toList (Ali.Tag.word .finish) = false ∧
    check stage.tag.toList "EK_FLOW_SCOPE".toList = false ∧
    shared.find? (fun item => check stage.tag.toList item.tag.toList) = none ∧
    stages.tail.find? (fun item => check stage.tag.toList item.tag.toList) = some stage := by
  cases stage <;> first | contradiction | decide

private theorem map_roundtrip (xs : List String) : (xs.map String.toList).map String.ofList = xs := by
  simp [List.map_map, Function.comp_def]

def Small (xs : List String) := ∀ x ∈ xs, x.length ≤ Ali.maxWord

private theorem small_args {xs : List String} (fits : Small xs) :
    (xs.map String.toList).all (fun w => decide (w.length ≤ Ali.maxWord)) = true := by
  simp only [List.all_eq_true, List.mem_map, decide_eq_true_eq]
  rintro field ⟨x, member, rfl⟩
  rw [String.length_toList]
  exact fits x member

theorem encoded_marker (k : Shared) (xs : List String) (size : 2 ≤ xs.length)
    (fits : Small xs) (tail : StaticTasks.Graph.Entries.Tail) :
    decode n main k.tag.toList (xs.map String.toList) tail = some (.marker k xs) := by
  obtain ⟨_, no, hit⟩ := allowed_marker k
  simp only [decode, no, Bool.false_eq_true, ↓reduceIte, List.length_map, decide_eq_true size,
    small_args fits, Bool.and_self, hit, map_roundtrip, Option.pure_def]

theorem encoded_owner (e : Entity) (stage : Stage) (xs : List String)
    (active : stage ≠ .empty) (size : 1 ≤ xs.length) (fits : Small xs)
    (sized : Widths n) (unique : Different n) (owner : main = true → e = .root)
    (tail : StaticTasks.Graph.Entries.Tail) :
    decode n main stage.tag.toList ((e.name n main).toList :: xs.map String.toList) tail =
      some (.owned e stage xs tail) := by
  obtain ⟨_, no, marker, hit⟩ := allowed_stage stage active
  have chosen := select sized unique e owner
  unfold selectedOwner at chosen
  simp only [decode, no, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_map,
    decide_eq_true (show 2 ≤ xs.length + 1 by omega), List.all_cons, String.length_toList,
    decide_eq_true (sized.owner e main), small_args fits, Bool.and_self, marker,
    List.head?_cons, Option.bind_eq_bind, Option.bind_some, chosen, hit, List.tail_cons,
    map_roundtrip, Option.pure_def]

end Silver.Packages.ProtectedObjects.ScalarWorkers.Report.Graph
