import Silver.Walk
import Silver.Dispatch

namespace Silver.Entry705
open Gaps Compose ScalarFunctions ScalarFunctions.Initializers
open MainWalk MainPhysical Walk705

/-- Inspect just the remaining declaration choices. No table, span or
    procedure signature is supplied by this premise. -/
def Remaining (t : Source) : Prop :=
  ∀ {m row checks}, Step (program t) (start t) m row checks →
    follows (program t) [.procedure, .object] m

attribute [local irreducible] singleHeader subtypeDeclarationAt fixedAfter MainWalk.Program.choose

set_option maxHeartbeats 1000000 in
theorem firstChoice {k tail rows} (h : Layout k tail rows) :
    let t := natBytes (bytes tail rows)
    fixedAfter t (start t).parser.position "begin" true = 0 ∧
    tag ((program t).choose (start t)) = some .subtype := by
  let t := natBytes (bytes tail rows)
  have endAt : singleHeader t false = cursor rows 12 := (header h).2.1
  change fixedAfter t (singleHeader t false) "begin" true = 0 ∧
    tag ((program t).choose (singleStart (singleHeader t false) 1)) = some .subtype
  rw [endAt]
  let c := singleStart (cursor rows 12) 1
  let p := program t
  have select : p.choose c = some (.typeDecl .subtype (subtypeDeclarationAt t (entered rows) false)) := by
    unfold MainWalk.Program.choose MainDispatch.read
    dsimp only
    exact (chooses h p.function p.procedure _ _).2
  refine ⟨(chooses h p.function p.procedure id (fun _ => none)).1, ?_⟩
  exact (congrArg tag select).trans rfl

theorem observed {k tail rows} (h : Layout k tail rows)
    (rest : Remaining (natBytes (bytes tail rows))) : Tags (natBytes (bytes tail rows)) := by
  rw [Tags, follows]
  exact ⟨(firstChoice h).1, (firstChoice h).2, rest⟩

theorem project {k tail rows} (h : Layout k tail rows)
    (accepted : (Single.physicalResults (natBytes (bytes tail rows))).accepts = true)
    (rest : Remaining (natBytes (bytes tail rows))) :
    let t := natBytes (bytes tail rows)
    ∃ p f effects, Defining.read (bytes tail rows) = some (Defining.entry p f) ∧
      (Single.physicalResults t).procedures = Installation.installedTable p f (value t rows) effects :=
  Walk705.table h (subtypeStep h) accepted (observed h rest)

def Contains (t : Source) (rows : Rows) (p f : ReportMatch.Span) : Prop :=
  ∃ effects, (Single.physicalResults t).procedures =
    Installation.installedTable p f (value t rows) effects

theorem exported {k tail rows} (h : Layout k tail rows)
    (accepted : (Single.physicalResults (natBytes (bytes tail rows))).accepts = true)
    (rest : Remaining (natBytes (bytes tail rows))) {p f}
    (source : Defining.read (bytes tail rows) = some (Defining.entry p f)) :
    Contains (natBytes (bytes tail rows)) rows p f := by
  obtain ⟨q, g, fx, read, result⟩ := project h accepted rest
  have eq := Option.some.inj (source.symm.trans read)
  have proc : p = q := congrArg Defining.Metadata.routine eq
  have formal : f = g := congrArg Defining.Metadata.parameter eq
  rw [proc, formal]
  exact ⟨fx, result⟩

/-- A separate admitted scan for each physical input. Preserve exactly
    the ownership, formal slice, mode and bytes in the public tables. -/
theorem publicTransport {k u left v right} (old : Layout k u left) (new : Layout k v right)
    (same : left.map Piece.raw = right.map Piece.raw)
    (a : (Single.physicalResults (natBytes (bytes u left))).accepts = true)
    (b : (Single.physicalResults (natBytes (bytes v right))).accepts = true)
    (pathA : Remaining (natBytes (bytes u left))) (pathB : Remaining (natBytes (bytes v right))) :
    ∃ p f p' f', Contains (natBytes (bytes u left)) left p f ∧
      Contains (natBytes (bytes v right)) right p' f' ∧
      Moved left right u v 22 p p' ∧ Moved left right u v 24 f f' := by
  obtain ⟨p, f, p', f', r, s, proc, formal⟩ := transport old same new.alphabet new.gaps
  exact ⟨p, f, p', f', exported old a pathA r, exported new b pathB s, proc, formal⟩

end Silver.Entry705
