module

public import Silver.StaticTaskAliTail
public import Silver.StaticTaskGraph
public meta import Silver.ProtectedToolLiterals

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Graph
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Ali (Bytes Line)
open Ali.Native (Fragment quote capture matchBytes)
open Driver (Job)

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

def forJob (unit : Job) (workers : List Reader.Worker) :=
  names (String.ofList ∘ Ali.spelling unit) unit.analysis.packageInfo workers

namespace Entries

def entryWord := "entry"

/-- The same lexical primitives and case-insensitive spelling test used by
the package reader, on the packed original text and the second introducer. -/
def usesEntry : Fragment (PackageBindings.Text → PackageBindings.Metadata → Bool) :=
  ⟨driver_chars% r###"   function Uses_Entry (Source : String; Info : Packages.Metadata) return Boolean
     with Global => null
   is
      use Silver_Output_Lexical;
      Position : constant Literal_Position := Info.Routines (2).Spec_First;
      First, After : Cursor;
      Found : Boolean;
   begin
      if Info.Protected_Routine_Count /= 2 or else Source'First /= 1
        or else Source'Length not in 1 .. Packages.Max_Source_Length
        or else Position not in 1 .. Source'Last + 1
      then return False; end if;
      First := Position;
      Skip_Trivia (Source, First);
      After := First;
      Match_Identifier (Source, After, Found);
      return Found and then After > First and then Name_Is (Source, First, After, "### ++
    quote entryWord.toList ++ driver_chars% r###");
   end Uses_Entry;"###,
   fun source info =>
     let pos := (info.routineAt 2).specFirst
     let t := source.bytes
     if info.protectedRoutineCount = 2 ∧ source.first = 1 ∧
        0 < t.length ∧ t.length ≤ maxSourceLength ∧ 0 < pos ∧ pos ≤ t.length + 1 then
       let first := Cursor.triviaPosition t pos
       let after := Named.identifierEnd t first
       decide (after ≠ 0 ∧ after > first) && Named.nameIs t first after (entryWord.toList.map Char.toNat)
     else false⟩

def declared (u : Job) : Bool :=
  let t := (text u.sources).bytes
  let info := u.analysis.packageInfo
  let pos := (info.routineAt 2).specFirst
  decide (info.protectedRoutineCount = 2 ∧ 0 < t.length ∧ t.length ≤ maxSourceLength ∧
    0 < pos ∧ pos ≤ t.length + 1 ∧ ApplicationPackageNames.packageWord t pos entryWord ≠ 0)

theorem uses_entry (u : Job) :
    usesEntry.run (text u.sources) u.analysis.packageInfo = declared u := by
  let info := u.analysis.packageInfo
  let pos := (info.routineAt 2).specFirst
  let t := (text u.sources).bytes
  apply Bool.eq_iff_iff.mpr
  simp only [usesEntry, declared, decide_eq_true_eq,
    show (text u.sources).first = 1 by rfl, true_and]
  by_cases h : info.protectedRoutineCount = 2 ∧ 0 < t.length ∧ t.length ≤ maxSourceLength ∧
      0 < pos ∧ pos ≤ t.length + 1
  · rw [ite_eq_left h]
    have first := (Cursor.triviaPosition_bounds t pos h.2.2.2.1 h.2.2.2.2).1
    have present := Nat.ne_of_gt (Nat.lt_of_lt_of_le h.2.2.2.1 first)
    have start := Nat.ne_of_gt h.2.2.2.1
    have lexical : ApplicationPackageNames.packageWord t pos entryWord ≠ 0 ↔
        ((Named.identifierEnd t (Cursor.triviaPosition t pos) ≠ 0 ∧
           Named.identifierEnd t (Cursor.triviaPosition t pos) > Cursor.triviaPosition t pos) ∧
          Named.nameIs t (Cursor.triviaPosition t pos) (Named.identifierEnd t (Cursor.triviaPosition t pos))
            (entryWord.toList.map Char.toNat) = true) := by
      simp only [ApplicationPackageNames.packageWord, Compose.skipAt, Compose.nameAfter,
        start, present, ↓reduceIte]
      split
      · rename_i matched
        exact ⟨fun h1 => ⟨⟨h1, matched.2.1⟩, matched.2.2⟩, fun h1 => h1.1.1⟩
      · rename_i rejected
        exact ⟨fun h1 => False.elim (h1 rfl), fun h1 => False.elim (rejected ⟨present, h1.1.2, h1.2⟩)⟩
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun pass => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, lexical.mpr pass⟩,
      fun passed => lexical.mp passed.2.2.2.2.2⟩
  · rw [ite_eq_right h]
    exact ⟨by intro bad; contradiction, fun actual => False.elim (h ⟨actual.1, actual.2.1, actual.2.2.1,
      actual.2.2.2.1, actual.2.2.2.2.1⟩)⟩

inductive Item | queue | root | procedure | entry | first | second
  deriving DecidableEq

def slots : List Item := [.queue, .root, .procedure, .entry, .first, .second]

theorem member (k : Item) : k ∈ slots := by cases k <;> decide

structure Env where
  main : Bool
  has : Bool
  ns : Names

def context (u : Job) (ws : List Reader.Worker) (m : Bool) : Env :=
  ⟨m, declared u, forJob u ws⟩

def required : Fragment (Env → Item → Bool) :=
  ⟨driver_chars% "Has_Entry and then (not Main or else Item = Unit_Globals)",
   fun e k => e.has && (!e.main || k == .root)⟩

def queueTag := "EK_MAX_QUEUE_LENGTH".toList
def globalsTag := "EK_GLOBALS".toList
def localTag := "local".toList
def flag := "FALSE".toList
def procedureKind := "E_PROCEDURE".toList
def entryKind := "E_ENTRY".toList
def packageKind := "E_PACKAGE".toList
def taskKind := "E_TASK_TYPE".toList

inductive Expected
  | queue (entry : Bytes)
  | globals (owner entity : Bytes) (target : Option Bytes)

def worker (e : Env) (i : Nat) : Expected :=
  .globals (e.ns.worker i ++ taskSuffix).toList taskKind
    (if e.ns.target i = 2 then some e.ns.entryName.toList else none)

def expect (e : Env) : Item → Expected
  | .queue => .queue e.ns.entryName.toList
  | .root => .globals (if e.main then Ali.mainName else e.ns.libraryName.toList)
      (if e.main then procedureKind else packageKind) none
  | .procedure => .globals (e.ns.action 1).toList procedureKind none
  | .entry => .globals (e.ns.action 2).toList entryKind none
  | .first => worker e 1
  | .second => worker e 2

def Expected.head : Expected → Line
  | .queue name => [graphTag.toList, queueTag, name, zero]
  | .globals owner entity _ => [graphTag.toList, globalsTag, owner, localTag, flag, entity]

def Shape : Expected → Line → Prop
  | .queue name, row => row = (Expected.queue name).head
  | .globals owner entity target, row =>
    ∃ ws, row = (Expected.globals owner entity target).head ++ ws ∧ EndsWith target ws

theorem shape_head {value row} (printed : Shape value row) : row.take 6 = value.head := by
  cases value with
  | queue name => rw [printed]; rfl
  | globals owner entity target =>
    obtain ⟨ws, rfl, _⟩ := printed
    rfl

def Fits : Expected → Prop
  | .queue name => name.length ≤ Ali.maxWord
  | .globals owner entity target =>
    owner.length ≤ Ali.maxWord ∧ entity.length ≤ Ali.maxWord ∧ room target

def field (w value : Bytes) := matchBytes (capture w) value

/-- Saturated count 4 is exact. Six or more words enter the globals
branch, whose tail is the very same fold advanced by the delimiter. -/
def testTail : Expected → Line → Tail → Bool
  | .queue name, [tag, kind, owner, count], _ =>
    field tag graphTag.toList && field kind queueTag && field owner name && field count zero
  | .globals name entity target, tag :: kind :: owner :: visibility :: f :: _ :: _, tail =>
    field tag graphTag.toList && field kind globalsTag && field owner name &&
      field visibility localTag && field f flag && done entity target tail
  | _, _, _ => false

def test (value : Expected) (row : Line) := testTail value row (progress row)

private theorem checked (w name : Bytes) :
    field w name = true ↔ w = name ∧ name.length ≤ Ali.maxWord := by
  rw [field, Ali.Native.match_capture, Ali.matchesWord, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.2, h.2 ▸ h.1⟩, fun h => ⟨h.1.symm ▸ h.2, h.1⟩⟩

theorem test_exact (value : Expected) (row : Line) :
    test value row = true ↔ Shape value row ∧ Fits value := by
  cases value with
  | queue name =>
    match row with
    | [tag, kind, owner, count] =>
      simp only [test, testTail, Shape, Expected.head, Fits, Bool.and_eq_true, checked,
        show graphTag.toList.length ≤ Ali.maxWord by decide, show queueTag.length ≤ Ali.maxWord by decide,
        show zero.length ≤ Ali.maxWord by decide, List.cons.injEq, and_true]
      exact ⟨fun h => ⟨⟨h.1.1.1, h.1.1.2, h.1.2.1, h.2⟩, h.1.2.2⟩,
        fun h => ⟨⟨⟨h.1.1, h.1.2.1⟩, h.1.2.2.1, h.2⟩, h.1.2.2.2⟩⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp [test, testTail, Shape, Expected.head]
  | globals name entity target =>
    match row with
    | tag :: kind :: owner :: visibility :: f :: k :: ws =>
      simp only [test, testTail, Shape, Expected.head, Fits, Bool.and_eq_true, checked,
        progress, List.drop_succ_cons, List.drop_zero,
        show graphTag.toList.length ≤ Ali.maxWord by decide,
        show globalsTag.length ≤ Ali.maxWord by decide, show localTag.length ≤ Ali.maxWord by decide,
        show flag.length ≤ Ali.maxWord by decide, tail_exact, List.cons_append, List.nil_append,
        List.cons.injEq, and_true]
      constructor
      · rintro ⟨⟨⟨⟨⟨a,b⟩, c, width⟩, d⟩, g⟩, ⟨size, same⟩, small, ends⟩
        exact ⟨⟨ws, ⟨a,b,c,d,g,same,rfl⟩, ends⟩, width, same ▸ size, small⟩
      · rintro ⟨⟨_, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, ends⟩, width, size, small⟩
        exact ⟨⟨⟨⟨⟨rfl,rfl⟩, rfl, width⟩, rfl⟩, rfl⟩, ⟨size, rfl⟩, small, ends⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] =>
      simp [test, testTail, Shape, Expected.head]

end Entries
end Silver.Packages.ProtectedObjects.StaticTasks.Graph
