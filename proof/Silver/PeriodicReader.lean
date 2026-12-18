module

public import Silver.ApplicationPackageNames
public import Silver.ScalarLiteral

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Reader
open PackageBindings ApplicationPackageNames

/-- Periodic_Sites retains the source positions used by the producer,
including the dots of the selected constructors. Zero is the ordinary loop. -/
structure Timing where
  periodMS : Nat := 0
  milliseconds : Nat := 0
  marginMinus : Nat := 0
  seconds : Nat := 0
  periodMinus : Nat := 0
  addition : Nat := 0
  deriving DecidableEq, Repr

def next (text : Source) (pos : Nat) : Nat :=
  if pos ≤ text.length + 1 then Compose.skipAt text pos else 0

def identifier (text : Source) (pos : Nat) : NameSpan :=
  let first := next text pos
  let after := Compose.nameAfter text first
  if after = 0 then {} else ⟨first, after⟩

def word (text : Source) (pos : Nat) (expected : String) : Nat :=
  let name := identifier text pos
  if name.first ≠ 0 ∧ Named.nameIs text name.first name.after
    (expected.toList.map Char.toNat) then name.after else 0

def mark (text : Source) (pos : Nat) (expected : Char) : Nat :=
  let p := next text pos
  if 1 ≤ p ∧ p ≤ text.length ∧ text[p-1]? = some expected.toNat then p + 1 else 0

def realTime (text : Source) (p : Nat) : Nat :=
  word text (mark text (word text p "ada") '.') "real_time"

def withClock (text : Source) (start : Nat) : Nat :=
  mark text (realTime text (word text start "with")) ';'

/-- If this exact clause is absent, the package header must start at
the original physical cursor. A malformed clause cannot be skipped. -/
def taskContext (text : Source) (start : Nat) : Nat :=
  let after := withClock text start
  if start + 1 ≤ after ∧ after ≤ text.length + 1 then after else start

def selected (sources : ApplicationUnits.Bundle) : Bool :=
  let start := (sources.units .packageBody).first
  taskContext (sources.prefix .packageBody) start != start

def pair (text : Source) (position : Nat) (lead : Char) : Nat :=
  let p := next text position
  if 1 ≤ p ∧ p < text.length ∧ text[p-1]? = some lead.toNat ∧ text[p]? = some 61 then p + 2 else 0

def unhidden (text : Source) (name : NameSpan) : Bool :=
  validName (metadataText text) name &&
    !Named.nameIs text name.first name.after ("ada".toList.map Char.toNat) &&
    !Named.nameIs text name.first name.after ("period".toList.map Char.toNat) &&
    !Named.nameIs text name.first name.after ("next".toList.map Char.toNat)

/-- Test for the second entry on the original body prefix, which also
contains the specification. A live keyword must leave room for its name. -/
def restricted (text : Source) (info : Metadata) (ds : List NameSpan) : Bool :=
  let after := word text (info.routineAt 2).specFirst "entry"
  ds.length != info.protectedRoutineCount ||
    (ds.length == 2 && !decide (1 ≤ after ∧ after ≤ text.length)) ||
    !unhidden text ⟨info.nameFirst, info.nameAfter⟩ || !unhidden text info.protectedObject ||
    ds.any fun d => !unhidden text d

def usesTime (periodic : Bool) (text : Source) (position : Nat) : Bool :=
  periodic && word text (word text position "is") "use" != 0

def decimal (text : Source) (pos : Nat) : ScalarLiteral.Result :=
  let first := next text pos
  if ¬ (1 ≤ first ∧ first ≤ text.length ∧ 49 ≤ Cursor.byteAt text first ∧
        Cursor.byteAt text first ≤ 57) then ScalarLiteral.invalid else
  let n := ScalarLiteral.read text first
  if n.after = 0 ∨ first + 10 < n.after ∨ ¬ (1 ≤ n.value ∧ n.value ≤ 2147483647) ∨
      (List.range' first (n.after - first)).any (fun i => decide (¬ Guarded.digit (Cursor.byteAt text i)))
  then ScalarLiteral.invalid else n

structure Head where
  after : Nat := 0
  timing : Timing := {}
  deriving DecidableEq, Repr

end Silver.Packages.ProtectedObjects.StaticTasks.Reader

namespace Silver.Packages.ProtectedObjects.StaticTasks.Native

/-- Each operand denotes one nested lexical call, including the distinct
trivia reads that capture the producer's exact source positions. -/
inductive Token
  | keyword (s : String)
  | mark (c : Char)
  | pair (lead : Char)
  | realTime
  | next

def Token.take (text : Source) (position : Nat) : Token → Nat
  | .keyword s => Reader.word text position s
  | .mark c => Reader.mark text position c
  | .pair c => Reader.pair text position c
  | .realTime => Reader.realTime text position
  | .next => Reader.next text position

def scan (text : Source) (start : Nat) (steps : List Token) : Nat :=
  steps.foldl (Token.take text) start

/-- Lists group the actual assignments to P. Each field ends at a saved
site, a numeric read, or the receiver of the protected call. -/
structure Plan where
  ordinary : List Token
  period : List (List Token)
  milliseconds : List Token
  interval : List Token
  periodArgument : List Token
  threshold : List (List Token)
  marginMinus : List Token
  seconds : List Token
  reserve : List Token
  reserveArgument : List Token
  margin : Nat
  periodMinus : List Token
  subtraction : List (List Token)
  addition : List Token
  update : List (List Token)
  waitEnd : List Token

def plan : Plan where
  ordinary := [.keyword "begin", .keyword "loop"]
  period := [[.keyword "use", .keyword "type", .realTime],
    [.mark '.', .keyword "time", .mark ';'],
    [.keyword "period", .mark ':', .keyword "constant"],
    [.realTime, .mark '.', .keyword "time_span", .pair ':']]
  milliseconds := [.realTime, .next]
  interval := [.mark '.', .keyword "milliseconds"]
  periodArgument := [.mark '(']
  threshold := [[.mark ')', .mark ';'], [.keyword "next", .mark ':', .realTime],
    [.mark '.', .keyword "time", .pair ':'], [.realTime, .mark '.', .keyword "clock", .mark ';'],
    [.keyword "begin", .keyword "loop"], [.keyword "if", .keyword "next", .pair '<'],
    [.realTime, .mark '.', .keyword "time_last"]]
  marginMinus := [.next]
  seconds := [.mark '-', .realTime, .next]
  reserve := [.mark '.', .keyword "seconds"]
  reserveArgument := [.mark '(']
  margin := 15811200
  periodMinus := [.mark ')', .next]
  subtraction := [[.mark '-', .keyword "period"], [.keyword "then", .keyword "next", .pair ':']]
  addition := [.keyword "next", .next]
  update := [[.mark '+', .keyword "period", .mark ';'], [.keyword "delay", .keyword "until"]]
  waitEnd := [.keyword "next", .mark ';']

end Silver.Packages.ProtectedObjects.StaticTasks.Native

namespace Silver.Packages.ProtectedObjects.StaticTasks.Reader
open Native

/-- The original declarations and the nested guard have just two literal
inputs. Keep both to relate their values and spellings to the source. -/
structure Capture where
  timing : Timing
  periodStart : Nat
  period : ScalarLiteral.Result
  reserveStart : Nat
  reserve : ScalarLiteral.Result
  after : Nat

def capture (t : Plan) (text : Source) (p : Nat) : Capture :=
  let ms := scan text p (t.period.flatten ++ t.milliseconds)
  let periodStart := scan text ms (t.interval ++ t.periodArgument)
  let period := decimal text periodStart
  let minus := scan text period.after (t.threshold.flatten ++ t.marginMinus)
  let seconds := scan text minus t.seconds
  let reserveStart := scan text seconds (t.reserve ++ t.reserveArgument)
  let reserve := decimal text reserveStart
  let sub := scan text reserve.after t.periodMinus
  let add := scan text sub (t.subtraction.flatten ++ t.addition)
  let after := scan text add (t.update.flatten ++ t.waitEnd)
  ⟨⟨period.value, ms, minus, seconds, sub, add⟩, periodStart, period, reserveStart, reserve, after⟩

def readPrefix (text : Source) (position : Nat) (periodic : Bool) : Head :=
  let p := word text position "is"
  if !periodic then {after := scan text p plan.ordinary} else
  let input := capture plan text p
  if input.reserve.value ≠ plan.margin then {} else ⟨input.after, input.timing⟩

end Silver.Packages.ProtectedObjects.StaticTasks.Reader
