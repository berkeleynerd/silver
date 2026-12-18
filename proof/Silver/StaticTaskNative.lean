module

public import Silver.StaticTaskReader
public import Silver.SourceDeclarations

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Native
open PackageBindings Reader ApplicationPackageNames
open SourceBridge (expectedTokens)

def Token.render (prior : List String) : Token → List String
  | .keyword s => ["word", "(", "text", ","] ++ prior ++ [",", "\"" ++ s ++ "\"", ")"]
  | .mark c => ["mark", "(", "text", ","] ++ prior ++ [","] ++
      (if c = '(' then expectedTokens "Character'Val (40)" else ["'" ++ String.singleton c ++ "'"]) ++ [")"]
  | .pair c => ["pair", "(", "text", ","] ++ prior ++ [",", "'" ++ String.singleton c ++ "'", ")"]
  | .realTime => ["real_time", "(", "text", ","] ++ prior ++ [")"]
  | .next => ["next", "(", "text", ","] ++ prior ++ [")"]

def render (prior : String) (steps : List Token) : List String :=
  steps.foldl Token.render (expectedTokens prior)

/-- A group of successive assignments to P. The first input can instead
be Number.After or a captured check site. -/
def assignments (text : Source) (first : Nat) (rows : List (List Token)) : Nat :=
  rows.foldl (scan text) first

def renderAssignments (first : String) : List (List Token) → List String
  | [] => []
  | row :: rows => ["p", ":="] ++ render first row ++ [";"] ++ renderAssignments "P" rows

theorem assigned (text : Source) (first : Nat) (rows : List (List Token)) :
    assignments text first rows = scan text first rows.flatten := by
  induction rows generalizing first with
  | nil => rfl
  | cons row rows ih =>
    rw [List.flatten_cons, show assignments text first (row :: rows) =
        assignments text (scan text first row) rows from rfl, ih]
    simp only [scan, List.foldl_append]

def Plan.eval (t : Plan) (text : Source) (position : Nat) (periodic : Bool) : Head :=
  let p := word text position "is"
  if !periodic then {after := scan text p t.ordinary} else
  let p := assignments text p t.period
  let milliseconds := scan text p t.milliseconds
  let p := scan text milliseconds t.interval
  let number := decimal text (scan text p t.periodArgument)
  let periodMS := number.value
  let p := assignments text number.after t.threshold
  let minus := scan text p t.marginMinus
  let seconds := scan text minus t.seconds
  let p := scan text seconds t.reserve
  let number := decimal text (scan text p t.reserveArgument)
  if number.value ≠ t.margin then {} else
  let sub := scan text number.after t.periodMinus
  let p := assignments text sub t.subtraction
  let add := scan text p t.addition
  let p := assignments text add t.update
  ⟨scan text p t.waitEnd, ⟨periodMS, milliseconds, minus, seconds, sub, add⟩⟩

theorem plan_eq (text : Source) (position : Nat) (periodic : Bool) :
    plan.eval text position periodic = readPrefix text position periodic := by
  simp only [Plan.eval, assigned, readPrefix, capture, scan, List.foldl_append]

def Plan.render (t : Plan) : List String :=
  expectedTokens "Result : Worker_Prefix; P : Literal_Position := Word (Text, Position, \"is\");" ++
  expectedTokens "Number : Silver_Scalar_Literals.Literal_Result; begin if not Periodic then Result.After :=" ++
  Native.render "P" t.ordinary ++ expectedTokens "; return Result; end if;" ++
  renderAssignments "P" t.period ++
  expectedTokens "Result.Timing.Milliseconds :=" ++ Native.render "P" t.milliseconds ++
  [";", "p", ":="] ++ Native.render "Result.Timing.Milliseconds" t.interval ++
  expectedTokens "; Number := Decimal (Text," ++ Native.render "P" t.periodArgument ++
  expectedTokens "); Result.Timing.Period_MS := Natural (Number.Value);" ++
  renderAssignments "Number.After" t.threshold ++
  expectedTokens "Result.Timing.Margin_Minus :=" ++ Native.render "P" t.marginMinus ++
  expectedTokens "; Result.Timing.Seconds :=" ++ Native.render "Result.Timing.Margin_Minus" t.seconds ++
  [";", "p", ":="] ++ Native.render "Result.Timing.Seconds" t.reserve ++
  expectedTokens "; Number := Decimal (Text," ++ Native.render "P" t.reserveArgument ++
  expectedTokens "); if Number.Value /=" ++
  [if t.margin = 15811200 then "15_811_200" else toString t.margin] ++
  expectedTokens "then return (others => <>); end if; Result.Timing.Period_Minus :=" ++
  Native.render "Number.After" t.periodMinus ++ [";"] ++
  renderAssignments "Result.Timing.Period_Minus" t.subtraction ++
  expectedTokens "Result.Timing.Addition :=" ++ Native.render "P" t.addition ++ [";"] ++
  renderAssignments "Result.Timing.Addition" t.update ++
  expectedTokens "Result.After :=" ++ Native.render "P" t.waitEnd ++ expectedTokens "; return Result; end Read_Prefix;"

/-- Each assignment to P has its own word sequence. In particular the
procedure call, loop and task have distinct final semicolons. -/
structure Loop where
  head : List Token
  probe : List Token
  closeGuard : List Token
  selector : Token
  stop : List Token
  repeatEnd : List Token
  finish : List Token
  closing : Token

def loop : Loop :=
  ⟨[.keyword "task", .keyword "body"], [.keyword "is", .keyword "use"],
   [.keyword "if", .mark ';', .keyword "end"],
   .mark '.', [.mark ';', .keyword "end"], [.keyword "loop", .mark ';'],
   [.keyword "end"], .mark ';'⟩

def Loop.eval (syntaxTree : Loop) (periodic : Bool) (text : Source) (pos : Nat) (info : Metadata)
    (decl : NameSpan) : Option (Worker × Nat) :=
  let p := scan text pos syntaxTree.head
  let opened := identifier text p
  let timed := periodic && scan text opened.after syntaxTree.probe != 0
  let head := plan.eval text opened.after timed
  let receiver := identifier text head.after
  let operation := identifier text (Token.take text receiver.after syntaxTree.selector)
  let p := scan text operation.after syntaxTree.stop
  let p := if timed then scan text p syntaxTree.closeGuard else p
  let p := scan text p syntaxTree.repeatEnd
  let closed := identifier text (scan text p syntaxTree.finish)
  checkBody text info decl opened receiver operation closed periodic timed head.timing
    (Token.take text closed.after syntaxTree.closing)

theorem loop_eval (periodic : Bool) (text : Source) (start : Nat) (info : Metadata) (decl : NameSpan) :
    loop.eval periodic text start info decl = readBody periodic text start info decl := by
  simp only [Loop.eval, loop, plan_eq, scan, List.foldl_cons, List.foldl_nil, Token.take, readBody, usesTime]
  rfl

def Loop.render (t : Loop) : List String :=
  expectedTokens "Item.Declaration := Declared.Items (I).Declaration; P :=" ++
  Native.render "P" t.head ++
  expectedTokens "; Item.Completion := Identifier (Text, P); if not Packages.Same_Name (Text, Item.Completion, Item.Declaration) then return Empty; end if;" ++
  expectedTokens "Timed := Periodic and then" ++ Native.render "Item.Completion.After" t.probe ++
  expectedTokens "/= 0; Head := Read_Prefix (Text, Item.Completion.After, Timed); Item.Timing := Head.Timing;" ++
  expectedTokens "Item.Object_Name := Identifier (Text, Head.After); if not Packages.Same_Name (Text, Item.Object_Name, Info.Protected_Object) then return Empty; end if; Item.Operation_Name := Identifier (Text," ++
  Native.render "Item.Object_Name.After" [t.selector] ++
  expectedTokens "); Item.Target := Resolve (Text, Item.Operation_Name, Info); if Item.Target = 0" ++
  expectedTokens "or else Timed /= (Periodic and then Item.Target = 1) then return Empty; end if; P :=" ++
  Native.render "Item.Operation_Name.After" t.stop ++
  expectedTokens "; if Timed then P :=" ++ Native.render "P" t.closeGuard ++
  expectedTokens "; end if; P :=" ++ Native.render "P" t.repeatEnd ++
  expectedTokens "; Item.Closing := Identifier (Text," ++ Native.render "P" t.finish ++
  expectedTokens "); if not Packages.Same_Name (Text, Item.Closing, Item.Declaration) then return Empty; end if; Result.Items (I) := Item; P :=" ++
  Native.render "Item.Closing.After" [t.closing] ++ [";"]

/-- The for loop traverses exactly the active declaration prefix. Inactive
array slots cannot create a worker. A failed row discards every prior row. -/
def Loop.run (t : Loop) (periodic : Bool) (text : Source) (info : Metadata) :
    List NameSpan → Nat → Option (List Worker)
  | [], p => if footer text p ⟨info.nameFirst, info.nameAfter⟩ then some [] else none
  | d :: rest, p => do
    let (w, after) ← t.eval periodic text p info d
    return w :: (← t.run periodic text info rest after)

theorem run_eq (periodic : Bool) (text : Source) (info : Metadata) (ds : List NameSpan) (pos : Nat) :
    loop.run periodic text info ds pos = bodies periodic text info ds pos := by
  induction ds generalizing pos with
  | nil => rfl
  | cons d ds ih =>
    simp only [Loop.run, loop_eval, bodies, ih]

inductive Count
  | protectedOperations
  | allRoutines

def Count.eval (info : Metadata) : Count → Nat
  | .protectedOperations => info.protectedRoutineCount
  | .allRoutines => info.routines.length

def Count.render : Count → String
  | .protectedOperations => "protected_routine_count"
  | .allRoutines => "routine_count"

structure Lookup where
  upper : Count
  kind : RoutineKind
  arity : Nat

def lookup : Lookup := ⟨.protectedOperations, .procedure, 0⟩

def Lookup.render (t : Lookup) : List String :=
  expectedTokens "begin for I in 1 .. Info." ++ [t.upper.render] ++
  expectedTokens "loop if Packages.Same_Name (Text, Name, Info.Routines (I).Spec_Name) then return (if Info.Routines (I).Kind = Packages." ++
  [if t.kind = .procedure then "procedure_routine" else "function_routine"] ++
  expectedTokens "and then Info.Routines (I).Count =" ++ [toString t.arity] ++
  expectedTokens "then I else 0); end if; end loop; return 0; end Resolve;"

def Lookup.eval (t : Lookup) (text : Source) (name : NameSpan) (info : Metadata) : Nat :=
  match (List.range (Count.eval info t.upper)).find? fun i =>
      sameName (metadataText text) name (info.routineAt (i + 1)).specName with
  | none => 0
  | some i =>
    let r := info.routineAt (i + 1)
    if r.kind = t.kind ∧ r.count = t.arity then i + 1 else 0

theorem lookup_eval (text : Source) (name : NameSpan) (info : Metadata) :
    lookup.eval text name info = resolve text name info := rfl

theorem lookup_valid {text name info} (found : lookup.eval text name info ≠ 0) :
    let i := lookup.eval text name info
    1 ≤ i ∧ i ≤ info.protectedRoutineCount ∧ (info.routineAt i).kind = .procedure ∧
      (info.routineAt i).count = 0 ∧
      sameName (metadataText text) name (info.routineAt i).specName = true :=
  resolve_sound rfl found

end Silver.Packages.ProtectedObjects.StaticTasks.Native
