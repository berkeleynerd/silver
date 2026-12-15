module

public import Silver.StaticTaskReader
public import Silver.SourceDeclarations

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Native
open PackageBindings Reader ApplicationPackageNames
open SourceBridge (expectedTokens)

/-- A cursor expression of the suffix reader. Each operand is an Ada word
or punctuation literal, never a token inferred from a successful parse. -/
inductive Token
  | keyword (s : String)
  | mark (c : Char)

def Token.take (text : Source) (position : Nat) : Token → Nat
  | .keyword s => Reader.word text position s
  | .mark c => Reader.mark text position c

def Token.render (prior : List String) : Token → List String
  | .keyword s => ["word", "(", "text", ","] ++ prior ++ [",", "\"" ++ s ++ "\"", ")"]
  | .mark c => ["mark", "(", "text", ","] ++ prior ++ [",", "'" ++ String.singleton c ++ "'", ")"]

def scan (text : Source) (start : Nat) (steps : List Token) : Nat :=
  steps.foldl (Token.take text) start

def render (prior : String) (steps : List Token) : List String :=
  steps.foldl Token.render (expectedTokens prior)

/-- Each assignment to P has its own word sequence. In particular the
procedure call, loop and task have distinct final semicolons. -/
structure Loop where
  head : List Token
  entry : List Token
  selector : Token
  stop : List Token
  repeatEnd : List Token
  finish : List Token
  closing : Token

def loop : Loop :=
  ⟨[.keyword "task", .keyword "body"],
   [.keyword "is", .keyword "begin", .keyword "loop"],
   .mark '.', [.mark ';', .keyword "end"], [.keyword "loop", .mark ';'],
   [.keyword "end"], .mark ';'⟩

def Loop.eval (syntaxTree : Loop) (text : Source) (pos : Nat) (info : Metadata)
    (decl : NameSpan) : Option (Worker × Nat) :=
  let p := scan text pos syntaxTree.head
  let opened := identifier text p
  let p := scan text opened.after syntaxTree.entry
  let receiver := identifier text p
  let operation := identifier text (Token.take text receiver.after syntaxTree.selector)
  let p := scan text operation.after syntaxTree.stop
  let p := scan text p syntaxTree.repeatEnd
  let closed := identifier text (scan text p syntaxTree.finish)
  checkBody text info decl opened receiver operation closed
    (Token.take text closed.after syntaxTree.closing)

theorem loop_eval (text : Source) (start : Nat) (info : Metadata) (decl : NameSpan) :
    loop.eval text start info decl = readBody text start info decl := by
  simp only [Loop.eval, loop, scan, List.foldl_cons, List.foldl_nil, Token.take, readBody]

def Loop.render (t : Loop) : List String :=
  expectedTokens "Item.Declaration := Declared.Items (I).Declaration; P :=" ++
  Native.render "P" t.head ++
  expectedTokens "; Item.Completion := Identifier (Text, P); if not Packages.Same_Name (Text, Item.Completion, Item.Declaration) then return Empty; end if; P :=" ++
  Native.render "Item.Completion.After" t.entry ++
  expectedTokens "; Item.Object_Name := Identifier (Text, P); if not Packages.Same_Name (Text, Item.Object_Name, Info.Protected_Object) then return Empty; end if; Item.Operation_Name := Identifier (Text," ++
  Native.render "Item.Object_Name.After" [t.selector] ++
  expectedTokens "); Item.Target := Resolve (Text, Item.Operation_Name, Info); if Item.Target = 0 then return Empty; end if; P :=" ++
  Native.render "Item.Operation_Name.After" t.stop ++
  expectedTokens "; P :=" ++ Native.render "P" t.repeatEnd ++
  expectedTokens "; Item.Closing := Identifier (Text," ++ Native.render "P" t.finish ++
  expectedTokens "); if not Packages.Same_Name (Text, Item.Closing, Item.Declaration) then return Empty; end if; Result.Items (I) := Item; P :=" ++
  Native.render "Item.Closing.After" [t.closing] ++ [";"]

/-- The for loop traverses exactly the active declaration prefix. Inactive
array slots cannot create a worker. A failed row discards every prior row. -/
def Loop.run (t : Loop) (text : Source) (info : Metadata) :
    List NameSpan → Nat → Option (List Worker)
  | [], p => if footer text p ⟨info.nameFirst, info.nameAfter⟩ then some [] else none
  | d :: rest, p => do
    let (w, after) ← t.eval text p info d
    return w :: (← t.run text info rest after)

theorem run_eq (text : Source) (info : Metadata) (ds : List NameSpan) (pos : Nat) :
    loop.run text info ds pos = bodies text info ds pos := by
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
