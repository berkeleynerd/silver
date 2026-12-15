module

public import Silver.ProtectedAliNativeChecks

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
open Driver (Job)
open Packages.ProtectedObjects.Locking

open Why (Word)
open Tag (word)

set_option maxRecDepth 4096

/-! Statements of Consume_Word and End_Line. A command returns the next
parser, or none for a cleared Good bit. All assignments following a clear
on these paths are dead with respect to a successful return. The native
statement order is retained, including the prior tests on array cells. -/

structure Input where
  unit : Job
  main : Bool
  item : Word

abbrev Expr (α : Type) := Fragment (Input → Parser → α)
abbrev Test := Expr Bool
abbrev Command := Expr (Option Parser)

def nl (indent : Nat) : Bytes := '\n' :: List.replicate indent ' '

def seqAt (a : Command) (gap : Bytes) (b : Command) : Command :=
  ⟨a.source +++ gap +++ b.source, fun e p => (a.run e p).bind (b.run e)⟩

def seqLine (a : Command) (indent : Nat) (b : Command) := seqAt a (nl indent) b

def skip : Command := ⟨[], fun _ p => some p⟩

def put {α} (place : Bytes) (set : Parser → α → Parser) (value : Expr α) : Command :=
  ⟨place +++ driver_chars% " := " +++ value.source +++ [';'], fun e p => some (set p (value.run e p))⟩

def update (place : Bytes) (set : Parser → Parser) : Command :=
  put place (fun p _ => set p) (α := Bool) ⟨driver_chars% "True", fun _ _ => true⟩

def check (g : Test) : Command :=
  ⟨driver_chars% "State.Good := " +++ g.source +++ [';'], fun e p => if g.run e p then some p else none⟩

def requireAlso (g : Test) : Command :=
  check (g.wrap (driver_chars% "State.Good and then ") [])

def reject := check ⟨driver_chars% "False", fun _ _ => false⟩

def arm (intro : Bytes) (g : Test) (gap : Bytes) (yes : Command) (tail : Command) : Command :=
  ⟨intro +++ g.source +++ driver_chars% " then" +++ gap +++ yes.source +++ tail.source,
   fun e p => if g.run e p then yes.run e p else tail.run e p⟩

def branch (n : Nat) (g : Test) (yes tail : Command) :=
  (arm (driver_chars% "if ") g (nl (n+3)) yes tail).wrap [] (nl n +++ driver_chars% "end if;")

def elsif (n : Nat) (g : Test) (yes tail : Command) :=
  arm (nl n +++ driver_chars% "elsif ") g (nl (n+3)) yes tail

def els (n : Nat) (body : Command) :=
  body.wrap (nl n +++ driver_chars% "else" +++ nl (n+3)) []

def shortIf (n : Nat) (g : Test) (yes tail : Command) :=
  (arm (driver_chars% "if ") g [' '] yes tail).wrap [] (nl n +++ driver_chars% "end if;")

def shortElsif (n : Nat) (g : Test) (yes tail : Command) :=
  arm (nl n +++ driver_chars% "elsif ") g [' '] yes tail

def shortElse (n : Nat) (body : Command) :=
  body.wrap (nl n +++ driver_chars% "else ") []

def both (a b : Test) : Test :=
  ⟨a.source +++ driver_chars% " and then " +++ b.source, fun e p => a.run e p && b.run e p⟩

def kindName (k : Kind) : Bytes :=
  match k with
    | .other => driver_chars% "Other"
    | .unitRow => driver_chars% "Unit_Row"
    | .dependency => driver_chars% "Dependency"
    | .version => driver_chars% "Version_Row"
    | .gg => driver_chars% "GG_Row"
    | .direct => driver_chars% "Direct"
    | .locking => driver_chars% "Locking"
    | .instance => driver_chars% "Instance"
    | .marker => driver_chars% "End_Marker"

def isKind (k : Kind) : Test :=
  ⟨driver_chars% "State.Kind = " +++ kindName k, fun _ p => decide (p.kind = k)⟩

def fieldIs (n : Nat) : Test :=
  ⟨driver_chars% "State.Field = " +++ [Char.ofNat ('0'.toNat + n)], fun _ p => decide (p.field = n)⟩

theorem field_numerals (n : Nat) (used : n ∈ [1, 2, 3, 4, 5]) :
    digit (Char.ofNat ('0'.toNat + n)) = n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl <;> rfl

def setKind (k : Kind) : Command :=
  put (driver_chars% "State.Kind") (fun p v => {p with kind := v})
    ⟨kindName k, fun _ _ => k⟩

def has (value : Expr Bytes) : Test :=
  ⟨driver_chars% "Matches (Item, " +++ value.source +++ [')'], fun e p => matchBytes e.item (value.run e p)⟩

def tag (t : Tag) : Test := has ⟨quote (word t), fun _ _ => word t⟩

def object : Test := has ⟨driver_chars% "Object_Name", fun e _ => objectName e.unit⟩

def first : Command :=
  shortIf 9 ⟨driver_chars% "State.Section = Finished", fun _ p => decide (p.data.phase = .finished)⟩ reject <|
  elsif 9 ⟨driver_chars% "State.Section = Graph", fun _ p => decide (p.data.phase = .graph)⟩
    (seqLine (check (tag .graph)) 12 (setKind .gg)) <|
  shortElsif 9 (tag .unitRow) (setKind .unitRow) <|
  shortElsif 9 (tag .dependency) (setKind .dependency) <|
  shortElsif 9 (tag .version) (setKind .version) <|
  shortElsif 9 (tag .graph) reject (shortElse 9 (setKind .other))

def gg : Command :=
  shortIf 12 (tag .direct) (setKind .direct) <|
  shortElsif 12 (tag .locking) (setKind .locking) <|
  shortElsif 12 (tag .singleton) (setKind .instance) <|
  shortElsif 12 (tag .finish) (setKind .marker) (shortElse 12 (setKind .other))

def singleton : Command :=
  shortIf 12 (fieldIs 3)
    (check (both ⟨driver_chars% "not State.Has_Instance", fun _ p => !p.data.hasInstance⟩ object)) <|
  shortElsif 12 (fieldIs 4)
    (seqAt (check (tag .defaultPriority)) [' ']
      (update (driver_chars% "State.Has_Instance") (fun p => {p with data.hasInstance := true})))
    (shortElse 12 reject)

def specMark : Test :=
  has ⟨driver_chars% "Unit_Name & " +++ quote (word .specMark), fun e _ => unitName e.unit ++ word .specMark⟩

def specFile : Test :=
  has ⟨driver_chars% "Stem & " +++ quote (word .ads), fun e _ => stem e.unit ++ word .ads⟩

def unitNameField : Command :=
  let bodyMark := has ⟨driver_chars% "(if Main then " +++ quote mainName +++ driver_chars% " else Unit_Name) & " +++
    quote (word .bodyMark), fun e _ => (if e.main then mainName else unitName e.unit) ++ word .bodyMark⟩
  seqLine (put (driver_chars% "State.Is_Spec") (fun p b => {p with data.isSpec := b})
    (both ⟨driver_chars% "not Main", fun e _ => !e.main⟩ specMark)) 15 <|
  check ⟨driver_chars% "(State.Is_Spec and then not State.Unit_Spec)\n                 or else (not State.Unit_Body and then " +++
    bodyMark.source +++ [')'], fun e p => (p.data.isSpec && !p.data.header.specSeen) ||
      (!p.data.header.bodySeen && bodyMark.run e p)⟩

def unitFileField : Command :=
  let file : Expr Bytes := ⟨driver_chars% "(if Main then " +++ quote (word .mainFile) +++
    driver_chars% " elsif State.Is_Spec then Stem & " +++ quote (word .ads) +++
    driver_chars% " else Stem & " +++ quote (word .adb) +++ [')'],
    fun e p => if e.main then word .mainFile else if p.data.isSpec then stem e.unit ++ word .ads
      else stem e.unit ++ word .adb⟩
  let spec := update (driver_chars% "State.Unit_Spec") fun p => {p with data.header.specSeen := true}
  let body := update (driver_chars% "State.Unit_Body") fun p => {p with data.header.bodySeen := true}
  seqLine (check (has file)) 15 <|
    (arm (driver_chars% "if ") ⟨driver_chars% "State.Is_Spec", fun _ p => p.data.isSpec⟩ [' ']
      spec (body.wrap (driver_chars% " else ") [])).wrap [] (driver_chars% " end if;")

def unitRow : Command :=
  branch 12 (fieldIs 2) unitNameField (elsif 12 (fieldIs 3) unitFileField skip)

def hashField : Command :=
  let test : Test :=
    ⟨driver_chars% r###"not Item.Long and then Item.Last = 8
                    and then (for all I in 1 .. 8 => Item.Data (I) in '0' .. '9' | 'a' .. 'f' | 'A' .. 'F')"###,
     fun e _ => !e.item.long && decide (e.item.data.length = 8) && (chars e.item).all hexadecimal⟩
  seqLine (check test) 18
    ⟨driver_chars% "for I in 1 .. 8 loop State.Spec_Hash (I) := Item.Data (I); end loop;",
      fun e p => some {p with data.header.checksum := (chars e.item).take 8}⟩

def dependency : Command :=
  shortIf 12 (fieldIs 2)
    (put (driver_chars% "State.Selected_Dependency") (fun p b => {p with selected := b}) specFile) <|
  elsif 12 ⟨driver_chars% "State.Selected_Dependency", fun _ p => p.selected⟩
    (branch 15 (fieldIs 4) hashField <|
     elsif 15 (fieldIs 5)
       (seqLine (check (both ⟨driver_chars% "not State.Spec_Dependency", fun _ p => !p.data.header.dependency⟩
         specMark)) 18 (update (driver_chars% "State.Spec_Dependency")
           fun p => {p with data.header.dependency := true})) skip) skip

def releaseTest : Test :=
  let checks : VersionCheck → Test
    | .fits => ⟨driver_chars% "not Item.Long", fun e _ => !e.item.long⟩
    | .nonempty => ⟨driver_chars% " and then Item.Last >= Patch_First",
        fun e _ => VersionCheck.test (chars e.item) .nonempty⟩
    | .family => ⟨driver_chars% "\n                    and then Item.Data (Version_Prefix'Range) = Version_Prefix",
        fun e _ => VersionCheck.test (chars e.item) .family⟩
    | .canonical => ⟨driver_chars% "\n                    and then (Item.Last = Patch_First or else Item.Data (Patch_First) /= '0')",
        fun e _ => VersionCheck.test (chars e.item) .canonical⟩
    | .digits => ⟨driver_chars% "\n                    and then (for all I in Patch_First .. Item.Last => Item.Data (I) in '0' .. '9')",
        fun e _ => VersionCheck.test (chars e.item) .digits⟩
  ⟨versionChecks.flatMap fun v => (checks v).source, fun e p => versionChecks.all fun v => (checks v).run e p⟩

def version : Command :=
  let two := check (tag .spark)
  let three := check (tag .fsf)
  let four := seqLine (check releaseTest) 18 <|
    put (driver_chars% "State.Release") (fun p w => {p with data.header.release := w})
      ⟨driver_chars% "Item", fun e _ => chars e.item⟩
  ⟨driver_chars% "case State.Field is\n               when 2 => " +++ two.source +++
    driver_chars% "\n               when 3 => " +++ three.source +++ driver_chars% "\n               when 4 =>\n                  " +++
    four.source +++ driver_chars% "\n               when others => " +++ reject.source +++
    driver_chars% "\n            end case;",
   fun e p => match p.field with
     | 2 => two.run e p
     | 3 => three.run e p
     | 4 => four.run e p
     | _ => reject.run e p⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
