module

public import Silver.ProtectedAliNativeSymbols

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
open Driver (Job)
open Packages.ProtectedObjects.Locking

open Why (Word)
open PackageBindings

/-! The native symbol type has five disjoint ranges plus Unknown. For
resolved symbols we keep the summand and the original ordinal, so that
subtracting a base in the Ada index is a projection. Unknown is none.
No order or density assumption about active declarations is needed. -/

def spellingCode : Fragment (Job → NameSpan → Bytes) :=
  let valid : Fragment (Job → NameSpan → Bool) :=
    ⟨driver_chars% "Packages.Valid_Name (Source, Name)", fun u span => validName (text u.sources) span⟩
  let value : Fragment (Job → NameSpan → Bytes) :=
    ⟨driver_chars% "Metadata.Folded (Source (Name.First .. Name.After - 1))",
     fun u span => (Why.Native.folded ((text u.sources).slice span.first (span.after - 1)).bytes).map Char.ofNat⟩
  ⟨driver_chars% "if not " +++ valid.source +++ driver_chars% r###" then return ""; end if;
      declare
         Result : constant String (1 .. Name.After - Name.First) :=
           "### +++ value.source +++ driver_chars% ";\n      begin\n         return Result;\n      end;",
   fun u span => if valid.run u span then value.run u span else []⟩

theorem spelling_eq : spellingCode.run = Ali.spelling := by
  funext u span
  simp only [spellingCode, Why.Native.folded_eq, List.map_map, Ali.spelling]
  rfl

abbrev Search := Fragment (Job → List (Symbol × Bytes))

def one (who : Fragment Symbol) (name : Fragment (Job → Bytes)) : Search :=
  ⟨driver_chars% "      if Matches (Item, " +++ name.source +++ driver_chars% ") then return " +++
    who.source +++ driver_chars% "; end if;\n", fun u => [(who.run, name.run u)]⟩

def loop (multiline : Bool) (bound : Fragment (Job → Nat)) (name : Fragment (Job → Nat → Bytes))
    (result : Fragment (Nat → Symbol)) : Search :=
  ⟨driver_chars% "      for I in 1 .. " +++ bound.source +++ driver_chars% " loop\n         if Matches (Item, " +++
    name.source +++ [')'] +++ (if multiline then driver_chars% "\n         " else [' ']) +++
    driver_chars% "then\n            return " +++ result.source +++
    driver_chars% ";\n         end if;\n      end loop;\n",
    fun u => (List.range (bound.run u)).map fun i => (result.run (i+1), name.run u (i+1))⟩

def followedBy (a b : Search) : Search :=
  ⟨a.source +++ b.source, fun u => a.run u ++ b.run u⟩

def mainLookup := one ⟨['0'], .caller .main⟩ ⟨quote mainName, fun _ => mainName⟩
def rootLookup := one ⟨driver_chars% "Package_Root", .root⟩ ⟨driver_chars% "Unit_Name", unitName⟩

def routineLookup := loop true
  ⟨driver_chars% "Info.Routine_Count", fun u => u.analysis.packageInfo.routines.length⟩
  ⟨driver_chars% "(if I <= Info.Protected_Routine_Count then Object_Name & " +++ quote protectedSuffix +++
    driver_chars% " else Unit_Name & " +++ quote separator +++
    driver_chars% ") &\n           Spelling (Source, Info.Routines (I).Spec_Name)",
    fun u i => (if i ≤ u.analysis.packageInfo.protectedRoutineCount then objectName u ++ protectedSuffix
      else unitName u ++ separator) ++ spellingCode.run u (u.analysis.packageInfo.routineAt i).specName⟩
  ⟨['I'], fun i => .caller (.routine i)⟩

def functionLookup := loop false
  ⟨driver_chars% "Main_Functions.Count", fun u => u.analysis.mainFunctions.items.length⟩
  ⟨quote localPrefix +++
    driver_chars% " & Spelling (Source, (Main_Functions.Items (I).First, Main_Functions.Items (I).After))",
    fun u i =>
      let item := FunctionBindings.signature u.analysis.mainFunctions i
      localPrefix ++ spellingCode.run u ⟨item.first, item.after⟩⟩
  ⟨driver_chars% "Function_Base + I", .fn⟩

def procedureLookup := loop false
  ⟨driver_chars% "Main_Procedures.Count", fun u => u.analysis.mainProcedures.items.length⟩
  ⟨quote localPrefix +++
    driver_chars% " & Spelling (Source, (Main_Procedures.Items (I).First, Main_Procedures.Items (I).After))",
    fun u i =>
      let item := ProcedureBindings.signature u.analysis.mainProcedures i
      localPrefix ++ spellingCode.run u ⟨item.first, item.after⟩⟩
  ⟨driver_chars% "Procedure_Base + I", .proc⟩

def applicationLookup : Search :=
  followedBy (followedBy (followedBy mainLookup rootLookup) routineLookup)
    (followedBy functionLookup procedureLookup)

def runtimeLookup : Search :=
  let scope : Fragment (Names.Operation → Bytes) :=
    ⟨driver_chars% "(if Op in Names.Output_Call | Names.Partial_Output_Call\n                            then " +++
      quote ioPrefix +++ driver_chars% " else " +++ quote argsPrefix +++ [')'],
      fun op => match op with
      | .output | .partialOutput => ioPrefix
      | _ => argsPrefix⟩
  let result : Fragment (Names.Operation → Symbol) :=
    ⟨driver_chars% "Runtime_Symbol'First + Names.Operation_Kind'Pos (Op)", .runtime⟩
  let ops : List Names.Operation := [.output, .partialOutput, .argument, .validity, .reject]
  ⟨driver_chars% r###"   function Runtime_Id (Item : Word) return Symbol is
   begin
      for Op in Names.Operation_Kind loop
         if Matches (Item, "### +++ scope.source +++
    driver_chars% " & Names.Operation_Name (Op))\n         then\n            return " +++
    result.source +++ driver_chars% ";\n         end if;\n      end loop;\n      return Unknown;\n   end Runtime_Id;\n\n",
    fun _ => ops.map fun op => (result.run op, scope.run op ++ op.name.toList)⟩

def search (table : List (Symbol × Bytes)) (item : Word) : Option Symbol :=
  (table.find? fun r => matchBytes item r.2).map Prod.fst

def resolver : Fragment (Job → Word → Option Symbol) :=
  ⟨applicationLookup.source +++ driver_chars% "      return Runtime_Id (Item);\n",
   fun u item => ((search (applicationLookup.run u) item).or (search (runtimeLookup.run u) item)).bind
     (fun s => decode (code s))⟩

private theorem lookup_order (unit : Job) :
    applicationLookup.run unit ++ runtimeLookup.run unit =
      (symbols unit).map (fun s => (s, externalName unit s)) := by
  simp only [symbols, packages, ordinals, locals, List.map_append, List.map_map,
    applicationLookup, followedBy, routineLookup, functionLookup, procedureLookup, loop, spelling_eq]
  rfl

theorem resolve_capture (unit : Job) (w : Bytes) :
    resolver.run unit (capture w) = (Ali.resolve unit w).bind (fun s => decode (code s)) := by
  have search_all : (search (applicationLookup.run unit) (capture w)).or
      (search (runtimeLookup.run unit) (capture w)) =
      search (applicationLookup.run unit ++ runtimeLookup.run unit) (capture w) := by
    rw [search, search, search, List.find?_append]
    cases List.find? _ (applicationLookup.run unit) <;> rfl
  change ((search (applicationLookup.run unit) (capture w)).or (search (runtimeLookup.run unit) (capture w))).bind (fun s => decode (code s)) = _
  rw [search_all, lookup_order, search, List.find?_map, Option.map_map]
  simp only [Function.comp_def, match_capture]
  rw [Option.map_id_fun']
  rfl

theorem resolve_active {unit s} (names : Identities unit) (sizes : Capacities unit)
    (active : s ∈ symbols unit) :
    resolver.run unit (capture (externalName unit s)) = some s := by
  rw [resolve_capture, names.resolve sizes active, Option.bind_some, (recovered sizes active).1]

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
