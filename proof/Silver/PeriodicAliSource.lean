module

public import Silver.PeriodicAliScan
public meta import Silver.ProtectedToolLiterals

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Graph.Periodic
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Ali (Bytes Line)
open Ali.Native (Fragment quote)

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

def Item.label : Item → Bytes
  | .root => driver_chars% "Unit_Proof"
  | .action => driver_chars% "Action_Proof"
  | .instanceRow => driver_chars% "Worker_Instance"
  | .calls => driver_chars% "Worker_Calls"
  | .proof => driver_chars% "Worker_Proof"
  | .lock => driver_chars% "Worker_Lock"
  | .effects => driver_chars% "Worker_Effects"
  | .remote => driver_chars% "Remote_States"
  | .initialized => driver_chars% "Initialized_States"
  | .volatiles => driver_chars% "Volatiles"
  | .synchronized => driver_chars% "Synchronized_Objects"
  | .entryProof => driver_chars% "Entry_Proof"
  | .consumerInstance => driver_chars% "Consumer_Instance"
  | .consumerCalls => driver_chars% "Consumer_Calls"
  | .consumerProof => driver_chars% "Consumer_Proof"
  | .consumerLock => driver_chars% "Consumer_Lock"
  | .consumerEffects => driver_chars% "Consumer_Effects"
  | .mailboxSync => driver_chars% "Mailbox_Sync"

def declaration : Bytes :=
  driver_chars% "   type Periodic_Item is\n     (" ++
    List.intercalate (driver_chars% ", ") ((slots.take 6).map Item.label) ++
    driver_chars% ",\n      " ++ List.intercalate (driver_chars% ", ") (((slots.drop 6).take 5).map Item.label) ++
    driver_chars% ",\n      " ++ List.intercalate (driver_chars% ", ") (((slots.drop 11).take 5).map Item.label) ++
    driver_chars% ",\n      " ++ List.intercalate (driver_chars% ", ") ((slots.drop 16).map Item.label) ++
    driver_chars% ");\n   type Periodic_Set is array (Periodic_Item) of Boolean;"

def Value.render : Value → Bytes
  | .literal s => quote s.toList
  | .root => driver_chars% "(if Main then " ++ quote Ali.mainName ++ driver_chars% " else Unit_Name)"
  | .unit => driver_chars% "Unit_Name"
  | .action => driver_chars% "Action_Name"
  | .worker => driver_chars% "Worker_Name"
  | .task => driver_chars% "Worker_Name & " ++ quote taskSuffix.toList
  | .singleton => driver_chars% "Object_Name"
  | .entryAction => driver_chars% "Entry_Action"
  | .entryName => driver_chars% "Entry_Name"
  | .peer => driver_chars% "Peer_Name"
  | .peerTask => driver_chars% "Peer_Name & " ++ quote taskSuffix.toList

/-- All indices are zero-based internally. The actual reader compares
one-based fields. The arity and index bounds are proved for every key. -/
def decimal (n : Nat) : Bytes :=
  let unit := Char.ofNat (48 + n % 10)
  if n < 10 then [unit] else [Char.ofNat (48 + n / 10), unit]

def Column.render (c : Column) : Bytes :=
  driver_chars% "\n              and then " ++
  (if c.width = 1 then
    driver_chars% "Matches (F (" ++ decimal (c.index + 1) ++
    driver_chars% "), " ++ c.value.render ++ driver_chars% ")"
   else
    driver_chars% "(for some J in " ++ decimal (c.index + 1) ++ driver_chars% " .. " ++
    decimal (c.index + c.width) ++ driver_chars% " => Matches (F (J), " ++ c.value.render ++ driver_chars% "))")

def Item.render (k : Item) : Bytes :=
  driver_chars% "         when " ++ k.label ++ driver_chars% " =>\n            return Row.Count = " ++
    decimal k.arity ++ (Column.mk 1 1 (.literal k.tag)).render ++
    (Column.mk 2 1 k.third).render ++ (k.columns.map Column.render).flatten ++ driver_chars% ";"

def matcher : Fragment (Env → Item → Line → Bool) :=
  ⟨driver_chars% r###"   --  GNAT emits sets of callees, inputs and synchronized objects. Check
   --  each expected member and the exact cardinality without relying on
   --  the order of iteration over a set.
   function Timing_Match
     (Item : Periodic_Item; Row : Line; Main : Boolean; Source, Unit_Name : String;
      Info : Packages.Metadata; Workers : Tasks.Topology) return Boolean
     with Global => null, Pre => Bounded (Unit_Name)
   is
      F : Word_Array renames Row.Fields;
      Object_Name : constant String := Unit_Name & "### ++ quote separator.toList ++
    driver_chars% r###" & Spelling (Source, Info.Protected_Object);
      Action_Name : constant String := Object_Name & "### ++ quote actionSuffix.toList ++
    driver_chars% r###" & Spelling (Source, Info.Routines (1).Spec_Name);
      Worker_Name : constant String := Unit_Name & "### ++ quote separator.toList ++
    driver_chars% r###" & Spelling (Source, Workers.Items (Producer (Workers)).Declaration);
      Peer_Name : constant String := Unit_Name & "### ++ quote separator.toList ++
    driver_chars% r###" & Spelling (Source, Workers.Items (Consumer (Workers)).Declaration);
      Entry_Action : constant String := Object_Name & "### ++ quote actionSuffix.toList ++
    driver_chars% r###" & Spelling (Source, Info.Routines (2).Spec_Name);
      Entry_Name : constant String := Object_Name & "### ++ quote separator.toList ++
    driver_chars% r###" & Spelling (Source, Info.Routines (2).Spec_Name);
   begin
      case Item is
"### ++ List.intercalate ['\n'] (slots.map Item.render) ++ driver_chars% r###"
      end case;
   end Timing_Match;"###, test⟩

def orderSource : Bytes :=
  let branches := slots.filterMap fun k => (prior k).map fun j =>
    driver_chars% "         when " ++ k.label ++ driver_chars% " => Seen (" ++ j.label ++ driver_chars% "),"
  driver_chars% r###"   function In_Order (Item : Periodic_Item; Seen : Periodic_Set) return Boolean is
     (case Item is
"### ++ List.intercalate ['\n'] branches ++ driver_chars% r###"
         when others => True)
     with Global => null;"###

def inspector : Fragment (Env → Seen → Line → Option Seen) :=
  ⟨driver_chars% r###"   procedure Check_Timing
     (State : in out Parser; Row : Line; Main, Has_Entry : Boolean; Source, Unit_Name : String;
      Info : Packages.Metadata; Workers : Tasks.Topology)
     with Global => null, Pre => Bounded (Unit_Name)
   is
      F : Word_Array renames Row.Fields;
   begin
      if Row.Count >= 2 and then Matches (F (1), "### ++ quote graphTag.toList ++ driver_chars% r###") and then
        (Matches (F (2), "### ++ quote Kind.instanceRow.tag.toList ++ driver_chars% r###")
         or else (Matches (F (2), "### ++ quote Kind.direct.tag.toList ++ driver_chars% r###") and then Row.Count /= 4)
         or else Matches (F (2), "### ++ quote proofTag.toList ++ driver_chars% r###")
         or else Matches (F (2), "### ++ quote Kind.locking.tag.toList ++ driver_chars% r###")
         or else (Matches (F (2), "### ++ quote Entries.globalsTag ++ driver_chars% r###") and then
           ((Row.Count >= 6 and then Matches (F (6), "### ++ quote Entries.taskKind ++ driver_chars% r###"))
            or else (Row.Count >= 3 and then
              (Matches (F (3), Unit_Name & "### ++ quote separator.toList ++
    driver_chars% " & Spelling (Source, Workers.Items (Producer (Workers)).Declaration) & " ++ quote taskSuffix.toList ++
    driver_chars% r###")
               or else (Has_Entry and then Matches (F (3),
                 Unit_Name & "### ++ quote separator.toList ++
    driver_chars% " & Spelling (Source, Workers.Items (Consumer (Workers)).Declaration) & " ++ quote taskSuffix.toList ++
    driver_chars% r###"))))))
         or else Matches (F (2), "### ++ quote remoteTag.toList ++ driver_chars% r###")
         or else Matches (F (2), "### ++ quote initTag.toList ++ driver_chars% r###")
         or else Matches (F (2), "### ++ quote volatileTag.toList ++ driver_chars% r###")
         or else Matches (F (2), "### ++ quote syncTag.toList ++ driver_chars% r###"))
      then
         if not Aligned (Workers, Has_Entry) then State.Good := False; return; end if;
         for Item in Periodic_Item loop
            if Timing_Required (Item, Main, Has_Entry)
              and then Timing_Match (Item, Row, Main, Source, Unit_Name, Info, Workers)
            then
               State.Good := not State.Timing (Item) and then In_Order (Item, State.Timing);
               State.Timing (Item) := True;
               return;
            end if;
         end loop;
         State.Good := False;
      end if;
   end Check_Timing;"###, advance⟩

def source : Bytes := List.intercalate ['\n', '\n']
  [driver_chars% "   function Periodic (Workers : Tasks.Topology) return Boolean is\n     (" ++
     enabled.source ++ driver_chars% ")\n     with Global => null;",
   driver_chars% "   function Producer (Workers : Tasks.Topology) return Tasks.Worker_Index is\n     (" ++
     producer.source ++ driver_chars% ")\n     with Global => null;",
   driver_chars% "   function Consumer (Workers : Tasks.Topology) return Tasks.Worker_Index is\n     (" ++
     consumer.source ++ driver_chars% ")\n     with Global => null;",
   driver_chars% "   function Aligned (Workers : Tasks.Topology; Has_Entry : Boolean) return Boolean is\n     (" ++
     aligned.source ++ driver_chars% ")\n     with Global => null;",
   driver_chars% "   function Timing_Required (Item : Periodic_Item; Main, Has_Entry : Boolean) return Boolean is\n     (" ++
     required.source ++ driver_chars% ")\n     with Global => null;",
   matcher.source, orderSource, inspector.source]

def coverage : Fragment (Env → Seen → Bool) :=
  ⟨driver_chars% r###"not Periodic (Workers) or else
        (for all Item in Periodic_Item => State.Timing (Item) = Timing_Required (Item, Main, Has_Entry))"###, covered⟩

end Silver.Packages.ProtectedObjects.StaticTasks.Graph.Periodic
