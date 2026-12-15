with Silver_Application_Report_Metadata;
with Silver_Static_Tasks;

--  Identities for the application reports of the static task route. The
--  worker numbers are declaration ordinals, independent of report order,
--  per-report entity keys and the number of distinct protected targets.
package Silver_Static_Task_Reports with SPARK_Mode => On is
   package Metadata renames Silver_Application_Report_Metadata;
   package Tasks renames Silver_Static_Tasks;
   subtype Context is Metadata.Context;

   --  Check both the physical source spans of the workers and the order of
   --  the owned procedure view used to translate calls into report edges.
   function Valid
     (Source : String; Item : Context; Functions : Metadata.Functions.Metadata;
      Procedures : Metadata.Procedures.Metadata) return Boolean
     with Global => null;

   function Worker_Name
     (Source : String; Item : Context; Index : Tasks.Worker_Index) return String
     with Global => null;

   --  The unit owner denotes Main or the package, as selected by Scope.
   --  Each operation in a task package is the target of at least one worker,
   --  so there are at most two operation identities as well.
   type Owner is (Other, Unit_Owner, Singleton, Action_1, Action_2, Worker_1, Worker_2);
   type Predicate is (Effects, AoRTE);
   type Claims is array (Owner, Predicate) of Boolean;
   No_Claims : constant Claims := (others => (others => False));

   function Fresh
     (Seen : Claims; Name : Owner; Is_Effects : Boolean; Item : Context) return Boolean is
     (Item.Workers.Count = 0 or else not Seen (Name, (if Is_Effects then Effects else AoRTE)))
     with Global => null;

   function Add
     (Seen : Claims; Name : Owner; Is_Effects : Boolean; Item : Context) return Claims
     with Global => null,
       Post => (if Item.Workers.Count = 0 then Add'Result = Seen
                else (for all N in Owner => (for all P in Predicate =>
                  Add'Result (N, P) = (Seen (N, P) or else
                    (N = Name and then (P = Effects) = Is_Effects)))));

   --  The producer registers Effects for a procedure when that procedure's
   --  flow analysis has no warnings or errors. An independently audited
   --  advisory on one action leaves every other owner's claims unchanged.
   type Action_Effects is record
      First, Second : Boolean := False;
   end record;
   No_Actions : constant Action_Effects := (others => False);

   function Complete (Seen : Claims; Item : Context; Required : Action_Effects) return Boolean is
     (Item.Workers.Count = 0 or else
        Seen = Claims'
               (Other      => (Effects => False, AoRTE => False),
                Unit_Owner => (Effects => not Metadata.Owns_Package (Item),
                               AoRTE => Metadata.Owns_Package (Item)),
                Singleton  => (Effects => False, AoRTE => Metadata.Owns_Package (Item)),
                Action_1   => (Effects => Required.First,
                               AoRTE => Metadata.Owns_Package (Item)),
                Action_2   => (Effects => Required.Second,
                               AoRTE => Metadata.Owns_Package (Item)
                                 and then Item.Protected_Routine_Count = 2),
                Worker_1   => (Effects => Metadata.Owns_Package (Item), AoRTE => Metadata.Owns_Package (Item)),
                Worker_2   => (Effects => Metadata.Owns_Package (Item) and then Item.Workers.Count = 2,
                               AoRTE => Metadata.Owns_Package (Item) and then Item.Workers.Count = 2)))
     with Global => null;

   --  Only workers have outgoing application edges. The enclosing auditor
   --  checks the exact predicate set separately for each such claim.
   function Direct_Target (Caller, Callee : Owner; Item : Context) return Boolean is
     (Metadata.Owns_Package (Item)
      and then Caller in Worker_1 | Worker_2
      and then Callee in Action_1 | Action_2
      and then Item.Workers.Count >= (if Caller = Worker_1 then 1 else 2)
      and then Item.Workers.Items ((if Caller = Worker_1 then 1 else 2)).Target =
        (if Callee = Action_1 then 1 else 2))
     with Global => null;
end Silver_Static_Task_Reports;
