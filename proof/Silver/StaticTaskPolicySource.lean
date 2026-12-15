module

public import Silver.StaticTaskBoundSyntax
public import Silver.StaticTaskClaims
public import Silver.TaskReportsSpecSource
public import Silver.TaskReportsBodySource
public import Silver.ApplicationPolicyBodySource
public meta import Silver.StaticTaskPolicyPieces
public meta import Silver.ProtectedToolLiterals
public meta import Silver.CertificateWitness
import all Init.Data.Repr

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Policy

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def Rule.render : Rule → List Char
  | .ceiling => driver_chars% "Ceiling"
  | .nontermination => driver_chars% "Nontermination"

def Witness.render (w : Witness) : List Char :=
  driver_chars% r###"   function Worker_Witness_Count (Context : Application_Context) return Natural is
     (if Application_Metadata.Owns_Package (Context) then "### ++ (toString w.stride).toList ++
  driver_chars% r###" * Context.Workers.Count else 0)
     with Post => Worker_Witness_Count'Result <= 4;

   --  Odd ordinals require a ceiling proof, even ordinals a nontermination
   --  proof for the same task. Main_Checks validates each complete record.
   function Worker_Proof
     (Kind : Worker_Witness; Name : Entity_Kind; Ceiling, Nontermination : Boolean) return Boolean is
     (Name = Protected_Entity + (Kind - Ceiling_Witness + 1) / "### ++ (toString w.stride).toList ++
  driver_chars% r###"
      and then (if (Kind - Ceiling_Witness) mod "### ++ (toString w.stride).toList ++
  driver_chars% r###" = 1 then "### ++ w.odd.render ++ driver_chars% " else " ++ w.even.render ++
  driver_chars% r###"));"###

def siteCode : List Char :=
  driver_chars% r###"   function Application_Check_Site
     (Rule : Application_Check_Kind; Owner : Entity_Kind; At_Body, At_Spec, Exact_Ceiling,
      Exact_Nontermination, Status_Unknown, Check_At_Body, Check_At_Spec : Boolean;
      Line, Column, Check_Line, Check_Column : Coordinate; Source : String; Functions : Function_Metadata;
      Procedures : Procedure_Metadata; Context : Application_Context) return Boolean is
     (if Rule = Unknown_Check then False
      elsif Context.Workers.Count > 0 and then
        (Owner = Main_Entity or else not Status_Unknown or else At_Body /= Check_At_Body
         or else At_Spec /= Check_At_Spec or else Line /= Check_Line or else Column /= Check_Column)
      then False
      elsif Owner in Worker_Entity then
        Application_Metadata.Owns_Package (Context) and then Owner <= Protected_Entity + Context.Workers.Count
        and then At_Spec and then Declaration_Site (Owner, Line, Column, Source, Functions, Procedures, Context)
        and then ((Rule = Ceiling_Check and then Exact_Ceiling)
                  or else (Rule = Task_Termination_Check and then Exact_Nontermination))
      elsif Rule = Task_Termination_Check then False"###

def recordCode : List Char :=
  driver_chars% r###"      if Kind in Worker_Witness then
         return Worker_Proof
           (Kind, Entity_Name (Text, Referenced_Entity
             (Text, Entities, Field (Text, Item, JSON_entity)), Source, Functions, Procedures, Context),
            String_Equal (Text, Field (Text, Item, JSON_rule), Atom_VC_Ceiling),
            String_Equal (Text, Field (Text, Item, JSON_rule), Atom_VC_Task_Termination));"###

def exactCode : List Char :=
  driver_chars% r###"            when Finished =>
               return Kind not in Postconditions | Put_Postconditions | Argument_Postconditions | Exact_Witness or else Found;
            when Present =>
               if Kind in Postconditions | Put_Postconditions | Argument_Postconditions | Exact_Witness then
                  if Record_OK (Text, M.Value, Entities, Kind, Source => Source, Functions => Functions, Procedures => Procedures, Context => Context, Scope => Scope) then
                     if Kind in Exact_Witness and then Found then return False; end if;
                     Found := True;"###

/-- The unchanged parts and the worker branches reconstruct the complete
shared source in order. A single join avoids four kernel reductions of
the full source through String.toList, drop and take. -/
private theorem join (a b c d e : List Char) :
    String.ofList (a ++ (witness.render ++ (b ++ (siteCode ++ (c ++ (recordCode ++
      (d ++ (exactCode ++ e)))))))) =
    String.ofList a ++ (String.ofList witness.render ++ (String.ofList b ++
      (String.ofList siteCode ++ (String.ofList c ++ (String.ofList recordCode ++
        (String.ofList d ++ (String.ofList exactCode ++ String.ofList e))))))) := by
  simp only [String.ofList_append]

theorem shared_exact : Silver.Source.applicationPolicyBody =
    policy_text% 0 113005 ++ (String.ofList witness.render ++
      (policy_text% 113666 128554 ++ (String.ofList siteCode ++
        (policy_text% 129723 146361 ++ (String.ofList recordCode ++
          (policy_text% 146758 168246 ++ (String.ofList exactCode ++
            policy_text% 168834 432176))))))) := by
  kernel_exact (join (policy_chars% 0 113005) (policy_chars% 113666 128554)
    (policy_chars% 129723 146361) (policy_chars% 146758 168246)
    (policy_chars% 168834 432176))

inductive Slot | worker | action

def Slot.render : Slot → List Char
  | .worker => driver_chars% "(if Caller = Worker_1 then 1 else 2)"
  | .action => driver_chars% "(if Callee = Action_1 then 1 else 2)"

def Slot.resolve (slot : Slot) (caller callee : Owner) : Nat :=
  match slot with
  | .worker => if caller = .worker 1 then 1 else 2
  | .action => if callee = .action 1 then 1 else 2

theorem target_slots (i j : Nat) (caller : i = 1 ∨ i = 2) (callee : j = 1 ∨ j = 2) :
    Slot.worker.resolve (.worker i) (.action j) = i ∧
      Slot.action.resolve (.worker i) (.action j) = j := by
  rcases caller with rfl | rfl <;> rcases callee with rfl | rfl <;> decide

/-- The selector operands in Complete are the same cells as in the
interpreted table, including the two separate advisory scans. -/
def Demand.render : Demand → List Char
  | .never => driver_chars% "False"
  | .main => driver_chars% "not Metadata.Owns_Package (Item)"
  | .packageUnit => driver_chars% "Metadata.Owns_Package (Item)"
  | .firstClean => driver_chars% "Required.First"
  | .secondClean => driver_chars% "Required.Second"
  | .secondAction => driver_chars% "Metadata.Owns_Package (Item)\n                                 and then Item.Protected_Routine_Count = 2"
  | .secondWorker => driver_chars% "Metadata.Owns_Package (Item) and then Item.Workers.Count = 2"

theorem native_direct (ws : List Reader.Worker) (i j : Nat) (owns : Bool)
    (caller : i = 1 ∨ i = 2) (callee : j = 1 ∨ j = 2) :
    direct owns ws (.worker i) (.action j) = true ↔
      owns = true ∧
      let k := Slot.worker.resolve (.worker i) (.action j)
      let t := Slot.action.resolve (.worker i) (.action j)
      k ≤ ws.length ∧ ∃ w, ws[k - 1]? = some w ∧ w.target = t := by
  obtain ⟨c, a⟩ := target_slots i j caller callee
  have positive : 0 < i := by omega
  rw [c, a]
  by_cases h : i - 1 < ws.length
  · have le : i ≤ ws.length := by omega
    simp [direct, positive, le, List.getElem?_eq_getElem h]
  · have gt : ¬ i ≤ ws.length := by omega
    simp [direct, gt, List.getElem?_eq_none (Nat.le_of_not_gt h)]

def specification : List Char :=
  driver_chars% r###"with Silver_Application_Report_Metadata;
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
               (Other      => (Effects => "### ++ (demand ⟨.other, .effects⟩).render ++
  driver_chars% r###", AoRTE => "### ++ (demand ⟨.other, .aorte⟩).render ++
  driver_chars% r###"),
                Unit_Owner => (Effects => "### ++ (demand ⟨.unit, .effects⟩).render ++
  driver_chars% r###",
                               AoRTE => "### ++ (demand ⟨.unit, .aorte⟩).render ++
  driver_chars% r###"),
                Singleton  => (Effects => "### ++ (demand ⟨.singleton, .effects⟩).render ++
  driver_chars% r###", AoRTE => "### ++ (demand ⟨.singleton, .aorte⟩).render ++
  driver_chars% r###"),
                Action_1   => (Effects => "### ++ (demand ⟨.action 1, .effects⟩).render ++
  driver_chars% r###",
                               AoRTE => "### ++ (demand ⟨.action 1, .aorte⟩).render ++
  driver_chars% r###"),
                Action_2   => (Effects => "### ++ (demand ⟨.action 2, .effects⟩).render ++
  driver_chars% r###",
                               AoRTE => "### ++ (demand ⟨.action 2, .aorte⟩).render ++
  driver_chars% r###"),
                Worker_1   => (Effects => "### ++ (demand ⟨.worker 1, .effects⟩).render ++
  driver_chars% r###", AoRTE => "### ++ (demand ⟨.worker 1, .aorte⟩).render ++
  driver_chars% r###"),
                Worker_2   => (Effects => "### ++ (demand ⟨.worker 2, .effects⟩).render ++
  driver_chars% r###",
                               AoRTE => "### ++ (demand ⟨.worker 2, .aorte⟩).render ++
  driver_chars% r###")))
     with Global => null;

   --  Only workers have outgoing application edges. The enclosing auditor
   --  checks the exact predicate set separately for each such claim.
   function Direct_Target (Caller, Callee : Owner; Item : Context) return Boolean is
     (Metadata.Owns_Package (Item)
      and then Caller in Worker_1 | Worker_2
      and then Callee in Action_1 | Action_2
      and then Item.Workers.Count >= "### ++ Slot.worker.render ++
  driver_chars% "\n      and then Item.Workers.Items (" ++ Slot.worker.render ++
  driver_chars% ").Target =\n        " ++ Slot.action.render ++
  driver_chars% r###")
     with Global => null;
end Silver_Static_Task_Reports;
"###

def implementation : List Char :=
  driver_chars% r###"with Silver_Names;

package body Silver_Static_Task_Reports with SPARK_Mode => On is
   package Packages renames Metadata.Packages;
   package Units renames Metadata.Units;
   use type Metadata.Ceiling_Assessment;
   use type Packages.Name_Span;
   use type Packages.Routine_Kind;
   use type Packages.Routine_Set;
   use type Silver_Names.Operation_Set;

"### ++
  Bounds.report.render ++
  driver_chars% r###"

   function Worker_Name
     (Source : String; Item : Context; Index : Tasks.Worker_Index) return String
   is
      Name : constant Packages.Name_Span := Item.Workers.Items (Index).Declaration;
   begin
      if not Metadata.Owns_Package (Item) or else Index > Item.Workers.Count
        or else not Packages.Valid_Name (Source, Item.Package_Name)
        or else not Packages.Valid_Name (Source, Name)
      then return ""; end if;
      return Source (Item.Package_Name.First .. Item.Package_Name.After - 1) & "." &
        Source (Name.First .. Name.After - 1);
   end Worker_Name;

   function Add
     (Seen : Claims; Name : Owner; Is_Effects : Boolean; Item : Context) return Claims
   is
      Result : Claims := Seen;
   begin
      if Item.Workers.Count /= 0 then
         Result (Name, (if Is_Effects then Effects else AoRTE)) := True;
      end if;
      return Result;
   end Add;
end Silver_Static_Task_Reports;
"###

theorem spec_exact : Silver.Source.taskReportsSpec = String.ofList specification := by
  kernel_exact (Eq.refl Silver.Source.taskReportsSpec)

theorem body_exact : Silver.Source.taskReportsBody = String.ofList implementation := by
  kernel_exact (Eq.refl Silver.Source.taskReportsBody)

end Silver.Packages.ProtectedObjects.StaticTasks.Policy
