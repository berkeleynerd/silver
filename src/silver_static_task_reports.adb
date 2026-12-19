with Silver_Names;
with Silver_Scalars;

package body Silver_Static_Task_Reports with SPARK_Mode => On is
   package Packages renames Metadata.Packages;
   package Units renames Metadata.Units;
   use type Metadata.Ceiling_Assessment;
   use type Metadata.Functions.Scalar_Kind;
   use type Metadata.Procedures.Parameter_Mode;
   use type Silver_Scalars.Interval;
   use type Tasks.Scalar_Sites;
   use type Tasks.Periodic_Sites;
   use type Packages.Name_Span;
   use type Packages.Routine_Kind;
   use type Packages.Routine_Set;
   use type Silver_Names.Operation_Set;

   function Valid_Worker
     (Source : String; Item : Context; W : Tasks.Worker) return Boolean is
     (W.Target in 1 .. Item.Protected_Routine_Count
      and then Packages.In_Unit (W.Declaration, Item.Source_Units (Units.Package_Specification))
      and then W.Declaration.First >= Item.Protected_Spec_End.After
      and then Packages.In_Unit (W.Completion, Item.Source_Units (Units.Package_Body))
      and then W.Completion.After <= W.Object_Name.First
      and then W.Object_Name.After <= W.Operation_Name.First
      and then W.Operation_Name.After <= W.Closing.First
      and then Packages.In_Unit (W.Closing, Item.Source_Units (Units.Package_Body))
      and then Packages.Same_Name (Source, W.Declaration, W.Completion)
      and then Packages.Same_Name (Source, W.Declaration, W.Closing)
      and then Packages.Same_Name (Source, W.Object_Name, Item.Protected_Object)
      and then Packages.Same_Name (Source, W.Operation_Name, Item.Routines (W.Target).Name))
     with Global => null;

   --  Identify the two private destinations and the three ordered calls
   --  independently of the producer's unordered direct-call set.
   function Valid_Sites
     (Source : String; Item : Context; W : Tasks.Worker) return Boolean
     with Global => null
   is
      S : Tasks.Scalar_Sites renames W.Scalar;
   begin
      if W.Timing /= Tasks.Periodic_Sites'(others => <>) then return False; end if;
      if W.Target = 1 then return S = Tasks.Scalar_Sites'(others => <>); end if;
      return W.Target = 2
        and then W.Completion.After <= S.Request.First
        and then S.Request.After <= S.Candidate.First
        and then S.Candidate.After <= W.Object_Name.First
        and then W.Operation_Name.After <= S.Take_Actual.First
        and then S.Take_Actual.After <= S.Assignment_Target.First
        and then S.Assignment_Target.After <= S.Function_Name.First
        and then S.Function_Name.After <= S.Function_Actual.First
        and then S.Function_Actual.After <= S.Publish_Object.First
        and then S.Publish_Object.After <= S.Publish_Name.First
        and then S.Publish_Name.After <= S.Publish_Actual.First
        and then S.Publish_Actual.After <= W.Closing.First
        and then not Packages.Same_Name (Source, S.Request, S.Candidate)
        and then Packages.Same_Name (Source, S.Take_Actual, S.Request)
        and then Packages.Same_Name (Source, S.Assignment_Target, S.Candidate)
        and then Packages.Same_Name (Source, S.Function_Name, Item.Routines (4).Name)
        and then Packages.Same_Name (Source, S.Function_Actual, S.Request)
        and then Packages.Same_Name (Source, S.Publish_Object, Item.Protected_Object)
        and then Packages.Same_Name (Source, S.Publish_Name, Item.Routines (3).Name)
        and then Packages.Same_Name (Source, S.Publish_Actual, S.Candidate);
   end Valid_Sites;

   --  Both owned views preserve the package's one shared formal pool.
   --  Main owns no part of this pool.
   function Valid_Scalar_Views
     (Source : String; Item : Context; Functions : Metadata.Functions.Metadata;
      Procedures : Metadata.Procedures.Metadata) return Boolean is
     (if not Metadata.Owns_Package (Item) then
        Functions.Count = 0 and then Functions.Parameter_Count = 0
        and then Procedures.Count = 0 and then Procedures.Parameter_Count = 0
      else
        Functions.Count = 1 and then Functions.Parameter_Count = 3
        and then Procedures.Count = 3 and then Procedures.Parameter_Count = 3
        and then Functions.Items (1).First = Item.Routines (4).Name.First
        and then Functions.Items (1).After = Item.Routines (4).Name.After
        and then Functions.Items (1).Count = 1 and then Functions.Items (1).Formal_First = 3
        and then Functions.Items (1).Result_Kind = Metadata.Functions.Integer_Kind
        and then Functions.Items (1).Result_Bounds = Silver_Scalars.Full
        and then (for all I in 1 .. 3 =>
          Procedures.Items (I).First = Item.Routines (I).Name.First
          and then Procedures.Items (I).After = Item.Routines (I).Name.After
          and then Procedures.Items (I).Count = (if I = 1 then 0 else 1)
          and then Procedures.Items (I).Formal_First = I - 1
          and then Procedures.Items (I).Effects.Direct_Uses = Silver_Names.No_Operations
          and then Procedures.Parameters (I).Mode =
            (if I = 1 then Metadata.Procedures.Output else Metadata.Procedures.Input)
          and then Procedures.Parameters (I).Kind = Metadata.Functions.Integer_Kind
          and then Procedures.Parameters (I).Bounds = Silver_Scalars.Full
          and then Procedures.Parameters (I).Type_Id = 0
          and then Procedures.Parameters (I).First = Functions.Parameters (I).First
          and then Procedures.Parameters (I).After = Functions.Parameters (I).After
          and then Functions.Parameters (I).Kind = Metadata.Functions.Integer_Kind
          and then Functions.Parameters (I).Bounds = Silver_Scalars.Full
          and then Functions.Parameters (I).Type_Id = 0
          and then Item.Routines (I + 1).Name.After <= Procedures.Parameters (I).First
          and then Packages.Valid_Name
            (Source, (Procedures.Parameters (I).First, Procedures.Parameters (I).After))
          and then Procedures.Parameters (I).After <=
            (case I is
               when 1 => Item.Routines (3).Name.First,
               when 2 => Item.Protected_Spec_End.First,
               when others => Item.Workers.Items (1).Declaration.First)))
     with Global => null;

   function Valid_Scalar
     (Source : String; Item : Context; Functions : Metadata.Functions.Metadata;
      Procedures : Metadata.Procedures.Metadata) return Boolean is
     (Item.Workers.Count = 2 and then Item.Routine_Count = 4
      and then Item.Workers.Items (1).Target /= Item.Workers.Items (2).Target
      and then Item.Routines (4).Kind = Packages.Function_Routine
      and then Packages.In_Unit (Item.Routines (4).Body_Range, Item.Source_Units (Units.Package_Body))
      and then Item.Routines (4).Name.After <= Item.Workers.Items (1).Declaration.First
      and then Item.Routines (4).Body_Range.After <= Item.Workers.Items (1).Completion.First
      and then (for all I in 1 .. 3 =>
        Item.Routines (I).Kind = Packages.Procedure_Routine
        and then Item.Routines (I).Has_Explicit_Output = (I = 2))
      and then (for all I in 1 .. 4 =>
        not Item.Routines (I).Acquires_Protected
        and then not Item.Routines (I).May_Output
        and then Item.Routines (I).Direct_Callees = Packages.Empty_Routine_Set)
      and then (for all I in Tasks.Worker_Index =>
        Valid_Sites (Source, Item, Item.Workers.Items (I)))
      and then Valid_Scalar_Views (Source, Item, Functions, Procedures))
     with Global => null;

   function Valid
     (Source : String; Item : Context; Functions : Metadata.Functions.Metadata;
      Procedures : Metadata.Procedures.Metadata) return Boolean is
     (Item.Workers.Count = 0 or else
        (Item.Enabled and then Item.Protected_Object /= Packages.No_Name
         and then Item.Protected_State_Count = Item.State_Count
         and then not Item.Main_Acquires_Protected
         and then Item.Main_Direct_Callees = Packages.Empty_Routine_Set
         and then Item.Ceiling = Metadata.Not_Required
         and then not Item.IO_Loaded
         and then Item.Direct_Uses = Silver_Names.No_Operations
         and then Item.Owner_Direct_Uses = Silver_Names.No_Operations
         and then (for all I in 1 .. Item.Workers.Count =>
           Valid_Worker (Source, Item, Item.Workers.Items (I)))
         and then (if Item.Workers.Count = 2 then
            Item.Workers.Items (1).Declaration.After <= Item.Workers.Items (2).Declaration.First
            and then Item.Workers.Items (1).Closing.After <= Item.Workers.Items (2).Completion.First
            and then not Packages.Same_Name
              (Source, Item.Workers.Items (1).Declaration, Item.Workers.Items (2).Declaration))
         and then (if Scalar (Item) then Valid_Scalar (Source, Item, Functions, Procedures)
         else Item.Protected_Routine_Count in 1 .. Item.Workers.Count
         and then Item.Protected_Routine_Count = Item.Routine_Count
         and then Functions.Count = 0 and then Functions.Parameter_Count = 0
         and then Procedures.Parameter_Count = 0
         and then Procedures.Count = (if Metadata.Owns_Package (Item) then Item.Routine_Count else 0)
         and then (for all I in 1 .. Item.Workers.Count =>
           Item.Workers.Items (I).Scalar = Tasks.Scalar_Sites'(others => <>))
         and then (for all I in 1 .. Item.Routine_Count =>
           Item.Routines (I).Kind = Packages.Procedure_Routine
           and then not Item.Routines (I).Acquires_Protected
           and then not Item.Routines (I).May_Output
           and then Item.Routines (I).Direct_Callees = Packages.Empty_Routine_Set
           and then (for some J in 1 .. Item.Workers.Count => Item.Workers.Items (J).Target = I)
           and then (if Metadata.Owns_Package (Item) then
              Procedures.Items (I).First = Item.Routines (I).Name.First
              and then Procedures.Items (I).After = Item.Routines (I).Name.After
              and then Procedures.Items (I).Count = 0
              and then Procedures.Items (I).Effects.Direct_Uses = Silver_Names.No_Operations)))));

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
