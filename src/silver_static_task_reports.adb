with Silver_Names;

package body Silver_Static_Task_Reports with SPARK_Mode => On is
   package Packages renames Metadata.Packages;
   package Units renames Metadata.Units;
   use type Metadata.Ceiling_Assessment;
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

   function Valid
     (Source : String; Item : Context; Functions : Metadata.Functions.Metadata;
      Procedures : Metadata.Procedures.Metadata) return Boolean is
     (Item.Workers.Count = 0 or else
        (Item.Enabled and then Item.Protected_Object /= Packages.No_Name
         and then Item.Protected_Routine_Count in 1 .. Item.Workers.Count
         and then Item.Protected_Routine_Count = Item.Routine_Count
         and then Item.Protected_State_Count = Item.State_Count
         and then not Item.Main_Acquires_Protected
         and then Item.Main_Direct_Callees = Packages.Empty_Routine_Set
         and then Item.Ceiling = Metadata.Not_Required
         and then not Item.IO_Loaded
         and then Item.Direct_Uses = Silver_Names.No_Operations
         and then Item.Owner_Direct_Uses = Silver_Names.No_Operations
         and then Functions.Count = 0 and then Functions.Parameter_Count = 0
         and then Procedures.Parameter_Count = 0
         and then Procedures.Count = (if Metadata.Owns_Package (Item) then Item.Routine_Count else 0)
         and then (for all I in 1 .. Item.Workers.Count =>
           Valid_Worker (Source, Item, Item.Workers.Items (I)))
         and then (if Item.Workers.Count = 2 then
            Item.Workers.Items (1).Declaration.After <= Item.Workers.Items (2).Declaration.First
            and then Item.Workers.Items (1).Closing.After <= Item.Workers.Items (2).Completion.First
            and then not Packages.Same_Name
              (Source, Item.Workers.Items (1).Declaration, Item.Workers.Items (2).Declaration))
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
              and then Procedures.Items (I).Effects.Direct_Uses = Silver_Names.No_Operations))));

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
