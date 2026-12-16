with Ada.Command_Line;
with Ada.Strings.Fixed;
with Ada.Text_IO;
with Silver_Application_Units;
with Silver_Package_Bindings;
with Silver_Procedure_Bindings;
with Silver_Static_Tasks;

procedure Static_Task_Probe is
   package Units renames Silver_Application_Units;
   package Packages renames Silver_Package_Bindings;
   package Procedures renames Silver_Procedure_Bindings;
   package Tasks renames Silver_Static_Tasks;
   use type Tasks.Topology;

   type Fixture is (Complete, Visible_Export, Ordinary_Routine, Incomplete_Body, Body_State);
   Spec_Start : constant Positive := Positive'Value (Ada.Command_Line.Argument (3));
   Body_Offset : constant Positive := Positive'Value (Ada.Command_Line.Argument (4));
   Control : constant Fixture := Fixture'Value (Ada.Command_Line.Argument (5));
   Source : constant Units.Bundle := Units.Pack
     (Ada.Command_Line.Argument (1), Ada.Command_Line.Argument (2),
      "procedure Main is begin null; end Main;");
   Specification : constant String := Units.Prefix (Source, Units.Package_Specification);
   Body_Source : constant String := Units.Prefix (Source, Units.Package_Body);
   Info : Packages.Metadata := Packages.Empty_Metadata;
   Declared : Tasks.Topology;

   --  The test has a fixed package header and protected signature. Only the
   --  suffixes vary, and both readers see the original pool offsets.
   function Site (Name : String) return Packages.Name_Span is
      First : constant Positive := Ada.Strings.Fixed.Index (Specification, Name);
   begin
      return (First, First + Name'Length);
   end Site;

   procedure Put (Name : Packages.Name_Span) is
   begin
      Ada.Text_IO.Put (Name.First'Image & Name.After'Image);
   end Put;

   procedure Show (Label : String; Value : Tasks.Topology) is
   begin
      pragma Assert (Value.Count /= 0 or else Value = Tasks.Empty);
      Ada.Text_IO.Put_Line (Label & Value.Count'Image);
      for Index in 1 .. Value.Count loop
         declare
            Item : Tasks.Worker renames Value.Items (Index);
         begin
            Ada.Text_IO.Put ("WORKER");
            Put (Item.Declaration);
            Put (Item.Completion);
            Put (Item.Closing);
            Put (Item.Object_Name);
            Put (Item.Operation_Name);
            Ada.Text_IO.Put_Line (Item.Target'Image);
         end;
      end loop;
   end Show;

   Unit_Name : constant Packages.Name_Span := Site ("Task_Package");
begin
   Info.Name_First := Unit_Name.First;
   Info.Name_After := Unit_Name.After;
   Info.Protected_Object := Site ("Box");
   Info.Protected_State_Count := 1;
   Info.State_Count := 1;
   Info.Protected_Routine_Count := 6;
   Info.Routine_Count := 6;
   Info.Completed := 6;
   Info.Routines (1).Spec_Name := Site ("Step");
   Info.Routines (2).Spec_Name := Site ("Reset");
   Info.Routines (3) := (Kind => Packages.Function_Routine, Spec_Name => Site ("Read"), others => <>);
   Info.Routines (4) := (Spec_Name => Site ("Set"), Formal_First => 1, Count => 1, others => <>);
   Info.Routines (5) := (Spec_Name => Site ("Take"), Formal_First => 2, Count => 1, others => <>);
   Info.Routines (6) := (Spec_Name => Site ("Change"), Formal_First => 3, Count => 1, others => <>);
   Info.Parameter_Count := 3;
   Info.Parameters (1).Mode := Procedures.Input;
   Info.Parameters (2).Mode := Procedures.Output;
   Info.Parameters (3).Mode := Procedures.Input_Output;

   case Control is
      when Complete => null;
      when Visible_Export => Info.Export_Count := 1;
      when Ordinary_Routine => Info.Routine_Count := 7;
      when Incomplete_Body => Info.Completed := 5;
      when Body_State => Info.State_Count := 2;
   end case;

   Declared := Tasks.Declarations (Specification, Spec_Start, Info);
   Show ("DECLARATIONS", Declared);
   Show ("COMPLETIONS", Tasks.Completions
     (Body_Source, Source.Units (Units.Package_Body).First + Body_Offset - 1, Info, Declared));
end Static_Task_Probe;
