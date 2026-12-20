--  Binary test adapter. The production reader has its own bounded
--  admission check. The experimental reader runs on the exact same bytes.
with Ada.Command_Line; use Ada.Command_Line;
with Ada.Streams.Stream_IO;
with Ada.Text_IO; use Ada.Text_IO;
with Defining;
with Silver_Output_Profile;
with Silver_Procedure_Bindings;
with Silver_Profile;

procedure Run_Reader is
   package IO renames Ada.Streams.Stream_IO;
   package Production renames Silver_Output_Profile;

   function Bytes (Path : String) return String is
      Input : IO.File_Type;
   begin
      IO.Open (Input, IO.In_File, Path);
      declare
         Data : String (1 .. Natural (IO.Size (Input)));
      begin
         String'Read (IO.Stream (Input), Data);
         pragma Assert (IO.End_Of_File (Input));
         IO.Close (Input);
         return Data;
      end;
   end Bytes;

   function N (Index : Positive) return Natural is
     (Natural'Value (Argument (Index)));

   Original : constant String := Bytes (Argument (1));
   Current  : constant String := Bytes (Argument (2));
   Info : constant Defining.Metadata := Defining.Read (Current);
begin
   pragma Assert (Argument_Count = 6);
   if Info.Found then
      Put_Line (Info.Unit_Owner'Image & Info.Procedure_Order'Image &
        Info.Formal_Owner'Image & Info.Formal_Order'Image & " " & Info.Mode'Image &
        Info.Routine.First'Image & Info.Routine.Count'Image &
        Info.Parameter.First'Image & Info.Parameter.Count'Image);
   else
      Put_Line ("missing");
   end if;

   if Current'Length > Silver_Profile.Max_Source_Length then
      Put_Line ("outside");
   elsif not Production.Accepts (Current) then
      Put_Line ("rejected");
   else
      declare
         M : constant Silver_Procedure_Bindings.Metadata :=
           Production.Local_Procedures (Current);
         P : constant Silver_Procedure_Bindings.Signature := M.Items (1);
         F : constant Silver_Procedure_Bindings.Formal := M.Parameters (P.Formal_First);
      begin
         pragma Assert (M.Count = 1 and P.Count = 1 and M.Parameter_Count = 1);
         pragma Assert (Silver_Procedure_Bindings.Valid_Metadata (Current, M));
         Put_Line (M.Count'Image & P.Formal_First'Image & P.Count'Image &
           " " & F.Mode'Image & P.First'Image & P.After'Image &
           F.First'Image & F.After'Image & " " & F.Kind'Image &
           F.Bounds.Lower'Image & F.Bounds.Upper'Image & F.Type_Id'Image);
      end;
   end if;
   Put_Line (Defining.Bound_Match
     (Original, Current, Bytes (Argument (3)), N (4), (N (5), N (6)))'Image);
end Run_Reader;
