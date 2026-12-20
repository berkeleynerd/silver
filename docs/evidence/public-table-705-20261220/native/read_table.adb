--  Test adapter for standalone Main. Always query the public table,
--  including after a bad footer, a length failure or a lexical error.
with Ada.Command_Line;
with Ada.Streams.Stream_IO;
with Ada.Text_IO;
with Defining;
with Silver_Output_Profile;
with Silver_Procedure_Bindings;
with Silver_Profile;

procedure Read_Table is
   package IO renames Ada.Streams.Stream_IO;
   package Reader renames Silver_Output_Profile;
   package Tables renames Silver_Procedure_Bindings;
   use type Tables.Metadata;

   procedure Check (S : String) is
      M : constant Tables.Metadata := Reader.Local_Procedures (S);
      OK : constant Boolean := Reader.Accepts (S);
      Found : constant Defining.Metadata := Defining.Read (S);
      Shifted : constant String (11 .. 10 + S'Length) := S;
   begin
      --  Normalized must only rebase, never edit the input.
      pragma Assert (Reader.Local_Procedures (Shifted) = M);
      pragma Assert (Reader.Accepts (Shifted) = OK);
      if OK then
         pragma Assert (S'Length in 1 .. Silver_Profile.Max_Source_Length);
         pragma Assert (Tables.Valid_Metadata (S, M));
         pragma Assert (M.Count = 1 and M.Parameter_Count = 1);
         declare
            P : constant Tables.Signature := M.Items (1);
            F : constant Tables.Formal := M.Parameters (P.Formal_First);
         begin
            pragma Assert (P.Count = 1 and P.Formal_First = 1);
            pragma Assert (Tables.Lookup (S, M, P.First, P.After) = 1);
            pragma Assert (M = Tables.Append
              (Tables.Append_Formal (Tables.Empty_Metadata, F), P));
            Ada.Text_IO.Put ("accepted" & M.Count'Image & M.Parameter_Count'Image &
              P.Formal_First'Image & P.Count'Image & P.First'Image & P.After'Image &
              F.First'Image & F.After'Image & " " & F.Mode'Image & " " & F.Kind'Image &
              F.Bounds.Lower'Image & F.Bounds.Upper'Image & F.Type_Id'Image);
         end;
      else
         pragma Assert (M = Tables.Empty_Metadata);
         Ada.Text_IO.Put ("rejected empty");
      end if;
      if Found.Found then
         Ada.Text_IO.Put_Line (" original" & Found.Routine.First'Image &
           Found.Routine.Count'Image & Found.Parameter.First'Image &
           Found.Parameter.Count'Image);
      else
         Ada.Text_IO.Put_Line (" missing");
      end if;
   end Check;

   File : IO.File_Type;
begin
   for Index in 1 .. Ada.Command_Line.Argument_Count loop
      IO.Open (File, IO.In_File, Ada.Command_Line.Argument (Index));
      declare
         S : String (1 .. Natural (IO.Size (File)));
      begin
         String'Read (IO.Stream (File), S);
         pragma Assert (IO.End_Of_File (File));
         Check (S);
      end;
      IO.Close (File);
   end loop;
end Read_Table;
