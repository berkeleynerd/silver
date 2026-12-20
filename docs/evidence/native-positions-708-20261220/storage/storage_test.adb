--  Separate adapter for one or two declarations in the private reader.
with Ada.Command_Line;
with Ada.Streams.Stream_IO;
with Ada.Text_IO;
with Silver_Output_Profile;
with Silver_Procedure_Bindings;
with Silver_Profile;

procedure Storage_Test is
   package IO renames Ada.Streams.Stream_IO;
   package Reader renames Silver_Output_Profile;
   package Tables renames Silver_Procedure_Bindings;
   use type Tables.Metadata;
   use type Tables.Effect_Summary;

   procedure Check (S : String) is
      M : constant Tables.Metadata := Reader.Local_Procedures (S);
      OK : constant Boolean := Reader.Accepts (S);
      Shifted : constant String (11 .. 10 + S'Length) := S;
      Rebuilt : Tables.Metadata := Tables.Empty_Metadata;
   begin
      pragma Assert (Reader.Local_Procedures (Shifted) = M);
      pragma Assert (Reader.Accepts (Shifted) = OK);
      if OK then
         pragma Assert (S'Length in 1 .. Silver_Profile.Fixture_Max_Length);
         pragma Assert (Tables.Valid_Metadata (S, M));
         pragma Assert (M.Count = M.Parameter_Count and M.Count in 1 .. 2);
         Ada.Text_IO.Put_Line ("accepted" & M.Count'Image & M.Parameter_Count'Image);
         for I in 1 .. M.Count loop
            declare
               P : constant Tables.Signature := M.Items (I);
               F : constant Tables.Formal := M.Parameters (I);
            begin
               pragma Assert (P.Count = 1 and P.Formal_First = I);
               pragma Assert (P.Effects = Tables.No_Effects);
               pragma Assert (Tables.Lookup (S, M, P.First, P.After) = I);
               Rebuilt := Tables.Append (Tables.Append_Formal (Rebuilt, F), P);
               Ada.Text_IO.Put_Line ("item" & P.First'Image & P.After'Image & " " &
                 S (P.First .. P.After - 1) & F.First'Image & F.After'Image & " " &
                 S (F.First .. F.After - 1) & " " & F.Mode'Image & " " & F.Kind'Image &
                 F.Bounds.Lower'Image & F.Bounds.Upper'Image & F.Type_Id'Image);
            end;
         end loop;
         pragma Assert (M = Rebuilt);
      else
         pragma Assert (M = Tables.Empty_Metadata);
         Ada.Text_IO.Put_Line ("rejected empty");
      end if;
   end Check;

   File : IO.File_Type;
begin
   Ada.Text_IO.Put_Line ("limits" & Silver_Profile.Max_Source_Length'Image &
     Silver_Profile.Fixture_Max_Length'Image & Tables.Max_Procedures'Image &
     Tables.Max_Formals'Image);
   IO.Open (File, IO.In_File, Ada.Command_Line.Argument (1));
   declare
      S : String (1 .. Natural (IO.Size (File)));
   begin
      String'Read (IO.Stream (File), S);
      pragma Assert (IO.End_Of_File (File));
      Check (S);
   end;
   IO.Close (File);
end Storage_Test;
