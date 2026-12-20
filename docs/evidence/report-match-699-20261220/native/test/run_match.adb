--  Test adapter only. Feed binary fixtures and explicit spans to Spelling.
with Ada.Command_Line; use Ada.Command_Line;
with Ada.Streams.Stream_IO;
with Ada.Text_IO;
with Spelling;

procedure Run_Match is
   package IO renames Ada.Streams.Stream_IO;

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
begin
   pragma Assert (Argument_Count = 8);
   Ada.Text_IO.Put_Line
     (if Spelling.Matches (Bytes (Argument (1)), Bytes (Argument (2)),
                           N (3), (N (4), (N (5), N (6))), (N (7), N (8)))
      then "accepted" else "rejected");
end Run_Match;
