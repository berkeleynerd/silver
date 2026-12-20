--  Exercise physical text and decoded length independently of grammar admission.
with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Silver_Output_Lexical; use Silver_Output_Lexical;

procedure Literals is
   Q : constant Character := '"';
   A : constant String (1 .. Capacity_Value'Last) := (others => 'A');
   Initial : constant Boolean := Ada.Command_Line.Argument (1) = "initial";

   procedure Try
     (Label, Text : String; Expected : Integer; Overflow : Boolean := False;
      Start : Cursor := 1)
   is
      Next : Cursor := Start;
      Matched : Boolean;
      Count : Capacity_Value;
   begin
      begin
         Match_Sized_Literal (Text, Next, Matched, Count);
      exception
         when E : Constraint_Error =>
            if not (Initial and Overflow) then raise; end if;
            Ada.Text_IO.Put_Line (Label & " " & Ada.Exceptions.Exception_Information (E));
            return;
      end;
      pragma Assert (not (Initial and Overflow));
      pragma Assert (Next <= Text'Last + 1 and Matched = (Expected >= 0));
      if Matched then
         pragma Assert (Next = Text'Last + 1 and Count = Expected);
      end if;
      Ada.Text_IO.Put_Line (Label & " matched=" & Matched'Image & " decoded=" & Count'Image);
   end Try;
begin
   Try ("empty", Q & Q, 0);
   Try ("one escape", Q & Q & Q & Q, 1);
   Try ("last byte", A & Q & Q, 0, Start => 4097);
   Try ("ordinary", Q & A & Q, 4096);
   Try ("escaped", Q & A (1 .. 4095) & Q & Q & Q, 4096);
   Try ("ends in bracket", Q & A (1 .. 4095) & '[' & Q & 'x', -1);
   Try ("unterminated", Q & A, -1);
   Try ("tab", Q & ASCII.HT & Q, -1);
   Try ("ordinary over", Q & A & 'B' & Q, -1, True);
   Try ("escaped over", Q & A & Q & Q & Q, -1, True);
   Try ("unterminated over", Q & A & 'C', -1, True);
   Try ("guard", Q & A & A (1 .. 167) & Q, -1, True);
end Literals;
