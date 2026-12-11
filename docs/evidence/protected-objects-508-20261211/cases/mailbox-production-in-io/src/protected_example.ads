package Protected_Example is
   pragma SPARK_Mode (On);
   protected Mailbox is
      procedure Put (Item : in Integer);
      procedure Clear;
      function Read return Integer;
      function Is_Full return Boolean;
   private
      Value : Integer := 0;
      Full : Boolean := False;
   end Mailbox;
   procedure Store (Item : in Integer);
   procedure Snapshot (Result : out Integer; Occupied : out Boolean);
end Protected_Example;
