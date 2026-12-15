package body Protected_Example is
   pragma SPARK_Mode (On);
   protected body Mailbox is
      procedure Put (Item : in Integer) is
      begin
         if not Full then
            Value := Item;
            Full := True;
         end if;
      end Put;
      procedure Clear is
      begin
         Value := 0;
         Full := False;
      end Clear;
      function Read return Integer is
      begin
         return Value;
      end Read;
      function Is_Full return Boolean is
      begin
         return Full;
      end Is_Full;
   end Mailbox;
   procedure Store (Item : in Integer) is
   begin
      Mailbox.Put (Item);
   end Store;
   procedure Snapshot (Result : out Integer; Occupied : out Boolean) is
   begin
      Result := Mailbox.Read;
      Occupied := Mailbox.Is_Full;
   end Snapshot;
end Protected_Example;
