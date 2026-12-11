from pathlib import Path
import shutil

root = Path(__file__).resolve().parent
repo = root.parents[2]
(root / 'runtime').mkdir(exist_ok=True)
for name in ('silver_io.ads', 'silver_io.adb', 'silver_output_libc.ads',
             'silver_arguments.ads', 'silver_arguments.adb', 'silver_runtime.ads'):
    shutil.copyfile(repo / 'src' / name, root / 'runtime' / name)
(root / '.gitignore').write_text('**/out/\n__pycache__/\n')

sources = {
'counter': {
'protected_example.ads': '''package Protected_Example is
   pragma SPARK_Mode (On);
   protected Counter is
      procedure Increment;
      function Read return Integer;
   private
      Value : Integer range 0 .. 100 := 0;
   end Counter;
   procedure Step;
   procedure Snapshot (Result : out Integer);
end Protected_Example;
''',
'protected_example.adb': '''package body Protected_Example is
   pragma SPARK_Mode (On);
   protected body Counter is
      procedure Increment is
      begin
         if Value < 100 then
            Value := (Value + 1);
         end if;
      end Increment;
      function Read return Integer is
      begin
         return Value;
      end Read;
   end Counter;
   procedure Step is
   begin
      Counter.Increment;
   end Step;
   procedure Snapshot (Result : out Integer) is
   begin
      Result := Counter.Read;
   end Snapshot;
end Protected_Example;
''',
'main.adb': '''with Protected_Example, Silver_IO;
procedure Main is
   pragma SPARK_Mode (On);
   Result : Integer := 0;
begin
   Result := Protected_Example.Counter.Read;
   Silver_IO.Put_Line (Integer'Image (Result));
   for I in 1 .. 105 loop
      Protected_Example.Step;
   end loop;
   Protected_Example.Snapshot (Result);
   Silver_IO.Put_Line (Integer'Image (Result));
   Protected_Example.Counter.Increment;
   Result := Protected_Example.Counter.Read;
   Silver_IO.Put_Line (Integer'Image (Result));
end Main;
''',
},
'mailbox': {
'protected_example.ads': '''package Protected_Example is
   pragma SPARK_Mode (On);
   protected Mailbox is
      procedure Put (Item : Integer);
      procedure Clear;
      function Read return Integer;
      function Is_Full return Boolean;
   private
      Value : Integer := 0;
      Full : Boolean := False;
   end Mailbox;
   procedure Store (Item : Integer);
   procedure Snapshot (Result : out Integer; Occupied : out Boolean);
end Protected_Example;
''',
'protected_example.adb': '''package body Protected_Example is
   pragma SPARK_Mode (On);
   protected body Mailbox is
      procedure Put (Item : Integer) is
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
   procedure Store (Item : Integer) is
   begin
      Mailbox.Put (Item);
   end Store;
   procedure Snapshot (Result : out Integer; Occupied : out Boolean) is
   begin
      Result := Mailbox.Read;
      Occupied := Mailbox.Is_Full;
   end Snapshot;
end Protected_Example;
''',
'main.adb': '''with Protected_Example, Silver_IO;
procedure Main is
   pragma SPARK_Mode (On);
   Result : Integer := 0;
   Occupied : Boolean := False;
begin
   Protected_Example.Snapshot (Result, Occupied);
   Silver_IO.Put_Line (Integer'Image (Result));
   Silver_IO.Put_Line (Boolean'Image (Occupied));
   Protected_Example.Store (Integer'Last);
   Protected_Example.Mailbox.Put (Integer'First);
   Protected_Example.Snapshot (Result, Occupied);
   Silver_IO.Put_Line (Integer'Image (Result));
   Silver_IO.Put_Line (Boolean'Image (Occupied));
   Protected_Example.Mailbox.Clear;
   Protected_Example.Snapshot (Result, Occupied);
   Silver_IO.Put_Line (Integer'Image (Result));
   Silver_IO.Put_Line (Boolean'Image (Occupied));
   Protected_Example.Store (Integer'First);
   Result := Protected_Example.Mailbox.Read;
   Occupied := Protected_Example.Mailbox.Is_Full;
   Silver_IO.Put_Line (Integer'Image (Result));
   Silver_IO.Put_Line (Boolean'Image (Occupied));
end Main;
''',
}}
for base, units in sources.items():
    name = base + '-ravenscar-io'
    case = root / 'cases' / name
    (case / 'src').mkdir(parents=True, exist_ok=True)
    for filename, source in units.items():
        (case / 'src' / filename).write_text(source)
    (case / 'ravenscar.adc').write_text('pragma Profile (Ravenscar);\npragma Partition_Elaboration_Policy (Sequential);\n')
    (case / 'probe.gpr').write_text('''project Probe is
   for Languages use ("Ada");
   for Source_Dirs use ("src", "../../runtime");
   for Source_Files use ("main.adb", "protected_example.ads", "protected_example.adb",
      "silver_io.ads", "silver_io.adb", "silver_output_libc.ads",
      "silver_arguments.ads", "silver_arguments.adb", "silver_runtime.ads");
   for Object_Dir use "out/obj";
   for Exec_Dir use "out/bin";
   for Main use ("main.adb");
   package Builder is
      for Global_Configuration_Pragmas use "ravenscar.adc";
   end Builder;
   package Compiler is
      for Default_Switches ("Ada") use ("-gnat2022", "-gnata", "-gnato");
   end Compiler;
end Probe;
''')
