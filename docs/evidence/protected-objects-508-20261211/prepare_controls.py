from pathlib import Path
import shutil

root = Path(__file__).resolve().parent
counter = root / 'cases/counter-ravenscar-io'

def clone(name, source=counter):
    case = root / 'cases' / name
    shutil.copytree(source / 'src', case / 'src', dirs_exist_ok=True)
    for filename in ('probe.gpr', 'ravenscar.adc'):
        shutil.copyfile(source / filename, case / filename)
    return case

case = clone('singleton-ravenscar-io')
(case/'src/protected_example.ads').write_text('''package Protected_Example is
   pragma SPARK_Mode (On);
   protected Singleton is
      procedure Set (Item : Integer);
      function Get return Integer;
   private
      Value : Integer := 0;
   end Singleton;
   procedure Store (Item : Integer);
   procedure Snapshot (Result : out Integer);
end Protected_Example;
''')
(case/'src/protected_example.adb').write_text('''package body Protected_Example is
   pragma SPARK_Mode (On);
   protected body Singleton is
      procedure Set (Item : Integer) is
      begin
         Value := Item;
      end Set;
      function Get return Integer is
      begin
         return Value;
      end Get;
   end Singleton;
   procedure Store (Item : Integer) is
   begin
      Singleton.Set (Item);
   end Store;
   procedure Snapshot (Result : out Integer) is
   begin
      Result := Singleton.Get;
   end Snapshot;
end Protected_Example;
''')
(case/'src/main.adb').write_text('''with Protected_Example, Silver_IO;
procedure Main is
   pragma SPARK_Mode (On);
   Result : Integer := 0;
begin
   Result := Protected_Example.Singleton.Get;
   Silver_IO.Put_Line (Integer'Image (Result));
   Protected_Example.Store (42);
   Protected_Example.Snapshot (Result);
   Silver_IO.Put_Line (Integer'Image (Result));
   Protected_Example.Singleton.Set (Integer'First);
   Result := Protected_Example.Singleton.Get;
   Silver_IO.Put_Line (Integer'Image (Result));
end Main;
''')

case = clone('private-access-control')
p = case/'src/main.adb'
p.write_text(p.read_text().replace('Protected_Example.Counter.Increment;', 'Protected_Example.Counter.Value := 7;'))

case = clone('function-mutation-control')
p = case/'src/protected_example.adb'
p.write_text(p.read_text().replace('         return Value;', '         Value := 0;\n         return Value;'))

case = clone('nested-getter-control')
p = case/'src/main.adb'
p.write_text(p.read_text().replace('   Silver_IO.Put_Line (Integer\'Image (Result));', '   Silver_IO.Put_Line (Integer\'Image (Protected_Example.Counter.Read));', 1))

case = clone('blocking-call-control')
p = case/'src/protected_example.adb'
p.write_text('with Silver_IO;\n' + p.read_text().replace('      begin\n         if Value < 100 then', '      begin\n         Silver_IO.Put_Line ("inside protected action");\n         if Value < 100 then', 1))

case = clone('low-ceiling-control')
p = case/'src/protected_example.ads'
p.write_text(p.read_text().replace('protected Counter is', 'protected Counter with Priority => 0 is'))

case = clone('indirect-blocking-control')
p = case/'probe.gpr'
p.write_text(p.read_text().replace('   package Compiler is', '''   package Naming is
      for Body ("Main") use "main.adb" at 1;
      for Spec ("Protected_Example") use "protected_example.ads" at 1;
      for Body ("Protected_Example") use "protected_example.adb" at 1;
   end Naming;
   package Compiler is'''))
p = case/'src/protected_example.ads'
p.write_text(p.read_text().replace('   protected Counter is', '   procedure Emit;\n   protected Counter is'))
p = case/'src/protected_example.adb'
p.write_text('with Silver_IO;\n' + p.read_text().replace('   protected body Counter is', '''   procedure Emit is
   begin
      Silver_IO.Put_Line ("indirect output");
   end Emit;
   protected body Counter is''').replace('      begin\n         if Value < 100 then', '      begin\n         Emit;\n         if Value < 100 then', 1))
