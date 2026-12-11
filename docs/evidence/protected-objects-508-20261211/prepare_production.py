from pathlib import Path
import shutil

root = Path(__file__).resolve().parent
naming = '''   package Naming is
      for Body ("Main") use "main.adb" at 1;
      for Spec ("Protected_Example") use "protected_example.ads" at 1;
      for Body ("Protected_Example") use "protected_example.adb" at 1;
   end Naming;
'''
for base in ('counter', 'mailbox', 'singleton'):
    source = root/'cases'/f'{base}-ravenscar-io'
    case = root/'cases'/f'{base}-production-io'
    shutil.copytree(source/'src', case/'src', dirs_exist_ok=True)
    shutil.copyfile(source/'ravenscar.adc',case/'ravenscar.adc')
    (case/'probe.gpr').write_text((source/'probe.gpr').read_text().replace('   package Compiler is', naming+'   package Compiler is'))
    if base == 'mailbox':
        p=case/'src/main.adb'
        p.write_text(p.read_text().replace("   Silver_IO.Put_Line (Boolean'Image (Occupied));", '''   if Occupied then
      Silver_IO.Put_Line ("TRUE");
   else
      Silver_IO.Put_Line ("FALSE");
   end if;'''))
for base in ('mailbox', 'singleton'):
    source=root/'cases'/f'{base}-production-io'
    case=root/'cases'/f'{base}-production-in-io'
    shutil.copytree(source/'src',case/'src',dirs_exist_ok=True)
    for name in ('probe.gpr','ravenscar.adc'):
        shutil.copyfile(source/name,case/name)
    for p in (case/'src').glob('*.ad?'):
        p.write_text(p.read_text().replace('Item : Integer','Item : in Integer').replace("Integer'Last",'2147483647').replace("Integer'First",'-2147483648'))
