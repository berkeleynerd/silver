"""Research inputs only. Emit ordinary annotation-free SPARK library units."""
from pathlib import Path

GPR = """project Probe is
   for Languages use ("Ada");
   for Source_Dirs use ("src");
   for Object_Dir use "obj";
   package Compiler is
      for Default_Switches ("Ada") use ("-gnat2022", "-gnata", "-gnato");
   end Compiler;
end Probe;
"""
KINDS = ('Chat', 'Pickup')


def header(kind):
    args = 'Sender, Reader, Pending' if kind == 'Chat' else 'Player, Holder, Score'
    return f'function {kind} (Place, {args} : Integer) return Integer'


def clause(kind, i, edit):
    if kind == 'Chat':
        return f"""         when {i} =>
            if Sender in 1 .. 2 and then Reader in 1 .. 2 and then Sender /= Reader
              and then Pending in 0 .. {i + 3} then
               return Pending + 1;
            end if;
"""
    reward = i + int(i == 1 and edit == 'private')
    return f"""         when {i} =>
            if Player in 1 .. 2 and then Holder = 0
              and then Score in 0 .. {10000 - reward} then
               return Score + {reward};
            end if;
"""


def sources(n, parts, edit='base', packed=False):
    assert n % parts == 0 and n > 0 and n < 9999 and edit in ('base', 'private')
    width = n // parts
    result = {}
    units = [f'Rules_{i:03}' for i in range(1, parts + 1)]
    for index, unit in enumerate(units + ['Dispatch']):
        top = unit == 'Dispatch'
        spec = f'package {unit} is\n   pragma SPARK_Mode (On);\n'
        body = ''.join(f'with {name};\n' for name in units) if top else ''
        body += f'package body {unit} is\n   pragma SPARK_Mode (On);\n'
        for kind in KINDS:
            spec += '   ' + header(kind) + ';\n'
            body += '   ' + header(kind) + ' is\n'
            if top:
                body += '      Value : Integer;\n'
            body += '   begin\n      case Place is\n'
            if top:
                args = 'Sender, Reader, Pending' if kind == 'Chat' else 'Player, Holder, Score'
                for j, target in enumerate(units):
                    body += (f'         when {1 + width * j} .. {width * (j + 1)} =>\n'
                             f'            Value := {target}.{kind} (Place, {args});\n')
                body += '''         when others => return 0;
      end case;
      if Value in 0 .. 10000 then
         return Value + 1;
      end if;
      return 0;
'''
            else:
                for i in range(1 + width * index, 1 + width * (index + 1)):
                    body += clause(kind, i, edit)
                body += '         when others => null;\n      end case;\n      return -1;\n'
            body += f'   end {kind};\n'
        for suffix, data in [('ads', spec), ('adb', body)]:
            result[unit.lower() + '.' + suffix] = (data + f'end {unit};\n').encode('ascii')
    if packed:
        packed_files = {}
        for ext in ('ads', 'adb'):
            dest = 'rules_001.' + ext
            lines = result[dest].decode().splitlines(keepends=True)[:2]
            for i, unit in enumerate(units, 1):
                for line in result[unit.lower() + '.' + ext].decode().splitlines(keepends=True)[2:-1]:
                    for kind in KINDS:
                        line = line.replace(kind, f'{kind}_{i:03}')
                    lines.append(line)
            packed_files[dest] = (''.join(lines) + 'end Rules_001;\n').encode()
        text = result['dispatch.adb'].decode()
        for i, unit in enumerate(units, 1):
            if i > 1:
                text = text.replace(f'with {unit};\n', '')
            for kind in KINDS:
                text = text.replace(f'{unit}.{kind} ', f'Rules_001.{kind}_{i:03} ')
        return {**packed_files, 'dispatch.ads': result['dispatch.ads'], 'dispatch.adb': text.encode()}
    return result


def emit(root, n, parts, edit='base', packed=False):
    src = root / 'src'
    src.mkdir(parents=True, exist_ok=True)
    (root / 'probe.gpr').write_bytes(GPR.encode('ascii'))
    for name, data in sources(n, parts, edit, packed).items():
        if not (src / name).exists() or (src / name).read_bytes() != data:
            (src / name).write_bytes(data)


if __name__ == '__main__':
    import sys
    emit(Path(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4] if len(sys.argv) > 4 else 'base', 'packed' in sys.argv[5:])
