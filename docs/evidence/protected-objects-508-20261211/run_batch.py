from pathlib import Path
import subprocess
import sys

root=Path(__file__).resolve().parent
selected = [('counter-production-io','build'), ('mailbox-production-io','proof'),
            ('mailbox-production-io','build'), ('singleton-production-io','proof'),
            ('singleton-production-io','build'), ('private-access-control','proof'),
            ('function-mutation-control','proof'), ('nested-getter-control','proof'),
            ('blocking-call-control','proof'), ('low-ceiling-control','proof'),
            ('low-ceiling-control','build')]
for name, phase in selected:
    result=subprocess.run([sys.executable,str(root/'run_probe.py'),name,phase],capture_output=True,text=True)
    print(f'{name} {phase}: launcher exit {result.returncode}',flush=True)
    print(result.stdout[-700:],flush=True)
    if result.stderr:
        print(result.stderr,flush=True)
