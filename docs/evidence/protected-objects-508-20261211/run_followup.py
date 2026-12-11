from pathlib import Path
import json
import re
import subprocess
import sys
import time

root=Path(__file__).resolve().parent
for name, phase in [('mailbox-production-in-io','proof'), ('mailbox-production-in-io','build'),
                    ('singleton-production-in-io','proof'), ('singleton-production-in-io','build'),
                    ('indirect-blocking-control','proof')]:
 result=subprocess.run([sys.executable,str(root/'run_probe.py'),name,phase],capture_output=True,text=True)
 print(f'{name} {phase}: launcher exit {result.returncode}',flush=True)
 print(result.stdout[-700:],flush=True)
 if result.stderr:print(result.stderr,flush=True)

installed=Path('/home/canto/src/github.com/berkeleynerd/silver/tmp/named-array-parameters-410')
command=['taskset','-c','0-3','python3','scripts/dev.py','tool','--task','#508',
         '--jobs','4','--workspace',str(root/'cases'),'--input',str(root/'execute.py')]
for p in sorted((root/'cases').glob('*/out/bin/native/main')):
 command+=['--input',str(p)]
command+=['--','python3',str(root/'execute.py')]
started=time.time()
result=subprocess.run(command,cwd=installed,capture_output=True,text=True)
print(result.stdout,flush=True)
if result.stderr:print(result.stderr,flush=True)
record={'case':'observable-examples','phase':'execute','returncode':result.returncode,
        'duration_seconds':time.time()-started,'launcher_command':command,
        'run_id':re.search(r'Managed run: (\S+)',result.stdout).group(1) if 'Managed run:' in result.stdout else None}
(root/'launcher/execution.json').write_text(json.dumps(record,indent=2)+'\n')
(root/'launcher/execution.log').write_text(result.stdout+result.stderr)
assert result.returncode==0
