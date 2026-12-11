from pathlib import Path
import json
import re
import subprocess
import sys
import time

root = Path(__file__).resolve().parent
installed = Path('/home/canto/src/github.com/berkeleynerd/silver/tmp/named-array-parameters-410')
case = root / 'cases' / sys.argv[1]
phase = sys.argv[2]
inputs = [case / 'probe.gpr', *case.glob('*.adc'), *sorted((case / 'src').glob('*.ad?'))]
if '../../runtime' in (case / 'probe.gpr').read_text():
    inputs += sorted((root / 'runtime').glob('*.ad?'))
command = ['taskset', '-c', '0-3', 'python3', 'scripts/dev.py', 'tool', '--task', '#508',
           '--jobs', '4', '--resource-reason', "host's eight-CPU allocation; producer subthread reserved four workers",
           '--workspace', str(case / 'out')]
for path in inputs:
    command += ['--input', str(path)]
if phase == 'proof':
    prover = str(installed / '.silver/linux-x86_64/image-tools/bin/gnatprove') if '-production-' in case.name else 'gnatprove'
    forwarded = [prover, '-P', str(case / 'probe.gpr'), '--subdirs=explore/application',
                 '-U', '--mode=all', '--report=all', '--warnings=continue', '--checks-as-errors=on',
                 '--level=2', '--prover=cvc5,z3,altergo', '--steps=100000', '--timeout=0',
                 '--memlimit=1000', '--no-loop-unrolling', '--no-inlining', '-v']
elif phase == 'build':
    forwarded = ['gprbuild', '-P', str(case / 'probe.gpr'), '--subdirs=native', '-p', '-v',
                 '-cargs:Ada', '-gnatdM', '-gargs']
else:
    raise SystemExit('phase must be proof or build')
command += ['--', *forwarded]
print(f'Running {case.name} {phase}', flush=True)
started = time.time()
result = subprocess.run(command, cwd=installed, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
record = {'case':case.name, 'phase':phase, 'returncode':result.returncode,
          'duration_seconds':time.time()-started, 'launcher_command':command,
          'run_id':re.search(r'Managed run: (\S+)', result.stdout).group(1) if 'Managed run:' in result.stdout else None}
(root / 'launcher').mkdir(exist_ok=True)
(root / 'launcher' / f'{case.name}-{phase}-{record["run_id"]}.log').write_text(result.stdout)
(root / 'launcher' / f'{case.name}-{phase}-{record["run_id"]}.json').write_text(json.dumps(record, indent=2)+'\n')
print(json.dumps(record, indent=2), flush=True)
print(result.stdout[-5000:], flush=True)
