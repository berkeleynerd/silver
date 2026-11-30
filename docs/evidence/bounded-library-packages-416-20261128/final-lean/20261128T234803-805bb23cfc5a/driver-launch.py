from datetime import datetime, timezone
from hashlib import file_digest
from pathlib import Path
import gzip
import json
import os
import subprocess
import sys

root = Path.cwd().resolve()
out = root / 'tmp/final-package-driver'
previous = root / 'docs/evidence/bounded-library-packages-416-20261128/final-lean/20261128T233215-68b7e22ab5dd'
events = [json.loads(line) for line in gzip.decompress((previous / 'events.jsonl.gz').read_bytes()).decode().splitlines()]
inputs = next(event['inputs'] for event in events if event['event'] == 'started')

def digest(path):
    with path.open('rb') as stream:
        return file_digest(stream, 'sha256').hexdigest()

def utc():
    return datetime.now(timezone.utc).isoformat()

for kind in ('sources', 'tools'):
    assert all((root / name).is_file() and digest(root / name) == expected
               for name, expected in inputs[kind].items()), kind
status = json.loads(subprocess.check_output([sys.executable, 'scripts/dev.py', 'runs', 'status', '--limit', '2']))
assert not any(run['active'] and str(root / '.silver/linux-x86_64/proof') in run['resources']
               for run in status['runs'])
assert status['available_cpus'] - status['reserved_workers'] >= 3
command = [sys.executable, 'scripts/check_lean.py', '--task', '#416',
           '--memory-mb', '16384', '--workers', '3', '--resource-reason',
           'Limit dense proof concurrency to three 16 GiB processes with about 60 GiB available; managed worker grant uses CPUs 0-2; native validation is serialized']
for target in ('ApplicationPackageDeclarationsSourceChecks', 'ApplicationPackageSpellingSourceChecks',
               'ApplicationPackageSourceActual', 'ApplicationPackageOriginalSourceAssurance',
               'PredicateCorrespondence', 'PredicateExamples'):
    command += ['--target', 'Silver.' + target]
launch = {'utc': utc(), 'command': command,
          'implementation_commit': subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
          'previous_interrupted_run': '20261128T233215-68b7e22ab5dd',
          'verified_sources': len(inputs['sources']), 'verified_tools': len(inputs['tools']),
          'launch_affinity_before_managed_grant': sorted(os.sched_getaffinity(0)),
          'memory_before_launch': {line.split(':')[0]: line.split(':')[1].strip()
                                   for line in Path('/proc/meminfo').read_text().splitlines()
                                   if line.startswith(('MemTotal:', 'MemAvailable:', 'SwapTotal:'))},
          'reserved_workers_before_launch': status['reserved_workers']}
with (out / 'launch.json').open('x') as stream:
    json.dump(launch, stream, indent=2)
    stream.write('\n')
with (out / 'outer.log').open('xb') as stream:
    result = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT)
with (out / 'outer-exit.json').open('x') as stream:
    json.dump({'utc': utc(), 'returncode': result.returncode}, stream, indent=2)
    stream.write('\n')
raise SystemExit(result.returncode)
