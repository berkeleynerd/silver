from datetime import datetime, timezone
from hashlib import file_digest
from pathlib import Path
import json
import os
import subprocess
import sys

root = Path.cwd().resolve()
out = root / 'tmp/ordered-elaboration-430/helper-gate-1'
record = json.loads((root / 'docs/evidence/bounded-library-packages-416-20261129/final-chain-repair/guarded-application.json').read_text())
for item in record['files']:
    with (root / item['path']).open('rb') as stream:
        assert file_digest(stream, 'sha256').hexdigest() == item['after_sha256'], item['path']
status = json.loads(subprocess.check_output([sys.executable, 'scripts/dev.py', 'runs', 'status', '--limit', '1']))
assert status['reserved_workers'] == 0 and not any(run['active'] for run in status['runs'])
command = [sys.executable, 'scripts/check_lean.py', '--task', '#416', '--memory-mb', '16384']
for target in ('ApplicationPackageOriginalElaborationStore', 'ApplicationStringBoundsExecution',
               'ApplicationStringBoundsPaths', 'ApplicationStringBoundsSafety', 'ApplicationPackageMainStringBounds'):
    command += ['--target', 'Silver.' + target]
launch = {'utc': datetime.now(timezone.utc).isoformat(), 'command': command,
          'implementation_base_commit': subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
          'guarded_uncommitted_changes': record['files'],
          'launch_affinity': sorted(os.sched_getaffinity(0)),
          'reserved_workers_before_launch': status['reserved_workers'],
          'allocation_choice': 'Automatic available CPUs for focused mathematical helper contracts; prior dense unchanged source candidates are cached.',
          'memory_before_launch': {line.split(':')[0]: line.split(':')[1].strip()
                                  for line in Path('/proc/meminfo').read_text().splitlines()
                                  if line.startswith(('MemTotal:', 'MemAvailable:', 'SwapTotal:'))}}
with (out / 'launch.json').open('x') as stream:
    json.dump(launch, stream, indent=2)
    stream.write('\n')
with (out / 'outer.log').open('xb') as stream:
    result = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT)
with (out / 'outer-exit.json').open('x') as stream:
    json.dump({'utc': datetime.now(timezone.utc).isoformat(), 'returncode': result.returncode}, stream, indent=2)
    stream.write('\n')
raise SystemExit(result.returncode)
