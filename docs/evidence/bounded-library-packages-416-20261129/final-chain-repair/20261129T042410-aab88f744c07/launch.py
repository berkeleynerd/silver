"""Durable complete Lean/provenance run after accepted #430/#431 delta review."""
from datetime import datetime, timezone
from hashlib import file_digest
from pathlib import Path
import json
import os
import subprocess
import sys

root = Path.cwd().resolve()
out = root / 'tmp/ordered-elaboration-430/complete-gate-2'
expected = json.loads((out / 'expected-inputs.json').read_text())
review = json.loads((out / 'accepted-review.json').read_text())
assert review['implementation_commit'] == expected['implementation_commit']
assert review['disposition'] == 'accepted_deltas_with_focused_success'
assert not (out / 'launch.json').exists(), 'Retain and inspect the previous launch before another invocation'

for kind in ('sources', 'tools'):
    for name, checksum in expected[kind].items():
        with (root / name).open('rb') as stream:
            assert file_digest(stream, 'sha256').hexdigest() == checksum, name
assert expected['sources']['src/silver_package_bindings.adb'] == (
    '3d8b88c03e6f935ee3502bb62cce32f917dd78b9e393f7ffb61c25c972b82b2f')
status = json.loads(subprocess.check_output(
    [sys.executable, 'scripts/dev.py', 'runs', 'status', '--limit', '1']))
assert status['reserved_workers'] == 0 and not any(run['active'] for run in status['runs'])
assert not status['diagnostics_required'], status['diagnostics_required']

memory = {line.split(':')[0]: line.split(':')[1].strip()
          for line in Path('/proc/meminfo').read_text().splitlines()
          if line.startswith(('MemTotal:', 'MemAvailable:', 'SwapTotal:'))}
available_mib = int(memory['MemAvailable'].split()[0]) // 1024
per_process_mib = 16384
built = root / '.silver/linux-x86_64/proof/.lake/build/lib/lean/Silver'
missing = sorted(path.stem for path in (root / 'proof/Silver').glob('*.lean')
                 if not (built / (path.stem + '.olean')).is_file())
assert set(missing) <= {'Audit'}, missing
command = [sys.executable, 'scripts/check_lean.py', '--task', '#416',
           '--provenance', '--memory-mb', str(per_process_mib)]
workers = status['available_cpus']
resource_reason = ''
allocation_choice = ('Automatic available CPUs: all handwritten source objects including the '
                     'focused-reviewed fixture are cached; only the complete audit object is absent. '
                     'Cache existence is not validation; Lake still checks dependencies, followed '
                     'by the fresh full audit and provenance stability checks. Native work is serialized.')

launch = {'utc': datetime.now(timezone.utc).isoformat(), 'command': command,
          'implementation_commit': expected['implementation_commit'],
          'actual_head': subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
          'review': review, 'focused_consumer_run': expected['focused_consumer_run'],
          'captured_source_count_rechecked': len(expected['sources']),
          'captured_tool_count_rechecked': len(expected['tools']),
          'reserved_workers_before_launch': status['reserved_workers'],
          'available_cpus': status['available_cpus'],
          'launch_affinity': sorted(os.sched_getaffinity(0)),
          'memory_before_launch': memory, 'missing_olean_files': missing, 'allocation_choice': allocation_choice,
          'selected_workers': workers, 'resource_reason': resource_reason,
          'scope': 'Complete project, fresh module/axiom audit and provenance; cached build, no clean or replay.'}
with (out / 'launch.json').open('x') as stream:
    json.dump(launch, stream, indent=2)
    stream.write('\n')
with (out / 'outer.log').open('xb') as stream:
    result = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT)
with (out / 'outer-exit.json').open('x') as stream:
    json.dump({'utc': datetime.now(timezone.utc).isoformat(), 'returncode': result.returncode}, stream, indent=2)
    stream.write('\n')
raise SystemExit(result.returncode)
