from pathlib import Path
import collections
import datetime
import gzip
import hashlib
import json
import re
import shutil
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent
FULL = ROOT / '.silver/linux-x86_64/delivery-416-20261129'
DEST = ROOT / 'docs/evidence/bounded-library-packages-416-20261129/certificate-fixture-repair'
DEST.mkdir(parents=True, exist_ok=True)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def write(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')

outer = json.loads((OUT / 'outer-exit.json').read_text())
assert outer['returncode'] == 0 and outer['reserved_workers_at_terminal'] == 0
log = (OUT / 'outer.log').read_text()
assert '\nOK\n' in log and not re.search(r'^(FAIL|ERROR):', log, re.MULTILINE)
assert not re.search(r'\.\.\. skipped', log)
run_id = re.search(r'^Managed run: (\S+)', log, re.MULTILINE).group(1)
inventory = json.loads((OUT / 'test-inventory.json').read_text())
focused_ids = [match.group(2) for match in re.finditer(r'^(test_\w+) \(([^)]+)\)', log, re.MULTILINE)]
assert collections.Counter(focused_ids) == collections.Counter(inventory['focused_test_ids'])
assert len(focused_ids) == 17
full_summary = json.loads((FULL / 'terminal-summary.json').read_text())
assert full_summary['actual_unittest_count'] == 817 and len(full_summary['failure_headers']) == 1
assert not full_summary['missing_expected_ids'] and not full_summary['unexpected_ids']
failed_id = 'test_lean_source.NativeCertificateTests.test_generated_certificates_and_witnesses_remain_kernel_checked'
assert failed_id in full_summary['failure_headers'][0] and failed_id in focused_ids
expected_full_packet_sha = '227c2165288302e4ca340b80630aed1d054c4ff842e0eb959d9529069cf353ab'
assert digest(FULL / 'run-packet.tar.gz') == expected_full_packet_sha
packet_members = json.loads((FULL / 'retained-files.json').read_text())
with tarfile.open(FULL / 'run-packet.tar.gz', 'r:gz') as archive:
    for member in packet_members:
        data = archive.extractfile(member['name']).read()
        assert len(data) == member['bytes'] and hashlib.sha256(data).hexdigest() == member['sha256']
all_ids = inventory['all_test_ids']
coverage = [{'test_id': name, 'normalized_id': name.removeprefix('tests.'),
             'result': 'passed', 'evidence_kind': 'fresh affected-file pass' if name in focused_ids else 'retained full-suite pass',
             'run_id': run_id if name in focused_ids else '20261129T131503-f46328209465'}
            for name in all_ids]
assert len(coverage) == 817 and len({row['normalized_id'] for row in coverage}) == 808
write(OUT / 'composed-test-coverage.json', coverage)
status = json.loads((OUT / 'managed-status-after.json').read_text())
registry = Path(status['registry'])
managed = registry / 'runs' / run_id
events = [json.loads(line) for line in (managed / 'events.jsonl').read_text().splitlines()]
start = next(row for row in events if row['event'] == 'started')
finish = next(row for row in reversed(events) if row['event'] == 'finished')
phase = next(row for row in reversed(events) if row['event'] == 'phase-end' and row['phase'] == 'test')
assert finish['outcome'] == 'success' and phase['returncode'] == 0
summary = {
    'utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'review_base_commit': 'd8b1a6140ddd0e90fc84b1d8fea9ab2dea285aff',
    'only_changed_validation_input': 'tests/test_lean_source.py',
    'test_file_sha256': digest(ROOT / 'tests/test_lean_source.py'),
    'change': 'Both test-only _RFL_TOKEN_LIMIT mocks change from 0 to 1; explanatory comment only otherwise',
    'original_full_run_id': '20261129T131503-f46328209465',
    'original_full_run_status': 'failed: one ZeroDivisionError; all other 816 tests passed',
    'original_full_packet_sha256': expected_full_packet_sha,
    'original_full_packet_members_verified': len(packet_members),
    'focused_run_id': run_id, 'focused_status': 'passed', 'focused_tests': 17,
    'focused_unittest_seconds': float(re.search(r'^Ran 17 tests in ([\d.]+)s$', log, re.MULTILINE).group(1)),
    'actual_outer_exit': outer, 'managed_start': start, 'managed_test_phase': phase, 'managed_finish': finish,
    'literal_inventory': 817, 'normalized_inventory': 808,
    'fresh_pass_ids': 17, 'reused_pass_ids': 800,
    'uncovered_or_failing_ids': [], 'manifest_programs_reused': 95, 'manifest_cases_reused': 158,
    'source_proof_script_changes': [],
    'complete_native_and_lean_source_tool_applicability_preserved': True,
    'selected_model': 'gpt-6.1-sol', 'selected_effort': 'xhigh',
    'runtime_model_effort': 'Inherited live settings; independent runtime telemetry unavailable',
    'elapsed_task_seconds_since_resumed': None,
    'token_and_cost_evidence': 'Unavailable', 'harness_goal': None, 'cli_memory_updated': False,
    'independent_reuse_acceptance': 'Owned by separate delivery reconciliation review; not asserted by this implementation packet'}
write(OUT / 'terminal-summary.json', summary)
compressed = {'managed-status-before.json', 'managed-status-after.json', 'sources-before.json', 'sources-after.json',
              'proof-applicability-before.json', 'proof-applicability-after.json', 'test-inventory.json',
              'composed-test-coverage.json', 'outer.log', 'launcher.log'}
retained = []
for path in sorted(OUT.iterdir()):
    if not path.is_file():
        continue
    target = DEST / (path.name + '.gz' if path.name in compressed else path.name)
    data = path.read_bytes()
    target.write_bytes(gzip.compress(data, mtime=0) if path.name in compressed else data)
    retained.append({'name': target.name, 'source': str(path.relative_to(ROOT)), 'uncompressed_bytes': len(data),
                     'uncompressed_sha256': hashlib.sha256(data).hexdigest(), 'retained_bytes': target.stat().st_size,
                     'retained_sha256': digest(target)})
for name in ['events.jsonl', 'native.log']:
    path = managed / name
    target = DEST / ('managed-' + name + '.gz')
    data = path.read_bytes()
    target.write_bytes(gzip.compress(data, mtime=0))
    retained.append({'name': target.name, 'source': str(path), 'uncompressed_bytes': len(data),
                     'uncompressed_sha256': hashlib.sha256(data).hexdigest(), 'retained_bytes': target.stat().st_size,
                     'retained_sha256': digest(target)})
write(DEST / 'retained-files.json', retained)
for row in retained:
    target = DEST / row['name']
    assert digest(target) == row['retained_sha256']
    data = gzip.decompress(target.read_bytes()) if target.suffix == '.gz' else target.read_bytes()
    assert hashlib.sha256(data).hexdigest() == row['uncompressed_sha256']
print(json.dumps({key: summary[key] for key in ['focused_run_id', 'focused_status', 'focused_tests',
                  'focused_unittest_seconds', 'fresh_pass_ids', 'reused_pass_ids', 'uncovered_or_failing_ids']}, indent=2))
print('Retained and verified', len(retained), 'files at', DEST)
