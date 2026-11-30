from pathlib import Path
import ast
import collections
import copy
import datetime
import hashlib
import importlib.util
import json
import os
import platform
import resource
import subprocess
import sys
import time
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent
FULL = ROOT / '.silver/linux-x86_64/delivery-416-20261129'
os.chdir(ROOT)
sys.path.insert(0, str(ROOT))

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def write(name, value):
    (OUT / name).write_text(json.dumps(value, indent=2) + '\n')

def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def sources():
    names = json.loads((FULL / 'frozen-delivery-inputs.json').read_text())
    return {name: digest(ROOT / name) for name in names}

def ids(item):
    if isinstance(item, unittest.TestSuite):
        return [name for child in item for name in ids(child)]
    return [item.id()]

def status(name):
    value = json.loads(subprocess.check_output(
        [sys.executable, 'scripts/dev.py', 'runs', 'status', '--limit', '2'], text=True))
    write(name, value)
    return value

started = now()
tick = time.monotonic()
try:
    assert json.loads((FULL / 'outer-exit.json').read_text())['returncode'] == 1
    assert json.loads((FULL / 'terminal-summary.json').read_text())['actual_unittest_count'] == 817
    resource.setrlimit(resource.RLIMIT_STACK, (16384 * 1024, resource.getrlimit(resource.RLIMIT_STACK)[1]))
    os.sched_setaffinity(0, set(range(8)))
    initial = status('managed-status-before.json')
    assert initial['reserved_workers'] == 0 and not any(run['active'] for run in initial['runs'])
    baseline = json.loads((FULL / 'frozen-delivery-inputs.json').read_text())
    before = sources()
    changes = {name: {'original': baseline[name], 'repaired': value}
               for name, value in before.items() if value != baseline[name]}
    assert set(changes) == {'tests/test_lean_source.py'}, changes
    write('sources-before.json', before)
    write('delivery-input-differences.json', changes)
    original = subprocess.check_output(
        ['git', 'show', 'd8b1a6140ddd0e90fc84b1d8fea9ab2dea285aff:tests/test_lean_source.py'], text=True)
    current = (ROOT / 'tests/test_lean_source.py').read_text()
    original_tree = ast.parse(original)
    current_tree = ast.parse(current)
    restored = copy.deepcopy(current_tree)
    patched = []
    for node in ast.walk(restored):
        if (isinstance(node, ast.Call) and len(node.args) == 3
                and isinstance(node.func, ast.Attribute) and node.func.attr == 'object'
                and isinstance(node.args[1], ast.Constant) and node.args[1].value == '_RFL_TOKEN_LIMIT'):
            assert isinstance(node.args[2], ast.Constant) and node.args[2].value == 1
            patched.append(node.lineno)
            node.args[2].value = 0
    assert len(patched) == 2
    assert ast.dump(restored, include_attributes=False) == ast.dump(original_tree, include_attributes=False)
    write('ast-invariance.json', {
        'restoring_only_the_two_limit_literals_reproduces_original_ast': True,
        'patched_lines': sorted(patched), 'original_limit': 0, 'repaired_limit': 1,
        'assertions_controls_timeouts_and_compilation_options_unchanged': True})
    spec = importlib.util.spec_from_file_location('probe_generator', ROOT / 'proof/generate_source_certificate.py')
    generator = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(generator)
    probes = []
    for source, compact in [('X;\n', False), ('X;\nY;\n', True)]:
        with mock.patch.object(generator, '_RFL_TOKEN_LIMIT', 0):
            try:
                generator.generate(source, 'fixtureSource', 'fixtureTokens', compact_joins=compact)
            except ZeroDivisionError as error:
                historical_error = type(error).__name__ + ': ' + str(error)
            else:
                raise AssertionError('zero limit no longer reproduces the actual error')
        with mock.patch.object(generator, '_RFL_TOKEN_LIMIT', 1):
            output = '\n'.join(generator.generate(source, 'fixtureSource', 'fixtureTokens', compact_joins=compact))
        token_count = sum(len(generator.lex_candidate(line)) for line in source.split('\n'))
        assert token_count > 1
        witness = 'by kernel_exact (Eq.refl fixtureTokens)'
        assert witness in output
        depth = f'set_option maxRecDepth {100_000 * token_count} in'
        assert depth in output
        probes.append({'source': source, 'compact_joins': compact, 'token_count': token_count,
                       'original_limit_error': historical_error, 'repaired_limit': 1,
                       'large_list_branch_still_selected': True, 'values_proof': witness,
                       'bounded_recursion_option': depth,
                       'generated_sha256': hashlib.sha256(output.encode()).hexdigest()})
    write('fixture-reproducer.json', probes)
    loader = unittest.TestLoader()
    all_ids = ids(loader.discover('tests'))
    assert not loader.errors, loader.errors
    frozen_ids = json.loads((FULL / 'test-inventory.json').read_text())['test_ids']
    assert collections.Counter(all_ids) == collections.Counter(frozen_ids)
    focused_loader = unittest.TestLoader()
    focused_ids = ids(focused_loader.discover('tests', pattern='test_lean_source.py'))
    assert not focused_loader.errors, focused_loader.errors
    write('test-inventory.json', {
        'all_test_ids': all_ids, 'all_literal_ids': len(all_ids),
        'all_normalized_ids': len({name.removeprefix('tests.') for name in all_ids}),
        'identical_to_original_full_inventory': True,
        'focused_test_ids': focused_ids, 'focused_count': len(focused_ids)})
    proof_check = subprocess.run([sys.executable, str(FULL / 'capture-applicability.py'),
                                 str(OUT / 'proof-applicability-before.json')], capture_output=True, text=True)
    assert proof_check.returncode == 0, proof_check.stdout + proof_check.stderr
    binary = ROOT / '.silver/linux-x86_64/compiler/bin/silver'
    write('launch.json', {
        'utc': started, 'pid': os.getpid(), 'platform': platform.platform(), 'machine': platform.machine(),
        'stack_limit_bytes': resource.getrlimit(resource.RLIMIT_STACK),
        'cpu_affinity': sorted(os.sched_getaffinity(0)),
        'head': subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
        'test_file_sha256': digest(ROOT / 'tests/test_lean_source.py'),
        'compiler_sha256': digest(binary),
        'selected_model': 'gpt-6.1-sol', 'selected_effort': 'xhigh',
        'runtime_model_effort': 'Inherited live settings; independent runtime telemetry unavailable',
        'harness_goal': None, 'cli_memory_updated': False})
    command = ['taskset', '-c', '0-7', sys.executable, 'scripts/dev.py', 'test',
               '--task', 'packages-416-certificate-fixture-repair', '--', '-p', 'test_lean_source.py']
    with (OUT / 'outer.log').open('w') as stream:
        result = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT)
    write('test-outer-exit.json', {'started_at': started, 'finished_at': now(),
                                 'command': command, 'returncode': result.returncode,
                                 'elapsed_seconds': time.monotonic() - tick})
    after = sources()
    write('sources-after.json', after)
    assert after == before, 'Captured delivery source bytes changed during focused tests'
    assert digest(binary) == json.loads((OUT / 'launch.json').read_text())['compiler_sha256']
    proof_check = subprocess.run([sys.executable, str(FULL / 'capture-applicability.py'),
                                 str(OUT / 'proof-applicability-after.json')], capture_output=True, text=True)
    assert proof_check.returncode == 0, proof_check.stdout + proof_check.stderr
    final = status('managed-status-after.json')
    assert final['reserved_workers'] == 0 and not any(run['active'] for run in final['runs'])
    write('outer-exit.json', {'started_at': started, 'finished_at': now(),
                             'returncode': result.returncode, 'elapsed_seconds': time.monotonic() - tick,
                             'source_inputs_unchanged': True, 'compiler_unchanged': True,
                             'complete_proof_source_tool_applicability': True,
                             'reserved_workers_at_terminal': final['reserved_workers']})
    sys.exit(result.returncode)
except BaseException as error:
    if not isinstance(error, SystemExit):
        write('outer-exit.json', {'started_at': started, 'finished_at': now(), 'returncode': 1,
                                 'error': repr(error), 'elapsed_seconds': time.monotonic() - tick})
    raise
