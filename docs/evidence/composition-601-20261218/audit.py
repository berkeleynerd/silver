"""Reconcile these specific research fixtures only. Run without -O."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys
import shutil
import tempfile

import cases
from measure import hashed, OPTIONS

LABELS = """6-1-base 16-1-base 16-2-base 40-1-base 40-1-unchanged 40-1-edit
40-1-fresh 40-4-base 40-8-base 40-8-unchanged 40-8-edit 40-8-fresh 40-8p-base
80-8-base 80-1-base 168-8-base 168-1-base""".split()


CONTROLS = """21-1-base 42-2-base 84-4-base 168-8p-base 168-4-base 168-4p-base""".split()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def fingerprint(obj):
    return digest(json.dumps(obj, sort_keys=True, separators=(',', ':')).encode())


def expected(source):
    """Census from physical declaration and statement positions for these templates."""
    sites, edges, entities = [], {}, {}
    for name, raw in sorted(source.items()):
        unit, suffix = name.split('.')
        owner = unit
        for line, text in enumerate(raw.decode('ascii').splitlines(), 1):
            if suffix == 'ads' and text.startswith('package '):
                entities[unit] = (name, line, 9)
                edges[unit] = []
            if text.startswith('   function '):
                owner = unit + '.' + text.split()[1].lower()
                if suffix == 'ads':
                    entities[owner] = (name, line, 13)
                    sites.append((owner, 'SUBPROGRAM_TERMINATION', name, line, 13))
                else:
                    edges[owner] = []
            if 'Value : Integer;' in text:
                sites.append((owner, 'UNINITIALIZED', name, line, text.index('Value') + 1))
            if 'Value := ' in text:
                edges[owner].append(text.split()[2].lower())
            if '+' in text:
                sites.append((owner, 'VC_OVERFLOW_CHECK', name, line, text.index('+') + 1))
    assert set(entities) == set(edges)
    assert all(name in entities for targets in edges.values() for name in targets)
    return sorted(sites), edges, entities


def audit(out, label):
    n, group, stage = label.split('-')
    k = int(group.rstrip('p'))
    sources = cases.sources(int(n), k, 'private' if stage in ('edit', 'fresh') else 'base',
                            group.endswith('p'))
    row = json.loads((out / (label + '.json')).read_bytes())
    assert row['case'] == label and not row['exit'] and not row['stop']
    assert row['input_sha256'] == {**{f: digest(v) for f, v in sources.items()},
                                   'probe.gpr': digest(cases.GPR.encode())}
    assert sum(map(len, sources.values())) == row['source_bytes']
    root = out / (label + '-reports')
    assert hashed(root.iterdir()) == row['report_sha256']
    inventory, edges, entities = expected(sources)
    expected_proof = [v for v in inventory if v[1] == 'VC_OVERFLOW_CHECK']
    assert len(expected_proof) == row['checks'] == 2 * int(n) + 2
    assert len(inventory) - len(expected_proof) == row['flow_rows'] == 2 * k + 4
    packages = {p for p in entities if '.' not in p}
    assert {p.stem for p in root.glob('*.spark')} == packages
    assert len(packages) == row['units']
    sites, labels, actual_edges = [], [], {}
    for unit in sorted(packages):
        data = json.loads((root / (unit + '.spark')).read_bytes())
        assert not any(data[x] for x in ('warn_error', 'skip_flow_proof', 'skip_proof', 'pragma_assume'))
        assert data['stop_reason'] == 'STOP_REASON_NONE'
        names = {}
        for key, e in data['entities'].items():
            name = names[int(key)] = e['name'].lower()
            pos, = e['sloc']
            assert (pos['file'], pos['line'], pos['column']) == entities[name]
        local = sorted(n for n in entities if n.split('.')[0] == unit)
        assert sorted(names[int(i)] for i in data['spark']) == local
        assert set(data['spark'].values()) == {'all'}
        owners = []
        for dependency in data['assumptions']:
            claim = dependency['claim']
            assert claim['predicate'] == 'CLAIM_AORTE'
            owner = names[claim['arg']]
            owners.append(owner)
            assert sorted((names[x['arg']], x['predicate']) for x in dependency['assumptions']) == sorted(
                (t, role) for t in edges[owner] for role in ['CLAIM_AORTE', 'CLAIM_EFFECTS'])
        assert sorted(owners) == local
        for line in (root / (unit + '.ali')).read_text().splitlines():
            if line.startswith('GG EK_DIRECT_CALLS '):
                _, _, name, count, *calls = line.split()
                owner = name.replace('__', '.')
                assert owner in local and owner not in actual_edges and len(calls) == int(count)
                actual_edges[owner] = sorted(x.replace('__', '.') for x in calls)
        for key in ('proof', 'flow'):
            for d in data[key]:
                assert d['severity'] == 'info'
                assert d['how_proved'] == ('prover' if key == 'proof' else 'flow')
                if key == 'proof':
                    assert (d['check_file'], d['check_line'], d['check_col']) == (d['file'], d['line'], d['col'])
                    assert len(d['check_tree']) == 2
                    for split in d['check_tree']:
                        assert split['proof_attempts']['CVC5']['result'] == 'Valid'
                sites.append((names[d['entity']], d['rule'], d['file'], d['line'], d['col']))
    assert actual_edges == {name: sorted(v) for name, v in edges.items()}
    assert sorted(sites) == inventory
    run, = json.loads((root / 'gnatprove.sarif').read_bytes())['runs']
    invocation, = run['invocations']
    assert invocation['exitCode'] == 0 and invocation['executionSuccessful']
    assert invocation['commandLine'].endswith(' '.join(OPTIONS))
    assert run['tool']['driver']['version'] == 'FSF 16.1.0'
    sarif = []
    for result in run['results']:
        assert result['kind'] == 'pass' and result['level'] == 'none'
        loc, = result['locations']
        logical, = loc['logicalLocations']
        phys = loc['physicalLocation']
        reg = phys['region']
        sarif.append((logical['name'].lower(), result['ruleId'], phys['artifactLocation']['uri'],
                      reg['startLine'], reg['startColumn']))
    assert sorted(sarif) == inventory
    orders = sorted(root.glob('*.gnat-json'))
    for p in orders:
        owner = p.stem.replace('__', '.').lower()
        text = p.read_text()
        theory = p.stem.lower() + '__subprogram_def'
        assert sum(t[4].lower() == theory for t in json.loads(text)['theory_declarations']) == 1
        for rule, file, line, col in re.findall(r'GP_Check:\d+:(\w+):([^:"]+):(\d+):(\d+)', text):
            labels.append((owner, rule, file, int(line), int(col)))
    assert sorted(labels) == expected_proof
    assert len(orders) == row['work_orders'] == 2 * (k + 1)
    assert max(p.stat().st_size for p in orders) == row['max_order']
    assert sum(p.stat().st_size for p in orders) == row['order_bytes']
    assert sum(p.stat().st_size for p in root.glob('*.spark')) == row['spark_bytes']
    log = (out / (label + '.log')).read_text()
    assert f'Success: all checks proved ({len(inventory)} checks).' in log
    row['translated_bodies'] = sorted(re.findall(r'/bin/gnat2why -c .*?/src/(\w+\.adb) -gnateO=', log))
    row['input_manifest'] = fingerprint(row.pop('input_sha256'))
    row['report_manifest'] = fingerprint(row.pop('report_sha256'))
    row['sites'] = fingerprint(inventory)
    row['work_manifest'] = fingerprint(hashed(orders))
    row['largest_leaf_order'] = max(p.stat().st_size for p in orders if p.name.startswith('rules_'))
    row['largest_caller_order'] = max(p.stat().st_size for p in orders if p.name.startswith('dispatch'))
    row['raw_sarif_bytes'] = (root / 'gnatprove.sarif').stat().st_size
    if stage in ('base', 'fresh'):
        assert row['smt_files'] == 2 * len(expected_proof)
    return row


def negative_controls(directory, rows):
    """Use disposable copies. Even rehashed reports must match the source census."""
    label = '40-8-edit'
    reports = label + '-reports'
    original = directory / reports
    data = json.loads((directory / (label + '.json')).read_bytes())
    rejected = []
    with tempfile.TemporaryDirectory() as scratch:
        out = Path(scratch)
        shutil.copyfile(directory / (label + '.log'), out / (label + '.log'))
        root = out / reports
        shutil.copytree(original, root)
        manifest = out / (label + '.json')
        for name in ('stale input', 'missing check', 'duplicate replaces different check',
                     'missing split', 'missing dependency', 'stale work order'):
            row = dict(data)
            unit = 'dispatch.spark' if name == 'missing dependency' else 'rules_001.spark'
            doc = json.loads((original / unit).read_bytes())
            if name == 'stale input':
                row['input_sha256'] = json.loads((directory / '40-8-base.json').read_bytes())['input_sha256']
            elif name == 'missing check':
                doc['proof'].pop()
            elif name == 'duplicate replaces different check':
                doc['proof'][1] = doc['proof'][0]
            elif name == 'missing split':
                doc['proof'][0]['check_tree'].pop()
            elif name == 'missing dependency':
                next(dep for dep in doc['assumptions'] if dep['assumptions'])['assumptions'].pop()
            else:
                unit = 'rules_001__pickup.gnat-json'
                shutil.copyfile(directory / '40-8-base-reports' / unit, root / unit)
            if unit.endswith('.spark') and name != 'stale input':
                (root / unit).write_text(json.dumps(doc))
            row['report_sha256'] = hashed(root.iterdir())
            row['spark_bytes'] = sum(p.stat().st_size for p in root.glob('*.spark'))
            manifest.write_text(json.dumps(row))
            if name == 'stale work order':
                # The reward changed at the same byte positions. Site checks alone pass.
                observed = audit(out, label)
                assert observed['sites'] == rows['40-8-fresh']['sites']
                assert observed['work_manifest'] != rows['40-8-fresh']['work_manifest']
                rejected.append(name + ' (fresh comparison only)')
            else:
                try:
                    audit(out, label)
                except AssertionError:
                    rejected.append(name)
                else:
                    raise ValueError('Unexpected acceptance of ' + name)
            shutil.copyfile(original / unit, root / unit)
    return rejected


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    directory = Path(sys.argv[1])
    results = {label: audit(directory, label) for label in LABELS}
    controls = Path(sys.argv[2])
    results.update({label: audit(controls, label) for label in CONTROLS})
    edits = {}
    for k in (1, 8):
        name = '40-' + str(k)
        base, same, edit, fresh = [results[name + '-' + s] for s in ('base', 'unchanged', 'edit', 'fresh')]
        for field in ('input_manifest', 'work_manifest', 'sites'):
            assert base[field] == same[field] and edit[field] == fresh[field]
            assert (edit[field] == base[field]) == (field == 'sites')
        globs = [directory / (name + '-' + stage + '-reports') for stage in ('base', 'edit', 'fresh')]
        before, after, clean = [hashed(d.glob('*.gnat-json')) for d in globs]
        assert after == clean
        assert [p for p in before if before[p] != clean[p]] == ['rules_001__pickup.gnat-json']
        edited, rebuilt = [hashed((directory / (name + s) / 'obj/explore/measure/gnatprove').glob('*.smt2'))
                           for s in ('', '-fresh')]
        extras = sorted(edited.keys() - rebuilt.keys())
        assert len(extras) == 2 and len(edited) == 166 and len(rebuilt) == 164
        assert not (Counter(rebuilt.values()) - Counter(edited.values()))
        edits[name] = {}
        for file in extras:
            old = file.removesuffix('_2.smt2') + '_1.smt2'
            assert edited[file] == rebuilt[old] != edited[old]
            edits[name][old] = dict(retained=edited[old], new_and_fresh=edited[file])
    rejected = negative_controls(directory, results)
    print(json.dumps(dict(cases=list(results.values()), debug_files=edits, rejected=rejected), indent=2))
