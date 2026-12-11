from pathlib import Path
import hashlib
import json
import shutil

root = Path(__file__).resolve().parent
repo = root.parents[2]
registry=Path('/home/canto/src/github.com/berkeleynerd/silver/.git/silver-runs/linux-x86_64/78cde64c3e47f2cb/runs')

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

launchers=[json.loads(f.read_text()) for f in sorted((root/'launcher').glob('*.json'))]
runs=[]
for launch in launchers:
    run_id=launch['run_id']
    if not run_id:
        continue
    source=registry/run_id
    dest=root/'runs'/run_id
    dest.mkdir(parents=True,exist_ok=True)
    for name in ('events.jsonl','native.log'):
        if (source/name).is_file():
            shutil.copyfile(source/name,dest/name)
    events=[json.loads(line) for line in (source/'events.jsonl').read_text().splitlines()]
    start=next(e for e in events if e['event']=='started')
    prepared=next((e for e in events if e['event']=='prepared'),{})
    finish=next((e for e in events if e['event']=='finished'),{})
    runs.append(dict(launch, managed_outcome=finish.get('outcome'),
                     managed_duration_seconds=finish.get('duration_seconds'),
                     fingerprint=prepared.get('fingerprint'),
                     workers=start.get('workers'), cpu_affinity=start.get('cpu_affinity'),
                     actual_command=next((e['command'] for e in events if e['event']=='command'),[]),
                     inputs=prepared.get('inputs',{})))
(root/'run-summary.json').write_text(json.dumps(runs,indent=2)+'\n')
reports={}
artifacts={}
for case in sorted((root/'cases').iterdir()):
    if not case.is_dir():
        continue
    reportdir=case/'out/obj/explore/application/gnatprove'
    reports[case.name]=[]
    if reportdir.exists():
        dest=case/'proof'
        dest.mkdir(exist_ok=True)
        for f in reportdir.iterdir():
            if f.is_file() and (f.suffix in ('.spark','.sarif','.ali') or f.name=='gnatprove.out'):
                shutil.copyfile(f,dest/f.name)
        phase1=reportdir/'phase1'
        if phase1.is_dir():
            (dest/'phase1').mkdir(exist_ok=True)
            for f in phase1.iterdir():
                if f.is_file() and f.suffix in ('.ali','.cswi'):
                    shutil.copyfile(f,dest/'phase1'/f.name)
        for f in reportdir.glob('*.spark'):
            data=json.loads(f.read_text())
            reports[case.name].append({'report':str(f.relative_to(root)),
                'entities':data.get('entities',{}),'spark':data.get('spark',[]),
                'absent_fields':[k for k in ('entities','spark','flow','proof','warn_error','skip_flow_proof','skip_proof','pragma_assume') if k not in data],
                'counts':{k:len(data.get(k,[])) for k in ('spark','flow','proof','warn_error','skip_flow_proof','skip_proof','pragma_assume')},
                'skip_flow_proof':data.get('skip_flow_proof',[]),'skip_proof':data.get('skip_proof',[]),
                'pragma_assume':data.get('pragma_assume',[]),'stop_reason':data.get('stop_reason',None),
                'records':[dict(kind=kind,**{k:r.get(k) for k in ('rule','severity','how_proved','entity','file','line','col','message')})
                           for kind in ('flow','proof','warn_error') for r in data.get(kind,[])]})
    native=case/'out/obj/native'
    if native.exists():
        dest=case/'native'
        dest.mkdir(exist_ok=True)
        for f in native.iterdir():
            if f.is_file() and (f.suffix in ('.ali','.bexch') or (f.name.startswith('b__') and f.suffix in ('.adb','.ads'))):
                shutil.copyfile(f,dest/f.name)
    exe=case/'out/bin/native/main'
    if exe.is_file():
        artifacts[case.name]={'path':str(exe),'sha256':sha(exe),'size':exe.stat().st_size}
(root/'report-records.json').write_text(json.dumps(reports,indent=2)+'\n')
(root/'native-artifacts.json').write_text(json.dumps(artifacts,indent=2)+'\n')
identities=[]
for name in ('counter-ravenscar-io','counter-production-io','mailbox-production-io','singleton-production-io','mailbox-production-in-io','singleton-production-in-io','low-ceiling-control'):
    selected=[r for r in runs if r['case']==name]
    proofs=[r for r in selected if r['phase']=='proof' and r.get('inputs',{}).get('inputs_sha256')]
    builds=[r for r in selected if r['phase']=='build' and r['returncode']==0]
    if not proofs or not builds:
        continue
    a=proofs[-1]['inputs']['inputs_sha256'];b=builds[-1]['inputs']['inputs_sha256']
    selected_paths=[p for p in a if p.startswith(str(root)+'/cases/'+name+'/') or p.startswith(str(root)+'/runtime/')]
    identities.append({'case':name,'proof_run':proofs[-1]['run_id'],'proof_returncode':proofs[-1]['returncode'],'build_run':builds[-1]['run_id'],
         'proof_build_declared_inputs_equal':all(a[p]==b.get(p) for p in selected_paths),
         'declared_inputs':{p:a[p] for p in selected_paths}})
assert all(row['proof_build_declared_inputs_equal'] for row in identities)
(root/'source-identity-checks.json').write_text(json.dumps(identities,indent=2)+'\n')
source_identity={str(p.relative_to(root/'runtime')):{'copy_sha256':sha(p),'production_sha256':sha(repo/'src'/p.name),
                 'equal':sha(p)==sha(repo/'src'/p.name)} for p in sorted((root/'runtime').glob('*.ad?'))}
assert all(row['equal'] for row in source_identity.values())
(root/'runtime-source-identity.json').write_text(json.dumps(source_identity,indent=2)+'\n')
print(json.dumps({'runs':len(runs),'identities':len(identities),'report_counts':{k:len(v) for k,v in reports.items()}},indent=2))

finals=('counter-production-io','mailbox-production-in-io','singleton-production-in-io')
for name in finals:
    selected=reports[name]
    assert len(selected)==6,(name,len(selected))
    assert all(not r['absent_fields'] for r in selected),name
    assert all(not r['skip_flow_proof'] and not r['skip_proof'] and not r['pragma_assume'] for r in selected),name
    assert all(record['severity']=='info' for r in selected for record in r['records'] if record['kind']=='proof'),name
    assert json.loads((root/'cases'/name/'execution.json').read_text())['matches_expected'],name
summary={'managed_run_count':len(runs),
         'managed_duration_seconds':sum(r.get('managed_duration_seconds') or 0 for r in runs),
         'final_author_source_bytes':{name:sum(p.stat().st_size for p in (root/'cases'/name/'src').glob('*.ad?')) for name in finals},
         'final_owned_entities':{name:{Path(r['report']).name:len(r['spark']) for r in reports[name]} for name in finals},
         'proof_build_identity_comparisons':len(identities),
         'managed_execution_run':next(r['run_id'] for r in runs if r['phase']=='execute')}
(root/'evidence-summary.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
