from pathlib import Path
import datetime,gzip,hashlib,json,re,shutil,tarfile
root=Path.cwd();scratch=root/'tmp/pr424-native-name-controls-20261129';out=root/'docs/evidence/bounded-library-packages-416-20261129/external-review-validation/native-focused/application-controls';out.mkdir(exist_ok=False)
assert (scratch/'driver.exit').read_text().strip()=='0'
results=json.loads((scratch/'results/results.json').read_text());assert len(results)==43 and all(r['passed']for r in results)
registry=Path('/home/canto/src/github.com/berkeleynerd/silver/.git/silver-runs/linux-x86_64/78cde64c3e47f2cb/runs');runs=[]
with tarfile.open(out/'run-packet.tar.gz','w:gz') as tar:
 for n in ['inputs','results','probe.py','original-probe.py','run_controls.py','driver.log','driver.exit','build.log','build-outer.json','controls.log','controls-outer.json','live-resource-snapshot.json']:tar.add(scratch/n,arcname='controls/'+n)
 for name in ['build','controls']:
  runid=re.search(r'Managed run: (\S+)',(scratch/(name+'.log')).read_text()).group(1);p=registry/runid
  events=[json.loads(l)for l in(p/'events.jsonl').read_text().splitlines()];start=next(x for x in events if x['event']=='started');prep=next(x for x in events if x['event']=='prepared');finish=next(x for x in events if x['event']=='finished');assert finish['outcome']=='success'
  inputs=prep['inputs']['inputs_sha256'];mismatches=[k for k,v in inputs.items()if hashlib.sha256((root/k).read_bytes()).hexdigest()!=v];assert not mismatches
  toolmismatch=[k for k,v in prep['inputs']['tools'].items()if hashlib.sha256(Path(v['path']).read_bytes()).hexdigest()!=v['sha256']];assert not toolmismatch
  item={'name':name,'run':runid,'managed_seconds':finish['duration_seconds'],'outer':json.loads((scratch/(name+'-outer.json')).read_text()),'allocation':start['allocation'],'cpu_affinity':start['cpu_affinity'],'input_files_rehashed':len(inputs),'changed_inputs':mismatches,'tools_rehashed':len(prep['inputs']['tools']),'changed_tools':toolmismatch};runs.append(item)
  for n in ['events.jsonl','native.log']:tar.add(p/n,arcname='managed/'+runid+'/'+n)
reportcount=0
for row in results:
 for workspace in row['workspaces']:
  assert workspace['originals_equal']
  for report in workspace['reports']:
   data=gzip.decompress(Path(report['retained']).read_bytes());assert hashlib.sha256(data).hexdigest()==report['sha256'];reportcount+=1
terminal=json.loads((scratch/'results/terminal.json').read_text());assert terminal['compiler_sha256_before']==terminal['compiler_sha256']
summary={'source_commit':'dbc1cfc3fc','native_source_changed_by_this_stream':False,'cases':43,'rejected_cases':36,'successful_compile_prove_build_run_cases':7,'success_control_names':[r['package']for r in results if r['expected']=='success'],'all_passed':True,'raw_producer_reports_round_trip_verified':reportcount,'terminal':terminal,'runs':runs,'finished_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');(out/'results.json').write_text(json.dumps(results,indent=2)+'\n')
print(json.dumps(summary,indent=2))
