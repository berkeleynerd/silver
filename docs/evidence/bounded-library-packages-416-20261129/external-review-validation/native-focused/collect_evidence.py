import collections, gzip, hashlib, json, pathlib, re, shutil, subprocess, tarfile, datetime
root=pathlib.Path.cwd(); scratch=root/'tmp/pr424-native-focused-20261129'
assert (scratch/'all-focused-completed.txt').exists(), 'Focused queue incomplete; do not publish partial success as completion'
out=root/'docs/evidence/bounded-library-packages-416-20261129/external-review-validation/native-focused'
out.mkdir(parents=True,exist_ok=False)
registry=pathlib.Path('/home/canto/src/github.com/berkeleynerd/silver/.git/silver-runs/linux-x86_64/78cde64c3e47f2cb/runs')
checks=['name-allowed','package-spec','analyze-application','analyze-model-spec','analyze-spec','is-application-member-spec','accepts-application-spec','catalogue']
summaries=[]
for name in checks:
 outer=json.loads((scratch/(name+'-outer.json')).read_text()); assert outer['outer_returncode']==0
 log=(scratch/(name+'.log')).read_text(); runid=re.search(r'Managed run: (\S+)',log).group(1); run=registry/runid
 events=[json.loads(l) for l in (run/'events.jsonl').read_text().splitlines()]
 start=next(d for d in events if d['event']=='started'); prep=next(d for d in events if d['event']=='prepared'); finish=next(d for d in events if d['event']=='finished')
 assert finish['outcome']=='success' and finish['returncode']==0
 reports=[]
 for p in sorted((run/'focused-evidence').glob('*/*.spark')):
  d=json.loads(p.read_text())
  if not d.get('spark'): continue
  assert all(v=='all' for v in d['spark'].values())
  assert not d.get('skip_flow_proof') and not d.get('skip_proof') and not d.get('pragma_assume')
  assert d['progress']=='PROGRESS_PROOF' and d['stop_reason']=='STOP_REASON_NONE'
  for phase in ['flow','proof']:
   assert all(row['severity']=='info' for row in d[phase])
  reports.append({'file':p.name,'selected':{k:d['entities'][k] for k in d['spark']},'coverage':d['spark'],'flow_checks':len(d['flow']),'proof_checks':len(d['proof']),'progress':d['progress'],'stop_reason':d['stop_reason'],'skipped_flow_proof':d['skip_flow_proof'],'skipped_proof':d['skip_proof'],'pragma_assume':d['pragma_assume'],'modular_assumption_records':len(d['assumptions']),'warn_error_rules':dict(collections.Counter((r.get('rule'),r.get('severity')) for r in d['warn_error']))})
 # JSON cannot encode tuple keys.
 for r in reports:r['warn_error_rules']={str(k):v for k,v in r['warn_error_rules'].items()}
 status=json.loads(subprocess.check_output(['python3','scripts/dev.py','runs','status','--task',start['task'],'--limit','1'],text=True))
 item=next(x for x in status['runs'] if x['run_id']==runid); assert item.get('focused_policy')=='final-policy'
 target=out/runid;target.mkdir()
 with tarfile.open(target/'run-packet.tar.gz','w:gz') as tar:
  for n in ['events.jsonl','native.log','focused-evidence']:tar.add(run/n,arcname=n)
  tar.add(scratch/(name+'-outer.json'),arcname='outer.json')
  tar.add(scratch/(name+'.log'),arcname='outer.log')
 summary={'check':name,'run':runid,'task':start['task'],'source_commit':(scratch/'source-commit.txt').read_text().strip(),'outcome':finish['outcome'],'managed_seconds':finish['duration_seconds'],'outer':outer,'allocation':start['allocation'],'cpu_affinity':start['cpu_affinity'],'focused_policy':item['focused_policy'],'focused_options':prep['inputs'].get('focused_options'),'focused_report':finish['focused_report'],'selected_reports':reports,'prepared_input_count':len(prep['inputs']['inputs_sha256']),'current_inputs_mismatches':[k for k,v in prep['inputs']['inputs_sha256'].items() if hashlib.sha256((root/k).read_bytes()).hexdigest()!=v]}
 summary['tools_rechecked']=len(prep['inputs']['tools'])
 summary['current_tool_mismatches']=[k for k,v in prep['inputs']['tools'].items() if hashlib.sha256(pathlib.Path(v['path']).read_bytes()).hexdigest()!=v['sha256']]
 assert not summary['current_tool_mismatches']
 assert not summary['current_inputs_mismatches']
 (target/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');summaries.append(summary)
failedid='20261129T200203-e48fb66e80ad'
failed=registry/failedid
failedout=out/failedid;failedout.mkdir()
with tarfile.open(failedout/'failed-run-packet.tar.gz','w:gz') as tar:
 for n in ['events.jsonl','native.log','reports']:tar.add(failed/n,arcname=n)
 tar.add(scratch/'analyze-model-outer.json',arcname='outer.json')
 tar.add(scratch/'analyze-model.log',arcname='outer.log')
(failedout/'diagnosis.md').write_text('Body selector silver_output_profile.adb:9648 reached Analyze_Model, whose owned report location is silver_output_profile.ads:120. GNATprove proved two flow checks; no proof checks were reported. The final-policy runner correctly rejected the body selection because it had no fully analyzed entity at that requested location. This remains failed validation; it is not accepted focused success. The corrected run selects the actual public declaration. No source or contract changed.\n')
shutil.copy2(scratch/'original-src.tar.gz',out/'original-src.tar.gz')
for n in ['driver.log','driver.exit','remaining-driver.log','remaining-driver.exit','run_focused.py','run_remaining.py','preflight-managed-status.json','source-commit.txt']:shutil.copy2(scratch/n,out/n)
(out/'summary.json').write_text(json.dumps({'completed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'runs':summaries},indent=2)+'\n')
manifest={str(p.relative_to(out)):{'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()} for p in sorted(out.rglob('*')) if p.is_file()}
(out/'artifact-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(out)
