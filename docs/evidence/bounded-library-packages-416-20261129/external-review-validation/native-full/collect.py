from pathlib import Path
import collections,datetime,hashlib,json,re,shutil,subprocess,tarfile
root=Path.cwd();scratch=root/'tmp/pr424-native-full-20261129';assert(scratch/'driver.exit').read_text().strip()=='0'
outer=json.loads((scratch/'outer.json').read_text());assert outer['outer_returncode']==0
runid=re.search(r'Managed run: (\S+)',(scratch/'outer.log').read_text()).group(1)
run=Path('/home/canto/src/github.com/berkeleynerd/silver/.git/silver-runs/linux-x86_64/78cde64c3e47f2cb/runs')/runid
out=root/'docs/evidence/bounded-library-packages-416-20261129/external-review-validation/native-full';out.mkdir(exist_ok=False)
events=[json.loads(l)for l in(run/'events.jsonl').read_text().splitlines()];start=next(d for d in events if d['event']=='started');prep=next(d for d in events if d['event']=='prepared');finish=next(d for d in events if d['event']=='finished');assert finish['outcome']=='success'
reports=run/'proof-evidence';manifest=json.loads((reports/'proof-provenance.json').read_text());assert manifest['complete'] and len(manifest['reports_sha256'])==83
for n,h in manifest['reports_sha256'].items():assert hashlib.sha256((reports/n).read_bytes()).hexdigest()==h
old=run/'previous-reports';oldmanifest=json.loads((old/'proof-provenance.json').read_text());assert oldmanifest['complete']
for n,h in oldmanifest['reports_sha256'].items():assert hashlib.sha256((old/n).read_bytes()).hexdigest()==h
prepared_full=json.loads((root/'docs/evidence/bounded-library-packages-416-20261129/external-review-validation/native-focused/full-native-preparation.json').read_text())
for n,h in prepared_full['existing_small_artifact_hashes'].items():assert hashlib.sha256((old/n).read_bytes()).hexdigest()==h
inventory=[];coverage=collections.Counter();flows=proofs=0;helperrows={};names={'Silver_Output_Profile.Package_Name_Allowed','Silver_Output_Profile.Package_Spec_At','Silver_Output_Profile.Analyze_Application','Silver_Output_Profile.Analyze_Model','Silver_Output_Profile.Analyze','Silver_Output_Profile.Is_Application_Member','Silver_Output_Profile.Accepts_Application'}
for p in sorted(reports.glob('*.spark')):
 d=json.loads(p.read_text());assert d['progress']=='PROGRESS_PROOF' and d['stop_reason']=='STOP_REASON_NONE';assert not d['skip_flow_proof']and not d['skip_proof']and not d['pragma_assume']
 for phase in ['flow','proof']:assert all(row['severity']=='info'for row in d[phase])
 coverage.update(d['spark'].values());flows+=len(d['flow']);proofs+=len(d['proof'])
 entities={k:dict(d['entities'][k],coverage=v)for k,v in d['spark'].items()};inventory.append({'file':p.name,'entities':entities,'flow_checks':len(d['flow']),'proof_checks':len(d['proof']),'progress':d['progress'],'stop_reason':d['stop_reason'],'skip_flow_proof':d['skip_flow_proof'],'skip_proof':d['skip_proof'],'pragma_assume':d['pragma_assume'],'ordinary_modular_assumption_records':len(d['assumptions'])})
 for key,value in entities.items():
  if value['name']in names:
   selected={phase:[row for row in d[phase]if row.get('entity')==int(key)]for phase in ['flow','proof']};helperrows[value['name']]={'source_entity':value,**selected}
assert len(inventory)==81 and len(helperrows)==7
inputs=prep['inputs']['inputs_sha256'];mismatches=[k for k,v in inputs.items()if hashlib.sha256((root/k).read_bytes()).hexdigest()!=v];assert not mismatches
tools=prep['inputs']['tools'];toolmismatches=[k for k,v in tools.items()if hashlib.sha256(Path(v['path']).read_bytes()).hexdigest()!=v['sha256']];assert not toolmismatches
primary=Path('/home/canto/src/github.com/berkeleynerd/silver/tmp/named-array-parameters-410');tracked=set(subprocess.check_output(['git','ls-files'],text=True).splitlines());native=sorted(set(inputs)&tracked);assert len(native)==154;assert all((root/k).read_bytes()==(primary/k).read_bytes()for k in native)
primary_tool_mismatches=[k for k,v in tools.items()if hashlib.sha256(Path(str(v['path']).replace(str(root),str(primary),1)).read_bytes()).hexdigest()!=v['sha256']];assert not primary_tool_mismatches
generated_comparison={k:{'exact_bytes_equal':(root/k).read_bytes()==(primary/k).read_bytes(),'equal_after_only_checkout_root_path_substitution':(root/k).read_text().replace(str(root),str(primary))==(primary/k).read_text()}for k in inputs if k.startswith('.silver/linux-x86_64/generated/')};assert all(v['equal_after_only_checkout_root_path_substitution']for v in generated_comparison.values())
phase_start={d.get('phase'):d for d in events if d['event']=='phase-start'};phase_end={d.get('phase'):d for d in events if d['event']=='phase-end'}
phase_seconds={k:(phase_end[k]['monotonic_ns']-v['monotonic_ns'])/1e9 for k,v in phase_start.items()if k in phase_end}
auditor=[l for l in(run/'native.log').read_text().splitlines()if l.startswith('Complete GNATprove evidence:')];assert len(auditor)==1
summary={'run':runid,'host':manifest['host'],'outcome':finish['outcome'],'worktree':start.get('worktree'),'native_source_revision':'dbc1cfc3fc','private_head_at_launch':json.loads((scratch/'prelaunch.json').read_text())['private_commit'],'primary_commit_at_launch':json.loads((scratch/'prelaunch.json').read_text())['primary_commit'],'primary_commit_at_terminal':subprocess.check_output(['git','-C',str(primary),'rev-parse','HEAD'],text=True).strip(),'native_tracked_inputs_matching_primary':len(native),'primary_tools_compared':len(tools),'primary_tool_mismatches':primary_tool_mismatches,'generated_source_comparison_to_primary':generated_comparison,'managed_seconds':finish['duration_seconds'],'outer':outer,'phase_seconds':phase_seconds,'allocation':start['allocation'],'cpu_affinity':start['cpu_affinity'],'initial_state':manifest['initial_state'],'command':manifest['command'],'units':len(inventory),'entity_coverage':dict(coverage),'flow_checks':flows,'proof_checks':proofs,'manifest_reports':len(manifest['reports_sha256']),'manifest_and_report_digests_verified':True,'previous_success_manifest_and_report_digests_verified':True,'prepared_inputs_rehashed':len(inputs),'changed_inputs':mismatches,'tools_rehashed':len(tools),'changed_tools':toolmismatches,'strict_auditor_output':auditor,'completed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');(out/'unit-coverage.json').write_text(json.dumps(inventory,indent=2)+'\n');(out/'affected-helper-rows.json').write_text(json.dumps(helperrows,indent=2)+'\n')
with tarfile.open(out/'run-packet.tar.gz','w:gz')as tar:
 for n in ['events.jsonl','native.log','proof-evidence','previous-reports']:tar.add(run/n,arcname='managed/'+n)
 for n in ['outer.log','outer.json','driver.log','driver.exit','terminal-release.json','prelaunch.json','live-allocation.json','midrun-stability.json','midrun-stability-2.json','partial-session-progress.json','partial-session-progress-2.json','partial-session-progress-3.json','partial-session-progress-4.json','run_full.py']:tar.add(scratch/n,arcname='launch/'+n)
shutil.copy2(scratch/'collect.py',out/'collect.py')
print(json.dumps(summary,indent=2))
