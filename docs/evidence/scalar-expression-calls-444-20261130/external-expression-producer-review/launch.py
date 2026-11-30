from pathlib import Path
from datetime import datetime, timezone
import json, os, subprocess, time, uuid
R=Path(__file__).resolve().parent
O=R/'run'; O.mkdir(exist_ok=True); (O/'scratch').mkdir(exist_ok=True)
assert not (O/'launch.json').exists(), 'Preserve prior run'
def save(name, data): (O/name).write_text(json.dumps(data, indent=2)+'\n')
def now(): return datetime.now(timezone.utc).isoformat()
session=str(uuid.uuid4()); started=now(); tick=time.monotonic()
cmd=['/home/agent/.local/bin/claude','--print','--model','claude-fable-5-2','--effort','max','--restricted','--safe-mode','--strict-mcp-config','--permission-mode','dontAsk','--permission-prompts','none','--tools','Read,Glob,Grep','--allowedTools','Read,Glob,Grep','--add-dir',str(R/'inputs'),'--session-id',session,'--input-format','stream-json','--output-format','stream-json','--verbose','--name','Silver464 producer applicability Fable52 Max']
env=os.environ.copy(); env['TMPDIR']=str(O/'scratch'); env['PYTHONDONTWRITEBYTECODE']='1'
records=[]; activation=None; result=None; submitted=False; failure=None
with (O/'stream.jsonl').open('x') as stream, (O/'stderr.log').open('x') as errors:
    p=subprocess.Popen(cmd,cwd=R/'worktree',stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=errors,text=True,bufsize=1,env=env)
    launch={'started_at':started,'pid':p.pid,'session_id':session,'command':cmd,'selected_model':'claude-fable-5-2','selected_effort':'max','affinity':sorted(os.sched_getaffinity(p.pid))}
    save('launch.json',launch); print(json.dumps(launch),flush=True)
    def send(x): p.stdin.write(json.dumps(x)+'\n'); p.stdin.flush()
    send({'type':'control_request','request_id':'init','request':{'subtype':'initialize'}})
    for line in p.stdout:
        stream.write(line); stream.flush()
        try: row=json.loads(line)
        except json.JSONDecodeError: continue
        records.append(row)
        if row.get('type')=='control_response':
            response=row.get('response',{})
            if response.get('request_id')=='init':
                send({'type':'control_request','request_id':'settings','request':{'subtype':'get_settings'}})
            elif response.get('request_id')=='settings':
                applied=response.get('response',{}).get('applied',{})
                activation={k:applied.get(k) for k in ('model','effort')}; save('activation.json',{'applied':activation,'response':row})
                if activation!={'model':'claude-fable-5-2','effort':'max'}:
                    failure='Requested model/effort not confirmed; no review submitted'; p.terminate(); break
                send({'type':'user','session_id':session,'parent_tool_use_id':None,'message':{'role':'user','content':(R/'inputs/prompt.md').read_text()}})
                submitted=True; print(json.dumps({'activation_verified':activation}),flush=True)
        if row.get('type')=='result' and submitted:
            result=row; p.stdin.close()
    code=p.wait()
models=sorted({r['message']['model'] for r in records if isinstance(r.get('message'),dict) and r['message'].get('model')})
calls=[b['name'] for r in records if isinstance(r.get('message'),dict) and isinstance(r['message'].get('content'),list) for b in r['message']['content'] if isinstance(b,dict) and b.get('type')=='tool_use']
valid=bool(code==0 and submitted and result and not result.get('is_error') and models==['claude-fable-5-2'] and set(calls)<={'Read','Glob','Grep'})
if result and isinstance(result.get('result'),str): (O/'report.md').write_text(result['result']+'\n')
terminal={'started_at':started,'finished_at':now(),'elapsed_seconds':time.monotonic()-tick,'returncode':code,'activation':activation,'observed_models':models,'tool_counts':{n:calls.count(n) for n in set(calls)},'successful_result':valid,'failure':failure,'result':result}
save('exit.json',terminal); print(json.dumps({k:v for k,v in terminal.items() if k!='result'}),flush=True)
raise SystemExit(0 if valid else (code or 1))
