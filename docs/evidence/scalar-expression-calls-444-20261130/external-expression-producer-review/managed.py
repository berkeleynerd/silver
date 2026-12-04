from pathlib import Path
import hashlib,json,subprocess,sys
W=Path('/home/canto/src/github.com/berkeleynerd/silver/tmp/named-array-parameters-410')
sys.path.insert(0,str(W/'scripts'))
from platforms import native_layout
from run_history import ManagedRun,allocation_report
R=Path(__file__).resolve().parent
cmd=[sys.executable,str(R/'launch.py')]
inputs={'scope':['expression464-producer-applicability'],'review_commit':'257ec7797f6814377e2027e27936cf7d28f188ca','sha256':{str(p.relative_to(R)):hashlib.sha256(p.read_bytes()).hexdigest() for p in [R/'launch.py',*sorted(p for p in (R/'inputs').rglob('*') if p.is_file())]}}
with ManagedRun(native_layout(),'claude-review',cmd,inputs,[R/'run'],workers=1,task='#464 producer applicability review',evidence=[R/'run']) as run:
    print('Managed run: '+run.run_id,flush=True); print(allocation_report(run.record),flush=True)
    subprocess.run(cmd,check=True,pass_fds=run.pass_fds)
