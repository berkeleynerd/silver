from pathlib import Path
import hashlib,json,subprocess,sys
W=Path('/home/canto/src/github.com/berkeleynerd/silver/tmp/named-array-parameters-410')
sys.path.insert(0,str(W/'scripts'))
from platforms import native_layout
from run_history import ManagedRun,allocation_report
R=Path(__file__).resolve().parent
cmd=[sys.executable,str(R/'launch.py')]
inputs={'scope':['scalar462-read-effect-design'],'review_commit':'67a4db6f188bb69a15f82224282125ef892ae693','sha256':{str(p.relative_to(R)):hashlib.sha256(p.read_bytes()).hexdigest() for p in [R/'launch.py',*sorted((R/'inputs').glob('*'))]}}
with ManagedRun(native_layout(),'claude-review',cmd,inputs,[R/'run'],workers=1,task='#462 read-effect design review',evidence=[R/'run']) as run:
    print('Managed run: '+run.run_id,flush=True); print(allocation_report(run.record),flush=True)
    subprocess.run(cmd,check=True,pass_fds=run.pass_fds)
