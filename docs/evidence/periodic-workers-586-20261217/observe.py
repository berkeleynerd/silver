"""Sample the one-byte Boolean of the test child, on Linux x86-64."""
from pathlib import Path
import subprocess,os,time,sys,hashlib,json,re,signal
binary=Path(sys.argv[1]).resolve(strict=True)
def run(*args):
 return subprocess.check_output([*args,str(binary)],text=True)
assert 'DYN (Position-Independent Executable file)' in run('readelf','-h')
symbol,=re.findall(r'^([0-9a-f]+) B protected_example__gate$',run('nm','-n'),re.M)
sig=run('objdump','-d','--disassemble=protected_example__gate__signalN')
assert all(op in sig for op in ('movzbl (%rax),%eax','xor    $0x1,%eax','mov    %dl,(%rax)'))
task=run('objdump','-d','--disassemble=protected_example__producerTKB')
print(task,sig,flush=True)
def ms():return (time.monotonic_ns()-start)/1e6
start=time.monotonic_ns()
with subprocess.Popen([binary],stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as child:
 try:
  proc=Path('/proc')/str(child.pid)
  # Wait for exec and task activation. No writes, stop or injection.
  while len(list((proc/'task').iterdir()))!=2:
   assert child.poll() is None and ms()<2000
   time.sleep(.001)
  maps=(proc/'maps').read_text().splitlines()
  base,=[int(line.split('-')[0],16) for line in maps
         if line.endswith(' '+str(binary)) and int(line.split()[2],16)==0]
  samples=[]
  with (proc/'mem').open('rb',buffering=0) as fd:
   while ms()<1250:
    before=ms()
    byte=os.pread(fd.fileno(),1,base+int(symbol,16))
    assert byte in (b'\0',b'\1') and child.poll() is None
    samples.append([before,ms(),byte[0]])
    time.sleep(.002)
 finally:
  child.terminate()
  try:
   out,err=child.communicate(timeout=3)
  except subprocess.TimeoutExpired:
   child.kill()
   out,err=child.communicate()
   raise
edges=[[a[0],b[1],b[2]] for a,b in zip(samples,samples[1:]) if a[2]!=b[2]]
print(json.dumps(dict(sha256=hashlib.sha256(binary.read_bytes()).hexdigest(),samples=len(samples),
 initial=samples[0],last=samples[-1],exit=child.returncode,edges_ms=edges,stdout=out.decode(),stderr=err.decode()),indent=2))
assert not out and not err and child.returncode==-signal.SIGTERM
assert samples[0][2]==0 and 10<=len(edges)<=13
