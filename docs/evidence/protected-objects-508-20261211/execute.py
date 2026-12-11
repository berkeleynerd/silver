from pathlib import Path
import hashlib
import json
import subprocess

root=Path(__file__).resolve().parent
expected={
 'counter-ravenscar-io':' 0\n 100\n 100\n',
 'counter-production-io':' 0\n 100\n 100\n',
 'mailbox-production-io':' 0\nFALSE\n 2147483647\nTRUE\n 0\nFALSE\n-2147483648\nTRUE\n',
 'mailbox-production-in-io':' 0\nFALSE\n 2147483647\nTRUE\n 0\nFALSE\n-2147483648\nTRUE\n',
 'singleton-production-in-io':' 0\n 42\n-2147483648\n',
 'singleton-production-io':' 0\n 42\n-2147483648\n',
 'low-ceiling-control':' 0\n 100\n 100\n',
}
for name, stdout in expected.items():
 case=root/'cases'/name
 exe=case/'out/bin/native/main'
 if not exe.is_file():
  continue
 command=['taskset','-c','0-3',str(exe)]
 result=subprocess.run(command,capture_output=True,timeout=10)
 record={'command':command,'stdout':result.stdout.decode(),'stderr':result.stderr.decode(),
    'returncode':result.returncode,'expected_stdout':stdout,
    'matches_expected':result.stdout==stdout.encode() and not result.stderr and result.returncode==0,
    'executable_sha256':hashlib.sha256(exe.read_bytes()).hexdigest()}
 (case/'execution.json').write_text(json.dumps(record,indent=2)+'\n')
 print(name,record['returncode'],record['matches_expected'])
 assert record['matches_expected'],name
