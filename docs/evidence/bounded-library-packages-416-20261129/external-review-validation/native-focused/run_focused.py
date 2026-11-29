import datetime, json, pathlib, subprocess, time, sys, hashlib
root=pathlib.Path.cwd()
out=root/'tmp/pr424-native-focused-20261129'
checks=[('name-allowed',['--subprogram','silver_output_profile.adb:7935']),('package-spec',['--subprogram','silver_output_profile.adb:8600']),('analyze-application',['--subprogram','silver_output_profile.adb:9609']),('analyze-model',['--subprogram','silver_output_profile.adb:9648']),('analyze',['--subprogram','silver_output_profile.adb:9650']),('is-application-member',['--subprogram','silver_output_profile.adb:9652']),('accepts-application',['--subprogram','silver_output_profile.adb:9654']),('catalogue',['--unit','silver_catalogue.adb'])]
for name,args in checks:
 command=['python3','scripts/dev.py','prove','--task','424-review-native-'+name]+args
 start=time.monotonic(); utc=datetime.datetime.now(datetime.timezone.utc).isoformat()
 print(json.dumps({'check':name,'started':utc,'command':command}),flush=True)
 with (out/(name+'.log')).open('w') as log:
  result=subprocess.run(command,stdout=log,stderr=subprocess.STDOUT)
 record={'check':name,'command':command,'started':utc,'finished':datetime.datetime.now(datetime.timezone.utc).isoformat(),'outer_returncode':result.returncode,'outer_seconds':time.monotonic()-start}
 (out/(name+'-outer.json')).write_text(json.dumps(record,indent=2)+'\n')
 print(json.dumps(record),flush=True)
 if result.returncode:
  (out/'stopped-failure.txt').write_text(name+'\n'); sys.exit(result.returncode)
(out/'all-focused-completed.txt').write_text(datetime.datetime.now(datetime.timezone.utc).isoformat()+'\n')
