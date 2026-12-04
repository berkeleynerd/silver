from pathlib import Path
import resource
import subprocess

samples = Path(__file__).resolve().parent
executable=samples.parents[1]/'.silver/linux-x86_64/compiler/bin/silver'
cases=sorted(samples.glob('*.adb'))
assert len(cases) == 11
print('stack', resource.getrlimit(resource.RLIMIT_STACK), 'cases', len(cases), flush=True)
for source in cases:
    expected = 2 if source.name.startswith('reject-') else 0
    answer = subprocess.run([executable, 'check', source], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(source.name, len(source.read_bytes()), expected, answer.returncode, answer.stdout.strip(), flush=True)
    assert answer.returncode == expected
