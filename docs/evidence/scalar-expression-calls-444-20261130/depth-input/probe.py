from pathlib import Path
import resource
import subprocess
import sys

samples = Path(__file__).resolve().parent
checkout = samples.parents[1]
applications = [checkout / value / '.silver/linux-x86_64/compiler/bin/silver' for value in sys.argv[1:]]
cases = sorted(samples.glob('*.adb'), key=lambda path: len(path.read_bytes()))
assert cases and applications
print('stack', resource.getrlimit(resource.RLIMIT_STACK), flush=True)
for executable in applications:
    for source in cases:
        answer = subprocess.run([executable, 'check', source], stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        print(executable.resolve(), source.name, len(source.read_bytes()), answer.returncode, answer.stdout.strip(), flush=True)
