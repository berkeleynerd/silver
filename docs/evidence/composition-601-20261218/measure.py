"""Run with dev.py tool in a fresh, exclusive Linux scratch workspace."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import time
import cases

MIB = 1024 * 1024
OPTIONS = ['--subdirs=explore/measure', '-U', '--mode=all', '--report=all',
           '--warnings=continue', '--checks-as-errors=on', '--level=2',
           '--prover=cvc5,z3,altergo', '--steps=100000', '--timeout=0',
           '--memlimit=1000', '--no-loop-unrolling', '--no-inlining', '--debug-save-vcs', '-v', '-j1']


def available():
    return int(next(line.split()[1] for line in Path('/proc/meminfo').read_text().splitlines()
                    if line.startswith('MemAvailable:'))) // 1024


def sample(pid):
    total, why, count = 0, 0, 0
    stack, seen = [pid], set()
    while stack:
        child = stack.pop()
        if child in seen:
            continue
        seen.add(child)
        path = Path('/proc') / str(child)
        try:
            for task in (path / 'task').iterdir():
                stack.extend(map(int, (task / 'children').read_text().split()))
            rss = int((path / 'statm').read_text().split()[1]) * os.sysconf('SC_PAGE_SIZE')
            name = (path / 'comm').read_text().strip()
        except (OSError, IndexError):
            continue
        total += rss
        if name == 'gnatwhy3':
            why = max(why, rss)
            count += 1
    return total, why, count


def hashed(inputs):
    return {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs}


def measure(out, prover, label):
    n, k, stage = label.split('-')
    root = out / (n + '-' + k + ('-fresh' if stage == 'fresh' else ''))
    if stage in ('base', 'fresh'):
        assert not root.exists()
    else:
        assert (root / 'obj').is_dir()
    cases.emit(root, int(n), int(k.rstrip('p')), 'private' if stage in ('edit', 'fresh') else 'base', k.endswith('p'))
    src = sorted((root / 'src').glob('*.ad?'))
    inputs = hashed(src + [root / 'probe.gpr'])
    free = available()
    disk = min(shutil.disk_usage(p).free for p in [out, '/tmp']) // MIB
    assert free >= 24576 and disk >= 4096 and len(os.sched_getaffinity(0)) == 1
    command = [prover, '-P', str(root / 'probe.gpr'), *OPTIONS]
    peak = why = samples = why_samples = 0
    minimum = free
    stopped = ''
    print(label, 'starting', free, 'MiB available', flush=True)
    with (out / (label + '.log')).open('w') as log:
        start = time.monotonic()
        process = subprocess.Popen(command, stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
        try:
            while process.poll() is None:
                total, high, count = sample(process.pid)
                peak, why = max(peak, total), max(why, high)
                samples += 1
                why_samples += int(count > 0)
                minimum = min(minimum, available())
                if peak > 12288 * MIB or minimum < 12288:
                    stopped = 'memory'
                if time.monotonic() - start > 240:
                    stopped = 'time'
                if min(shutil.disk_usage(p).free for p in [out, '/tmp']) < 3072 * MIB:
                    stopped = 'disk'
                if stopped:
                    break
                time.sleep(.025)
        finally:
            if process.poll() is None:
                os.killpg(process.pid, signal.SIGTERM)
                try:
                    process.wait(5)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
    assert inputs == hashed(src + [root / 'probe.gpr'])
    elapsed = round(time.monotonic() - start, 3)
    report = root / 'obj/explore/measure/gnatprove'
    row = dict(case=label, input_sha256=inputs, source_bytes=sum(x.stat().st_size for x in src),
               available_mib=free, disk_mib=disk, min_available_mib=minimum, tree_rss_bytes=peak,
               gnatwhy3_rss_bytes=why, samples=samples, gnatwhy3_samples=why_samples,
               elapsed_seconds=elapsed, exit=process.returncode, stop=stopped)
    if process.returncode == 0 and not stopped:
        dest = out / (label + '-reports')
        dest.mkdir()
        for f in report.iterdir():
            if f.suffix in ('.spark','.out','.ali','.gnat-json','.sarif'):
                shutil.copy2(f,dest/f.name)
        whyfiles = list(dest.glob('*.gnat-json'))
        reports = list(dest.glob('*.spark'))
        data = [json.loads(p.read_text()) for p in reports]
        smt = list(report.rglob('*.smt2'))
        row.update(smt_files=len(smt), smt_bytes=sum(f.stat().st_size for f in smt),
                   max_smt_bytes=max((f.stat().st_size for f in smt), default=0),
                   report_sha256=hashed(sorted(dest.iterdir())),
                   spark_bytes=sum(p.stat().st_size for p in reports),
                   work_orders=len(whyfiles), max_order=max((p.stat().st_size for p in whyfiles),default=0),
                   order_bytes=sum(p.stat().st_size for p in whyfiles),
                   checks=sum(len(a['proof']) for a in data), units=len(data),
                   flow_rows=sum(len(a['flow']) for a in data))
    (out/(label+'.json')).write_text(json.dumps(row,indent=2)+'\n')
    print({k:v for k,v in row.items() if not k.endswith('sha256')},flush=True)
    if process.returncode or stopped:
        print((out/(label+'.log')).read_text()[-1500:],flush=True)
        raise SystemExit(1)


if __name__ == '__main__':
    for label in sys.argv[3:]:
        measure(Path(sys.argv[1]), sys.argv[2], label)
