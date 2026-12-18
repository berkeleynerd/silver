"""Drive one controlled Silver sample child at a time. Linux x86-64 only."""
from pathlib import Path
import errno, hashlib, json, os, re, select, signal, struct, subprocess, sys, time

HERE = Path(__file__).resolve().parent
BINARY = Path(sys.argv[1]).resolve(strict=True)
LIBRARY = Path(sys.argv[2]).resolve(strict=True)
U = 2**63 - 1
H = U - 15_811_200 * 10**9
P = 100_000_000
gate, = re.findall(r"^([0-9a-f]+) B protected_example__gate$",
                   subprocess.check_output(["nm", "-n", BINARY], text=True), re.M)
assert "DYN (Position-Independent Executable file)" in subprocess.check_output(
    ["readelf", "-h", BINARY], text=True)
assert __debug__ and sys.platform == "linux"


def probe(name, start, schedule, *, exhausted=False):
    """Each item supplies Check_Time and the requested mocked return sequence."""
    history = []
    with subprocess.Popen([BINARY], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, env={**os.environ, "LD_PRELOAD": str(LIBRARY)},
                          start_new_session=True) as proc:
        try:
            base = Path("/proc") / str(proc.pid)
            def pending():
                address, = [int(line.split("-")[0], 16)
                            for line in (base / "maps").read_text().splitlines()
                            if line.endswith(" " + str(BINARY)) and int(line.split()[2], 16) == 0]
                with (base / "mem").open("rb", buffering=0) as memory:
                    return os.pread(memory.fileno(), 1, address + int(gate, 16))[0]

            def exchange(event, flag, reply):
                assert select.select([proc.stdout], [], [], 3)[0], (name, "timeout", history)
                message = os.read(proc.stdout.fileno(), 24)
                assert len(message) == 24, (name, message, history)
                row = struct.unpack("=qqq", message)
                actual = pending()
                history.append([*row, actual, reply])
                assert row == event and actual == flag, (name, history)
                if reply is not None:
                    os.write(proc.stdin.fileno(), struct.pack("=q", reply))

            clock = (1, 0, 0)
            exchange(clock, 0, start)
            target, previous = start, start
            for index, (sample, replies) in enumerate(schedule):
                target += P
                assert target <= H and previous <= sample <= U
                assert bool(replies) == (sample < target)
                exchange(clock, index % 2, sample)
                if replies:
                    assert replies[-1] == errno.ETIMEDOUT and errno.ETIMEDOUT not in replies[:-1]
                    for result in replies:
                        exchange((2, *divmod(target, 10**9)), index % 2, result)
                previous = max(target, sample)
            expected = len(schedule) % 2
            if exhausted:
                assert target + P > H
                # A further wait would first request a new internal clock sample.
                assert not select.select([proc.stdout], [], [], .075)[0], (name, history)
                assert len(list((base / "task").iterdir())) == 2 and pending() == expected
            else:
                assert target + P <= H
                exchange(clock, expected, None)
        finally:
            os.killpg(proc.pid, signal.SIGTERM)
            try:
                proc.wait(timeout=2)
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
                raise
        assert proc.returncode == -signal.SIGTERM and not proc.stderr.read()
    return dict(name=name, origin=start, history=history, final_flag=expected, exhausted=exhausted)


timeout = [errno.ETIMEDOUT]
retry = [0, errno.EINTR, errno.ETIMEDOUT]
cases = [
    probe("equality twice", H - 2*P, [(H - 2*P, timeout), (H - P, timeout)], exhausted=True),
    probe("equality once", H - P, [(H - P, retry)], exhausted=True),
    probe("past threshold", H - P + 1, [], exhausted=True),
    probe("at ceiling", H, [], exhausted=True),
    probe("at time last", U, [], exhausted=True),
    probe("due at ceiling", H - P, [(H, [])], exhausted=True),
    probe("late wrap", H - P, [(H + 1, [])], exhausted=True),
    probe("latest sample", H - P, [(U, [])], exhausted=True),
    probe("catch up three", 0, [(3*P + 1, [])]*3 + [(3*P + 1, retry)]),
    *[probe("fraction " + str(n), 10**9 + n - P, [(10**9 + n - P, retry)])
      for n in (0, 1, 999_999_999)],
]
print(json.dumps(dict(binary=hashlib.sha256(BINARY.read_bytes()).hexdigest(),
                      fixture=hashlib.sha256(LIBRARY.read_bytes()).hexdigest(),
                      cases=cases), indent=2))
