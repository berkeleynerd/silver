"""Exercise the actual Linux binaries, comparing raw bytes and process status."""
import os
from select import select
from subprocess import PIPE, Popen, run

ROUTE = b"look\ngo north\nlook\njump\n" + b"go south" + b" " * 9 + b"\nlook\n"
KEYS = (b"look\ngo north\ninventory\nunlock\ntake key\ntake key\ninventory\nunlock\n"
        b"go north\nlook\njump\n" + b"go south" + b" " * 9 + b"\nlook\n")
SCRIPTS = {
    "rooms": (ROUTE, b"Hall\nMoved\nTower\nUnknown\nToo long\nTower\n"),
    "key": (KEYS, b"Hall\nLocked\nEmpty\nNeed key\nTaken\nNothing here\nKey\nOpened\n"
                  b"Moved\nTower\nUnknown\nToo long\nTower\n"),
}


def examples(game):
    yield "matching", *SCRIPTS[game]
    yield "eof", b"", b""
    yield "blank", b"\nlook\n", b"Unknown\nHall\n"
    yield "partial", b"look\nlook", b"Hall\nIncomplete\n"
    yield "exact", b"x"*16 + b"\nlook\n", b"Unknown\nHall\n"
    yield "excess", b"x"*17 + b"\nlook\n", b"Too long\nHall\n"
    yield "partial16", b"x"*16, b"Incomplete\n"
    yield "partial17", b"x"*17, b"Too long\n"
    yield "recover63", b"x"*63 + b"\nlook\n", b"Too long\nHall\n"
    yield "stop64", b"x"*64 + b"\nlook\n", b"Input limit\n"
    yield "stop64eof", b"x"*64, b"Input limit\n"
    yield "suffix", b"x"*17 + b"look\nlook\n", b"Too long\nHall\n"
    yield "raw", b"look\r\nlook\x00\nlook \nlook\xff\nlook\n", b"Unknown\n"*4 + b"Hall\n"
    yield "turn-limit", b"look\n"*17, b"Hall\n"*16
    if game == "rooms":
        yield "return", b"go south\ngo north\ngo north\ngo south\nlook\n", (
            b"No exit\nMoved\nNo exit\nMoved\nHall\n")
        yield "false-move", b"go north \ngo north" + b"x"*9 + b"\nlook\n", (
            b"Unknown\nToo long\nHall\n")
    else:
        yield "locked", b"take key \ntake key" + b"x"*9 + b"\nunlock\ngo north\nlook\n", (
            b"Unknown\nToo long\nNeed key\nLocked\nHall\n")
        yield "return", b"take key\ngo north\nunlock\ngo north\nunlock\ngo south\ninventory\n", (
            b"Taken\nLocked\nOpened\nMoved\nAlready open\nMoved\nKey\n")


def check(condition, label):
    if not condition:
        raise ValueError(label)


def turns(binary):
    # Supply the next command only after observing the previous flushed reply.
    with Popen([binary], stdin=PIPE, stdout=PIPE, stderr=PIPE, bufsize=0) as p:
        try:
            for chunks, reply in [([b"lo", b"ok\n"], b"Hall\n"),
                                  ([b"go ", b"north\n"], b"Moved\n"),
                                  ([b"look\n"], b"Tower\n")]:
                for chunk in chunks:
                    p.stdin.write(chunk)
                seen = b""
                while len(seen) < len(reply):
                    check(select([p.stdout], [], [], 3)[0], "reply timeout")
                    part = os.read(p.stdout.fileno(), 128)
                    check(part, "unexpected EOF")
                    seen += part
                check(seen == reply, repr(seen))
            p.stdin.close()
            check(p.wait(timeout=3) == 0 and not p.stderr.read() and not p.stdout.read(), "end")
        finally:
            if p.poll() is None:
                p.kill()


def exercise(binary, game, mode):
    script = mode == "script"
    passed = []
    for label, payload, expected in examples(game):
        result = run([binary], capture_output=True, input=b"" if script else payload, timeout=3)
        check((result.returncode, result.stdout, result.stderr) == (0, expected, b""),
              (game, label, result))
        passed.append(label)
        if script:
            break
    if not script:
        # An open directory descriptor gives a real Linux read error, distinct from EOF.
        fd = os.open(".", os.O_RDONLY | os.O_DIRECTORY)
        try:
            result = run([binary], stdin=fd, capture_output=True, timeout=3)
            check((result.returncode, result.stdout, result.stderr) == (0, b"Read error\n", b""), result)
            passed.append("read-error")
        finally:
            os.close(fd)
        # Leave the writer open. Linux returns EAGAIN after the prefix.
        rd, wr = os.pipe()
        try:
            os.set_blocking(rd, False)
            os.write(wr, b"look")
            result = run([binary], stdin=rd, capture_output=True, timeout=3)
            check((result.returncode, result.stdout, result.stderr) == (0, b"Read error\n", b""), result)
            passed.append("prefix-error")
        finally:
            os.close(rd)
            os.close(wr)
        if game == "rooms":
            turns(binary)
            passed.append("alternating")
    with open("/dev/full", "wb") as sink:
        result = run([binary], input=b"look\n", stdout=sink, stderr=PIPE, timeout=3)
        check(result.returncode == 1 and not result.stderr, "write failure")
        passed.append("write-error")
    return passed
