# Native window and position experiment

[Silver #684](https://github.com/berkeleynerd/silver/issues/684) within
[#89](https://github.com/berkeleynerd/silver/issues/89) · Linux x86-64 · 2026-12-20

## What is checked

The original-source requirement here is exact byte equality and stable
zero-based positions across reads. The experiment starts with an externally
supplied read outcome for **one** source. Its caller owns source identity.

- [Positions](src/positions.ads) encodes a byte index as
  `depth × 2³¹ + block × 8 + within`. One [allocation](src/positions.adb)
  per completed 2 GiB grows an owned chain. The block field runs from zero
  through 2²⁸ − 1, the byte offset from zero through seven. The proofs use
  mathematical integers only in static ghost code. Each advance adds one
  to the index and increments the block ordinal exactly on offset carry.
  Reset frees the chain iteratively. No executable aggregate length or
  one-past array index is needed.
- [Windows](src/windows.ads) allows refill only after consumption.
  While reading, one to eight data bytes are copied exactly at any String
  lower bound. Only empty EOF ends successfully. Empty or oversized data,
  nonempty EOF and faults fail. Both terminal states absorb later input.
  [Take](src/windows.adb) consumes one byte, preserving the window.
  Feed proves after every iteration that the emitted prefix equals the
  window prefix and the index has advanced by its length. Thus any finite
  sequence of valid data events emits their concatenation in order by
  induction, regardless of short reads. The native checks cover the steps
  and the loop inside one Feed.
- [Compare](src/exercise.adb) checks two arbitrary valid chunks against
  original slices at the same cuts, then requires EOF. Its contract rules
  out accepting identical bytes followed by a fault. The tests include
  bytes 0 and 255 across a block, a carry at exactly 2³¹, and
  `nu` / `ll;--end` split there, with the first String ending at
  `Positive'Last`. The caller rejects a changed byte. Six terminal cases
  are followed by more data. Large positions are seeded arithmetically.

This SPARK prototype assumes the supplied chunks really are successive
original bytes, fresh cursor state for each source, and successful memory
allocation. It does not verify file I/O, storage exhaustion, identity
assignment, comparison across different read boundaries, lexical handling
of the token or comment, retained spans, compiler integration or Lean
correspondence.
One live position costs one cell per completed 2 GiB plus fixed state.
Saving many positions with separate chains would multiply that cost.

## Evidence and replay

Fresh experimental GNATprove 16.1.0 run `20261220T100245-16319a8c0750`
took 44.0 s managed, including 21.9 s in the tool phase. All 152 reported
checks passed with zero justifications. The external runtime body of
`Ada.Unchecked_Deallocation` is outside analysis. GNATprove checked
ownership, transfer, dereferences and release at the client. The
[summary](result.json) retains internal diagnostics on big integer
validity, recursive contracts and array initialization. The check names
are producer rule identifiers, including those for successful checks.

| Unit | Flow | Proof |
| --- | ---: | ---: |
| Positions | 10 | 32 |
| Windows | 11 | 36 |
| Exercise | 16 | 47 |

Managed build and test `20261220T100357-a5fb9e362317` took 14.2 s,
including 1.0 s for report inspection, compilation and execution. Exercise
returned zero with empty stdout and stderr. Both managed input records
match all six retained source and project digests. The runner checkout
was `ac4519e3a9` with the same scripts and Alire manifest as `3d0aa56420`.

Earlier pilots hit contract syntax errors, a runtime reference to static
ghost code, a timeout checking a reused pointer for leaks and two unused
outputs in the caller. Using a static termination variant, scoping each
detached pointer to one iteration and calling Refill directly for the
terminal event resolved these. The final sources had fresh object and
proof directories. This is isolated research outside product validation.

From a configured checkout, select an unused two-CPU mask. These runs
used CPUs 2–3, a 64 MiB stack, GNAT 16.1.0, GPRbuild package 26.0.1 (banner 26.0.0) and Python
3.14.8. The managed runner supplies the two GNATprove workers.
[The checker](check.py) examines the three reports, compares the scratch
inputs byte for byte with this directory, builds with assertions and
overflow checks, runs Exercise and checks input stability again.

```sh
set -eu
taskset -c 2,3 python3 -B scripts/dev.py paths
taskset -c 2,3 python3 -B scripts/dev.py runs status --task '#684'
ulimit -S -s 65536
d=$PWD/docs/evidence/segmented-positions-20261220/native
run=$(mktemp -d)
cp -r "$d/src" "$d/probe.gpr" "$run"
taskset -c 2,3 python3 -B scripts/dev.py tool --task '#684' --jobs 2 \
  --resource-reason "host's eight-CPU allocation" \
  --workspace "$run/obj" --input "$run/src" --input "$run/probe.gpr" -- \
  gnatprove -P "$run/probe.gpr" --subdirs=explore/positions -U \
  --mode=all --report=all --warnings=error --checks-as-errors=on \
  --level=2 --timeout=60 --memlimit=4000 --no-loop-unrolling \
  --no-inlining --steps=100000
taskset -c 2,3 python3 -B scripts/dev.py tool --task '#684' --jobs 2 \
  --workspace "$run/obj" --input "$run/src" --input "$run/probe.gpr" \
  --input "$run/obj/explore/positions/gnatprove" --input "$d/check.py" \
  --input "$d/src" --input "$d/probe.gpr" -- python3 -B "$d/check.py" "$run"
cmp "$d/result.json" "$run/obj/result.json"
```
