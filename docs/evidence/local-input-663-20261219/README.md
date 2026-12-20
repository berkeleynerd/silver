# Choosing a line size for the two-room dungeon

[#661](https://github.com/berkeleynerd/silver/issues/661) · Linux x86-64 · 2026-12-19 · [Measurements](results.json) · [Driver](payload.py)

**Recommendation.** Allow 64 printable ASCII bytes followed by LF.
Budget 112 single-byte attempts per call. The delimiter can still arrive
on the last attempt after 47 excess bytes. At 16 bytes, `unlock iron door`
fits exactly but `unlock door with key` does not. Both larger sizes
accommodate that growth. No command here needs 128 bytes. Moving from
64 to 128 costs a further 64 source bytes in the initialized buffer and
up to 64 more reads per call. A single blocking read has no time bound.

## What fits in 4,096 source bytes

| Payload | Attempts | Original dispatch | 16-byte alias | 20-byte alias | Proposed read with 16-byte alias | Live Ada with 16-byte alias |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 64 | 2,485 | 2,560 | 2,564 rejected | 2,593 | 2,605 |
| 64 | 112 | 2,533 | 2,608 | 2,612 | 2,641 | 2,653 |
| 128 | 176 | 2,597 | 2,672 | 2,676 | 2,705 | 2,717 |

The three dispatch controls replace the read by `null;`. Each alias
is a separate addition to the [key game](../local-command-659-20261219/key.adb)
using exact length and a static slice. Only the 20-byte slice of a
16-byte buffer failed `silver check` among those controls. The last
two columns were both rejected in all rows by the baseline compiler.
They replace the no-op with `Silver_IO.Read_Line (Line, N, Status);`
or the experimental Console import and call. Counts cover Main including
spaces and comments. All use zero of the 63 charged operators.

## Isolated Ada/SPARK measurements

| Payload | Proof seconds | Build seconds | Proof tree MiB | gnatwhy3 MiB | Largest work order in bytes |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 10.776 | 0.640 | 207.5 | 114.8 | 953,485 |
| 64 | 9.058 | 0.614 | 205.6 | 114.1 | 1,029,277 |
| 128 | 9.807 | 1.778 | 206.0 | 116.4 | 1,130,368 |

Each fresh run discharged 17 flow and 56 proof checks, with 207 proved
Why3 goal nodes. Each executable passed all 15 observation cases. No
resource guard tripped. Each size was measured once in the order shown.
Proof tree is sampled RSS summed across processes and can double-count
shared pages. The next column shows a single gnatwhy3 process. Sampling
at roughly 25 ms intervals can miss short peaks. These runs provide no
evidence of a consistent timing advantage for any size.

The driver keeps the [#659 reader](../local-command-659-20261219/README.md)
except for the two bounds. All three Mains have the same additional
16-byte alias. The 20-byte phrase is an unknown command in these
executables when it fits. The alternating pipe test waits for each of
nine replies, checks that a key is required, collects it, opens the door
and reaches the tower. Other cases check the size boundary, LF on the
last attempt and one later, an apparent command after the cutoff,
EOF, read errors, raw bytes and turn exhaustion.

This experiment only sizes the payload. The probe accepts raw bytes,
including nonprintable input. Its proved postcondition covers count,
status and padding. The game stops after a read error or exhausted budget
but the reader itself can be called again. It reports overlong EOF as
ordinary excess and leaves exit status zero on input failure. The
production reader must enforce printability, remember terminal outcomes
independently of the caller and implement the specified process status.
These observations establish neither stream correspondence nor Silver
admission or assurance.

## Reproduction

The [#659 fixtures](../local-command-659-20261219/) came from
`cfe3202adf574c7d26580a30c9e742acbe469d2b`. The bootstrapped checkout
was `225b10334be832597c8603ca6a8d547a2bd0c88c`, with matching source,
compiler scripts and proofs. The driver checks the existing compiler,
prover and runtime digests against the earlier capture. Use that
bootstrapped checkout with the two evidence directories available
separately. Inspect `python3 -B scripts/dev.py paths` and
`python3 -B scripts/dev.py runs status` first. Set `CPU` to a free
guest CPU, `P` to the absolute directory containing this driver and
`E` to the absolute #659 fixture directory.

```sh
set -eu
ulimit -s 65536
out=$(mktemp -d)
tools=$PWD/.silver/linux-x86_64
taskset -c "${CPU:?}" python3 -B scripts/dev.py tool --task '#661' --jobs 1 \
    --resource-reason "host's eight-CPU allocation shared for #661" --workspace "$out" \
    --input "$E" --input "$P/payload.py" --input "$tools/image-tools/bin/gnatprove" \
    --input "$tools/compiler/bin/silver" --input "$PWD/src/silver_io.ads" \
    --input "$PWD/src/silver_io.adb" --input "$PWD/src/silver_output_libc.ads" \
    -- python3 -B "$P/payload.py" "$PWD" "$E" "$out"
cat "$out/results.json"
```

The experiment used managed run `20261219T201929-a8b891254f10` on
guest CPU 6 with one worker. The [measurement helper](../local-command-659-20261219/measure.py)
requires at least 24 GiB available memory and 4 GiB free on both work
and temporary filesystems. It stops after 240 seconds per proof or build,
over 12 GiB sampled tree RSS, below 12 GiB available memory or below 3 GiB
free disk. The [report checks](../local-command-659-20261219/review.py)
verify all four units and Why3 goal nodes, with the same three overwritten
initializer warnings allowed as in #659. The isolated GNATprove FSF 16.1.0
run uses level 2, 100,000 steps, 4,000 MiB per prover, no unrolling and
no inlining. It is an experimental run. No production limits changed.
