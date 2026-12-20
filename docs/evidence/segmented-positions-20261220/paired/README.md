# Where the original positions survived

[Research #684](https://github.com/berkeleynerd/silver/issues/684) ·
[Source trace](../trace/README.md) · [Silver builds](../README.md#three-silver-builds)

The two 2 GiB copies contain ordinary short lines, followed by the
69-byte null Main. The [generator](inputs.py) uses spaces and LF,
including a partial last block before Main. There are no sparse zeroes.
The bytes before Main are legal trivia. Only the small controls within
the current language were presented to Silver. Larger programs and
generics here are **direct Ada/SPARK experiments**.

## A reproducible stop before proof

Both files have 2,147,483,648 bytes and SHA-256
`92b8d9da4f66d4e271888608f92febcfab6dad58c09cb76b5e6408b63e2d9229`.
The runners first check arithmetic, then compare each file byte for byte
with the generator around the tool calls. The second trial uses the
indexed naming clause from Silver in a minimal Main project.

| Path | Result for the large file | Elapsed seconds | Sampled peak tree RSS KiB |
| --- | --- | ---: | ---: |
| GNATprove, ordinary project | GPRbuild from `gpr-nmsc.adb:8983` fails at `gpr-sinput.adb:473` | 0.477 | 48,156 |
| GNATprove, indexed Main | Same failure from line 8010 | 0.418 | 46,180 |
| Indexed flow only | Same failure from line 8010 | 0.231 | 46,116 |
| GCC semantic check with reader trace | Inverted bounds, stopped by guard | 120.003 | 25,804 |
| GCC semantic check without trace | Stopped by guard | 120.010 | 25,704 |
| Direct GNAT2Why with reader trace | Inverted bounds, stopped by guard | 120.013 | 17,048 |

In each failed project run the driver exited 1. Its GPRbuild stack
agrees with the conversion of the file length to Integer in the
[source](../trace/README.md#gprbuild-can-stop-first). There is no
GNAT2Why compiler command in the corresponding log, no application
ALI and no proof report. No build followed. An initial attempt to pass
`-cargs:Ada` to the flow driver failed option parsing in both sizes.
Only the corrected command counts in the table.

[Direct GNAT2Why](reader.py) uses the installed binary with the same
Global-generation options from the signed trial on each size, in fresh
directories. It bypasses the failed discovery path for diagnosis.
Both traced readers show Main at `lo = 8192`, `hi = 8191` for the
large file. Direct GNAT2Why on the small original shows
`8192 .. 8261` and emits the ALI. Full ordinary and indexed small
projects passed proof, build and execution. The large direct trials
ended by process-group kill around the 120 s observation limit. These
stops do not establish an infinite loop, memory exhaustion, a failing
obligation or the exact first size at which a reader breaks.

## Discriminating controls

| Change | Observed result |
| --- | --- |
| Split the word `procedure` after `pro` at byte offset 4,096 of the body. End the spec in a comment without LF. | The physical range for the body was 8,192 through 12,444 including EOF, and the spec started at 16,384. Both additions at line 7, columns 15 and 51 survived through proof and build records. |
| Change one leading space to a tab, keeping the line break | Both proved and built. The proof and build ALIs retained checksum `99a09980` for both versions. A byte comparison distinguishes them. |
| Change the first increment from 1 to 2 | Analysis exited 1 with a high range warning at column 15. X = 8 gives 10. The second site still proved. No build followed. |
| Instantiate the same generic twice | Two copies used ranges 12,288–12,738 and 16,384–16,834. Both checks point to `10:19`. Instantiation lines 14 and 15 distinguish the entities, work orders and sessions. Each session contains two valid leaves. |
| Prepend 64 short lines totaling 65,536 bytes | The two proof locations advanced to `71:15` and `71:51`. |
| Move both checks from line 99,999 to 100,000 | Both cases proved and built with distinct ALI references. A future Silver reader would have to change its [five-digit decoding](../trace/README.md#what-must-still-agree-after-a-refill). |
| Use 32,765 or 32,766 columns on one line, with spaces or expanded tabs | Both shorter cases proved and built. In both longer cases the semantic check and proof driver rejected the line before reporting checks. The diagnostic says “longer than 32766 characters” even for this 32,766-column input. |

[The checker](check.py) compares each session filename with its own
GNAT2Why work order and requires the corresponding labels and split
results. ALI references locate the operand X two columns before each
addition. These checks bind the retained cases. They do not reconstruct
the semantic translation of arbitrary operations.

## Two checked locations can share one backend label

[Six probes](loci.py) put the first plus at columns 9, 262, 263,
264, 265 and 521. In the independent GCC GIMPLE dumps those columns
were 9, 6, 7, 8, 9 and 9. GNAT's [fixed hint of 252](https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/gcc/ada/gcc-interface/trans.cc#L355-L363)
leads to [eight column bits](https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/libcpp/line-map.cc#L922-L941)
for these maps. See the [position encoder](https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/libcpp/line-map.cc#L1055-L1073)
and [column extraction](https://github.com/gcc-mirror/gcc/blob/6afcc4f6da931eb93f3ab001a0dd9650ea71d1ea/libcpp/include/line-map.h#L1192-L1199).
This observation makes no general prediction for other maps or flags.

[The same-line control](collision.py) is valid Silver. Ordinary spacing
gives two distinct GIMPLE labels at `6:9` and `6:45`. With padding,
the sites at `6:9` and `6:265` both appear as `6:9`. The dump comes
from an independent instrumented build of the same application files.
It is separate from Silver's executable. Both the experimental and
Silver proof reports distinguish the two original sites. The two
probe ALIs distinguish reads at `6r7` and `6r263`. Silver's representation
JSON keeps `P.Small` at `3:268` and Main's X at `4:260`.

This is a limitation on backend location metadata even within 4,096
bytes. Silver uses [original files and proof reports](../../../../src/silver.adb#L651-L746).
We found no consumer joining proofs by GIMPLE columns and no evidence
of a missing proof or wrong executable behavior. Future source mapping
must keep an independent occurrence identity.

## Replay

Run `python3 -B check.py` here. The [archive](records.json.xz) holds
tool digests, commands, timings, sampled memory, reports, ALIs, proof
orders and sessions, selected representation output, dumps and logs.
[Packaging](archive.py) replaces local paths and drops character
previews from large-file logs. It retains the generator in place of
two 2 GiB files. The offline checker streams their digest in memory.
[Applications](../applications.py) also checks the actual Silver reports.

For new trials, use a configured Linux checkout and two free guest CPUs.
The [runner](runner.py) requires 16,000 MiB available and 6,000 MiB free
disk before each command. For both large copies allow at least 11 GiB
free initially. Each child process has a 12 GiB address-space limit and
no core dumps. The monitor samples descendants about every 20 ms. RSS
can double-count sharing and miss short peaks. It stops above 8 GiB
sampled RSS, 120 s or 16 MiB log size, or below 12,288 MiB available
memory or 4,096 MiB free disk. These are experimental safeguards.
The experimental one-worker proof uses 4,000 MiB per solver. Silver
retains its own application settings.

```sh
set -eu
python3 -B scripts/dev.py runs status --task '#684'
silver=$(python3 -B scripts/dev.py paths --field executable)
p=$PWD/docs/evidence/segmented-positions-20261220/paired
work=$(mktemp -d)
ulimit -S -s 65536
managed_probe() {
    dir=$1
    script=$2
    shift 2
    taskset -c 6,7 python3 -B scripts/dev.py tool --task '#684' --jobs 2 \
      --workspace "$work/$dir" --input "$p" --input "$silver" -- \
      python3 -B "$p/$script.py" "$work/$dir" "$@"
}
managed_probe controls runner null split space bad instances col-ok col-next \
  tabs-ok tabs-next multiline line-99999 line-100000
managed_probe loci loci "$silver"
managed_probe collision collision "$silver"
```

Only for a fresh large-file investigation with headroom, capture the
nonzero status of the guarded scan without terminating the shell.

```sh
scan_rc=0
managed_probe large runner signed || scan_rc=$?
printf 'scan status %s\n' "$scan_rc"
```

Inspect `$work/large/signed/run.json`, the reader trace and headroom
before continuing. Only after the same guarded scan outcome run these
commands in the same environment.

```sh
managed_probe large follow
managed_probe indexed indexed
managed_probe indexed reader
taskset -c 6,7 python3 -B "$p/archive.py" "$work" "$work" "$work/new.json.xz"
```

The [follow-up](follow.py) retains the scan outcome and launches
two separate commands against the same bytes. The [indexed run](indexed.py)
writes its own copy. If different versions or outcomes change the
artifacts, inspect the new records separately. The packaged checker
targets the observed layout and outcomes.
