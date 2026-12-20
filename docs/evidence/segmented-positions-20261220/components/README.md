# What does focusing on one package isolate?

[Silver #684](https://github.com/berkeleynerd/silver/issues/684) · Linux x86-64 · 2026-12-20

**The root proof stayed small. Its source dependencies grew with the
chain.** Each fresh `gnatprove -u root.adb` checked Root alone. Its ALI
listed every transitive package specification. At eight layers Main's
build ALI likewise listed all eight layer specifications. Separate
invocations still need to represent the sources each frontend loads.
The [oversized Main](../../../research/source-cap.md#sparse-source)
alone runs into the pinned reader's signed length conversion.

## The comparison

[The generator](measure.py) fixes Main and Root. Main calls Root.Step,
which calls Layer1.Step and so on. Each specification gives its return
subtype by reference to the next package's subtype. The last defines
`Integer range 0 .. 99`. Each ordinary body returns Y + 1 for
Y in 0 .. 98 and zero otherwise. The last body takes Y from its argument.
Earlier bodies take Y from the next call's result. This is an isolated Ada/SPARK
experiment. The Oracle's exact-source requirement motivates using the same
files throughout each case. Fresh proof directories separate the focused
invocation from `gnatprove -U` over the whole project and from the build.

| Layers under Root | Ada bytes | Files accessed in each proof | Focus / whole proof ALIs | Focus / whole .spark reports | Whole flow / proof checks | Whole CVC5 calls | Whole largest / total SMT bytes |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 885 | 5 | 2 / 3 | 1 / 3 | 2 / 4 | 8 | 1,662 / 9,996 |
| 4 | 2,082 | 11 | 5 / 6 | 1 / 6 | 5 / 10 | 20 | 1,672 / 29,643 |
| 8 | 3,678 | 19 | 9 / 10 | 1 / 10 | 9 / 18 | 36 | 1,672 / 55,839 |

- Linux inotify recorded access to every original file during each
  invocation, including Main. This directory observation cannot attribute
  reads to individual processes, distinguish project discovery from parsing
  or establish how many bytes were resident together. The proof ALI count
  includes the units in the final gnatprove directory only. Each layer's
  ALI lists its body. Root's own dependency records include its spec and
  body and all layer specs. The same records occur in the build.
- Each focus produced one flow check for termination and two proof checks
  at `root.adb:6:19` for overflow and result range. Each required a lower
  and an upper bound. The four captured SMT inputs had 1,591, 1,595,
  1,661 and 1,662 bytes. Each matched its whole-project counterpart
  byte for byte at the same depth. Across depths only a
  generated temporary name changed. The tasks use a function symbol and
  the guarded result bound. The independent guard in Root already bounds
  the addition. This small family supplies no upper bound for arbitrary
  bodies, declarations or applications. The whole runs also produced a
  Main report with zero local checks.
- Root.Step's safety claim assumes Layer1.Step effects and safety.
  The whole reports repeat that edge down to the last layer. Changing
  only the last guard's upper bound from 98 to 99 in the eight-layer
  case left Root's focused proof successful with identical SMT inputs.
  Whole analysis exited 1 at `layer8.adb:6:19`, with the final Step safety
  claim absent. The allowed input 99 gives 100, outside the declared
  result. Main happens to supply 3. The control was never built.
- All three successful whole runs were followed by fresh GPRbuild
  compilation, binder generation, binder compilation, linking and execution.
  The link included Main, the binder object, Root and every layer.
  Each executable returned zero silently. Execution is a smoke test.

## Evidence and replay

The [archive](cases.json.xz) retains the exact generated files, access
sets, status and timings, ALI unit and dependency lines, parsed SPARK
reports, captured CVC5 SMT inputs and successful link object names.
[The audit](audit.py) checks these against the templates, verifies
reported sites, claim edges and focused task comparisons, and reproduces
the table counts. It relies on the producer for correct translation.
The generator checks source contents after each proof and again after
the build and execution. During archiving, the audit checks the binder
and linker commands in the build log. The raw build log and executables
stay outside the archive.

Managed run `20261220T100912-ad4d06126870` took 28.8 s, including
16.9 s in the tool phase. It used the configured Linux GNAT and GNATprove
16.1.0 installation, GPRbuild 26.0.1, Python 3.14.8, two CPUs and workers,
64 MiB stack, no loop unrolling or inlining, and CVC5 with 100,000 steps,
60 s and 4,000 MiB. [The existing observer](../../source-cap-623-20261220/native/overlay.py)
copies solver inputs in a private experimental installation. No product
proof or reuse claim follows from these runs.

Run `python3 -B audit.py` here for offline verification. For a fresh
measurement use the configured checkout root and an available CPU pair.

```sh
set -eu
taskset -c 4,5 python3 -B scripts/dev.py paths
taskset -c 4,5 python3 -B scripts/dev.py runs status --task '#684'
d=$PWD/docs/evidence/segmented-positions-20261220/components
scratch=$(mktemp -d)
ulimit -S -s 65536
taskset -c 4,5 python3 -B scripts/dev.py tool --task '#684' --jobs 2 \
  --workspace "$scratch/out" --input "$d/measure.py" \
  --input "$d/../../source-cap-623-20261220/native" -- \
  python3 -B "$d/measure.py" "$scratch/out"
taskset -c 4,5 python3 -B "$d/audit.py" "$scratch/out" "$scratch/cases.json.xz"
```
