# One Main from original bytes to executable

Linux x86-64 · 2026-12-20 · [#689](https://github.com/berkeleynerd/silver/issues/689) ·
[Conclusion and next test](../../research/main-capacity.md)

Ten application builds proved, bound, linked and ran. Two of them had
[binder warnings](#the-binder-warning). Two more inputs were rejected
as expected. No experiment admitted an original above 4,096 bytes.
The first open dependency is [predicting project discovery](discovery/README.md#what-can-be-held-fixed)
before invoking the tools.

## Controls

[family.py](family.py) generates exact ASCII with LF. The unpadded length
is 227 + 57k for k guarded steps, 1 ≤ k ≤ 4. Prefix padding consists of
63 spaces and LF per complete block of 64, then residual spaces. The
procedure's guard must preserve the range 0 through 9. `unsafe` replaces
+1 by +2, which would fail for an incoming 8. It and the 4,097-byte
`over` both exited 2 with Silver's catalogue rejection and no executable.
The control exercises admission, without attempting an unsafe build.

| Case | Bytes | Lines of + at column 18 | Why occurrences | Model bytes | Main report raw / projected bytes | Compile seconds | Sampled tree peak KiB |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| base | 284 | 8 | 447 | 17,280 | 4,456 / 3,960 | 14.143 | 518,660 |
| below | 4,095 | 67 | 447 | 17,295 | 4,460 / 3,964 | 9.222 | 514,680 |
| edge | 4,096 | 67 | 447 | 17,295 | 4,460 / 3,964 | 18.642 | 518,668 |
| twice | 4,096 | 66, 69 | 547 | 20,880 | 5,532 / 4,540 | 9.394 | 514,036 |
| three (isolated) | 4,096 | 65, 68, 71 | 647 | 24,465 | 6,604 / 5,116 | 19.018 | 518,832 |
| four | 4,096 | 64, 67, 70, 73 | 747 | 28,050 | 7,676 / 5,692 | 18.683 | 518,156 |

Only `below` and `twice` among the successful builds omitted tracing.
These times include the full Silver compile command. Tracing and capture
overhead differ. The table is unsuitable for performance comparisons.
The `below` and `edge` originals differ despite identical Main ALI checksum
`93711b32`, Update model and Main object. [Replay](replay.py) regenerates
every original and checks its manifest entry. Collection also compared
the copied file directly. The unchanged [541-byte project](../indexed-main-20261018/programs/argument/program.gpr)
selects the indexed Main and six files checked against [src](../../../src).

## Process and proof coverage

The [production driver](../../../src/silver.adb#L242-L292) enabled Ada 2022,
assertions and overflow checks. GNATprove ran project-wide, with all
reports, warnings continuing, checks as errors, level 2, CVC5/Z3/Alt-Ergo,
100,000 steps, timeout 0, 1,000 MiB, one job, no loop unrolling or
inlining. GPRbuild used one job and `-gnatdM` for native compilation.
The [archive](records.json.xz) retains the actual argument vectors
as printed by strace for selected processes, and SARIF for every success.

* In the eight traced builds, the parent opened the six companions.
  Each of the four GPRbuild processes opened the project and Main.
  [Discovery](discovery/README.md) relates these observations to GPR2
  and classic source, including native fallback and the live line table.
  The [Lean model](lean/README.md) proves the conditional position rule.
* The two selected GNAT1 invocations (data representation and native)
  each opened 28 distinct Ada paths. Both GNAT2Why passes opened 17
  apiece. Translation opened 83 distinct ALIs. The generated naming
  and mapping files, options, runtime and intermediate ALIs are additional
  inputs. Opening a path alone establishes neither full reads nor lifetime.
  Each process has its own positions. See the [source trace](../segmented-positions-20261220/trace/README.md)
  for GNAT's different reader and the risks in reusing locations.
* The adapter and vendor gnatwhy3 both opened the Update model. Each
  addition has a distinct GP_Check label and one VC_RANGE_CHECK row,
  two valid CVC5 leaves, and a matching total of 2k proved session goals.
  Each dispatch used `--rlimit=3515000`. No retries appeared for Update.
  The [retained study](retained/README.md) explains the differences from
  earlier startup and proof assumptions, counters and temporary storage.
* In all five three-step runs, [the endpoint comparison](endpoints.py)
  matches six sampled CVC5 files by tokens, including the guard, prior
  joins and lower or upper inequality. It matches the names to solver
  arguments and successful opens. It assumes stable samples, full reads
  and accurate results. It proves neither the solver's correctness nor
  the association of a particular session ordinal with a particular side.
* [The report audit](../../../scripts/check_evidence.py) checks Main,
  Silver_IO, Silver_Arguments and the two imported interfaces.
  Each run has 19 flow and 47 + k proof checks. Replay compares sites,
  unprojected trees, labels, split goals, summary and SARIF. [limits.py](limits.py)
  replaces the observed check_tree values with `{}`, retaining other
  whitespace. The largest projected library report was 33,567 bytes.
  These observed sizes leave the general [report obligations](retained/README.md#from-proof-to-executable-eligibility-212)
  open.
* The native Main ALI has 28 D records. GNATbind opened 83 distinct ALI
  paths. The linker opened Main, Silver_IO, Silver_Output_Libc and binder
  objects and libgnat.a among its inputs. All executables exited zero
  silently. This smoke test cannot observe the final value of the local
  variable.

## Predicting configuration lengths

The private-root runs used identical three-step originals, Why models,
sets of task texts, Main objects and executables. Their configuration templates matched after normalizing paths and PIDs.
Fresh PIDs and workspace names differed. For these templates let H, T and P be the byte lengths
of the installation checkout, temporary root and decimal PID. H = 96
and P = 7 here. [The calculation](limits.py) checks the constant bytes
and substitution counts for all 25 sampled files.

| GPRbuild process | Bytes per configuration | Distinct paths charged |
| --- | --- | ---: |
| Data representation | 6,281 + 8H + T + P | 1 |
| Globals | 6,445 + 9H + T + P | 1 |
| Translation | 6,509 + 9H + T + P | 1 |
| Native | 6,319 + 8H + T + P | 2 |

| T | Translation bytes | Derived Main start | Native bytes each | Derived native start | Mapping bytes created / passed | Compile seconds | Sampled tree peak KiB |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 81 | 7,461 | 12,288 | 7,175 | 20,480 | 114 / 114 | 19.018 | 518,832 |
| 811 | 8,191 | 12,288 | 7,905 | 20,480 | 844 / 844 | 19.256 | 518,648 |
| 812 | 8,192 | 16,384 | 7,906 | 20,480 | 845 / 845 | 19.520 | 519,016 |
| 1,097 | 8,477 | 16,384 | 8,191 | 20,480 | 1,130 / 130 | 20.992 | 519,500 |
| 1,098 | 8,478 | 16,384 | 8,192 | 28,672 | 1,131 / 131 | 18.771 | 518,880 |

We chose the pairs from the default `/tmp` measurements of 7,384 and
7,098. The starts follow from the [retained buffer assumptions](discovery/README.md#which-classic-buffers-coexist).
They are calculated positions, never sampled addresses. Changes to path
syntax, PID width, runtime or tool selection, project contents, naming,
database, search order, fallback or storage behavior require renewed
analysis. A larger sparse original does not test those assumptions.

## The binder warning

The [older null case](https://github.com/berkeleynerd/silver/blob/f1920759b17dd328e1b8c71293002be9390d7d53/docs/research/retained-binder-capacity.md#L649-L679)
identified a separate 1,000-character exchange row. At the inspected
[tag](https://github.com/AdaCore/gprbuild/blob/bdfb879cf03643ec8e48a09ce07b08c4a6ff0263/src/gprbuild-post_compile.adb#L4409-L4424)
GPRbuild writes the whole mapping path. [Gprbind](https://github.com/AdaCore/gprbuild/blob/bdfb879cf03643ec8e48a09ce07b08c4a6ff0263/src/gprbind.adb#L267-L334)
reads 1,000-character chunks (line 85), replaces the mapping name with
each chunk, passes the last one via `-F=` (674–679), then rewrites the
exchange file (975). The retained .bexch is that output. The explanation
assumes relevant source behavior matches the installed tools.

For the observed ASCII path `T/GPR.1234567/GNAT-TEMP-000005.TMP`,
the suffix adds 33 bytes to T. The implied first split would be at
T = 968. That boundary is arithmetic. The two actual longer runs show
the mapping file created, its sampled contents naming the two library
ALIs, and only the final 130 or 131 bytes passed to GNATbind. Its relative
lookup under obj failed with ENOENT. Both runs warned
`could not locate mapping file` and continued. All five controls have identical
normalized binder ALI and linker object path sequences, binder object
digests and executable digests.
There is no observed incorrect executable. A different search result,
existing relative suffix or other exchange field still needs analysis.
The mapping loss is independent of the 8,192-byte configuration transition.

## Replay

From the repository root with Python 3.14 and assertions, these offline
checks use no solver. Use the [isolated Lean instructions](lean/README.md#replay)
to reproduce the position proof and fresh axiom audit separately.

```sh
set -eu
D=$PWD/docs/evidence/main-capacity-689-20261220
printf '%s  %s\n' 432cf1f7741e1c8e17dcde81e53901b9686933d9d0d5f5b4df8134a41f7e363e "$D/records.json.xz" | sha256sum -c -
python3 -B "$D/replay.py"
python3 -B "$D/limits.py"
python3 -B "$D/discovery/check.py"
```

The 20 rejected mutations cover an altered original, missing endpoint,
duplicate goal, shifted model label, missing report, missing configuration,
wrong configuration size, missing binder warning and twelve changes to the
solver tasks. They exercise this comparison only.

[Collection](collect.py) checks the seven successful managed journals,
including terminal outcomes and 1,223 declared input entries across runs.
It hashes historical runners at the recorded revisions and other inputs
from the original installation. With the raw scratch, workspaces and
journals still present in their original paths, set `H` to the experiment
root and `REG` to the managed registry, then run

```sh
python3 -B "$D/collect.py" "$H" "$REG/runs" "$H/repacked.xz"
cmp "$D/records.json.xz" "$H/repacked.xz"
```

The archive contains a selection of logs, commands, source, model,
session, reports, binder outputs, file manifests, tool and input hashes,
solver tasks and traced paths. Collection replaces local roots with
`$HOST`, `$CASE`, `$SOURCE`, `$LAB` and `$TEMP`. Manifest hashes and lengths
refer to original bytes. The full raw traces, process environments and
binaries stay outside the archive. The trace selects the last successful
exec per trace file and selected read-only opens by suffix. Numeric
trace file names sort the observations in these runs. This projection
gives no general scheduling or complete dependency guarantee. The
[observer](observe.py) polls every millisecond for selected small files.
It can miss files, intermediate writes or replacements. We compared
configuration sizes with descriptor stats and checked matching names
against the process traces. The base trace has no descriptor sizes.

## Linux trials

Research baseline [b9573eb21a](https://github.com/berkeleynerd/silver/commit/b9573eb21a8a045bd9f18a6b09439543a6286abd)
and configured checkout `ac4519e3a9` match in src, scripts, tests, proof,
catalogue, silver.gpr and alire.toml. The existing Silver executable
had SHA-256 `98802ac94f8f117656c6e9c5a32093835bdb9f9282b134638311a1750aa9a2ae`.
Managed preflight reported Alire 2.1.1, GNAT and GNATprove 16.1.0,
native GPRbuild 26.0.0 (Alire 26.0.1), Why3 1.8.2+git, CVC5 1.3.2
(86cecd8), Z3 4.15.4, Alt-Ergo 2.6.1 and Python 3.14.8. The session
uses the CVC5 driver label 0.0.7-gnatprove. The proof distribution has
its own GPRbuild. See [source correspondence limits](discovery/README.md#which-classic-buffers-coexist).

| Group | Runner revision | Managed ID | Managed seconds | Tool seconds |
| --- | --- | --- | ---: | ---: |
| controls | bfc27dbdd1 | 20261220T120439-d6e71264562c | 26.26 | 14.39 |
| matrix | 00b89b8db5 | 20261220T120559-f3b074e0e899 | 69.73 | 56.48 |
| isolated | 5a9b2b5383 | 20261220T120750-e31e89cdbcb1 | 30.84 | 19.26 |
| path811 | 486afeb9ce | 20261220T120912-1140a9a1c5ea | 31.82 | 19.47 |
| path812 | 486afeb9ce | 20261220T120956-e01f2fe5341d | 31.99 | 19.74 |
| path1097 | 486afeb9ce | 20261220T121127-4dc1217fa8d0 | 33.24 | 21.21 |
| path1098 | 486afeb9ce | 20261220T121216-fc2e7759ea40 | 31.45 | 19.10 |

The host mask was 0–7. All seven trials used four managed workers with
affinity 4–7 and 64 MiB stack. The [shared guard](../segmented-positions-20261220/paired/runner.py)
requires 16,000 MiB available and 6,000 MiB free disk. Each command
has a 12 GiB per-process address-space limit and no core dumps. The
monitor stops above 8 GiB sampled descendant RSS, 120 s or 16 MiB log
size, or below 12,288 MiB available or 4,096 MiB free disk. Samples at
about 20 ms can double-count shared pages and miss brief peaks. No guard
fired. These trials used Silver's own application proof settings.

For a fresh experiment use a configured Linux checkout and a free
four-CPU share. The following Bash recipe uses the historical runner
revisions and current matching paired utilities. Set TRACE to an absolute
strace path and TRACE_LIB to its library directory. The observed Debian
packages were locally extracted strace 6.13+ds-1 (SHA-256
`cae290b67cf835350a2cde58ca332256fba475784b3e02a9a8677d73eaf47511`)
and libunwind8 1.8.1-0.1
(`db21a86dd05c93413f0ef36282a9c64d32410d240f332273a53be1408bec1f62`).
The first trace used 512-byte strings and inherited the library path.
The matrix added descriptor stats and removed the library override in
traced children. The isolated observer also used 512-byte strings.
Only the four path trials used 2,048-byte strings. The untraced matrix
children inherited the override.

```bash
set -euo pipefail
python3 -B scripts/dev.py runs status --task '#689'
silver=$(python3 -B scripts/dev.py paths --field executable)
work=$(mktemp -d)
ulimit -s 65536
run_group() {
    local name=$1 rev=$2 script=$3
    shift 3
    local dir="$work/$name" src="$work/$rev" packet=docs/evidence/main-capacity-689-20261220
    local paired=docs/evidence/segmented-positions-20261220/paired
    mkdir -p "$dir" "$src"
    git archive "$rev" "$packet" "$paired/runner.py" "$paired/inputs.py" | tar -x -C "$src"
    local inputs=(--input "$src/$packet/family.py" --input "$src/$packet/measure.py")
    if [[ $script == observe ]]; then inputs+=(--input "$src/$packet/observe.py"); fi
    taskset -c 4-7 python3 -B scripts/dev.py tool --task '#689' --jobs 4 \
      --workspace "$dir" --workspace "$PWD/.silver/linux-x86_64" "${inputs[@]}" \
      --input "$src/$paired/runner.py" --input "$src/$paired/inputs.py" \
      --input "$silver" --input "$TRACE" --input "$PWD/src" -- \
      env "LD_LIBRARY_PATH=$TRACE_LIB${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" \
      python3 -B "$src/$packet/$script.py" "$dir" "$silver" "$TRACE" "$@" 2>&1 | tee "$dir.log"
}
run_group controls bfc27dbdd1 measure base
run_group matrix 00b89b8db5 measure edge four below twice over unsafe
run_group isolated 5a9b2b5383 observe
for n in 811 812 1097 1098; do run_group "path$n" 486afeb9ce observe "$n"; done
```

Keep the work root short and private. The original isolated root was 81
bytes including `/isolated/tmp`. A different installation, temporary path
or PID width can move the transitions. Inspect new evidence separately.
The archived comparison and collector target the original runs.

## Review and cost

The lead integrated the controls, journal and archive comparisons, and
the conclusions. Work began about 12:00 UTC. The seven Linux runs took
255.33 managed seconds combined. The compile commands, including the
rejections, took 167.889 seconds in total. No full compiler proof, full
Lean campaign or macOS trial was needed for these research files. The
language and Rosetta coverage are unchanged.

| Assignment | Work and result | Time observed |
| --- | --- | --- |
| Discovery and Lean | Traced GPR2 and classic discovery, derived the arithmetic and checked 17 theorems in the [final audit](lean/README.md#replay). The initial setup error occurred before Lean. | Final managed 16.55 s, tool 4.75 s on CPUs 0–3. Initial proof managed 16.27 s. |
| Retained evidence and endpoints | Compared R92 against the actual grammar, tool startup and paths. Checked both endpoints independently of filename order. | About seven minutes plus 70 s for the endpoint comparison |
| Independent review, CPUs 4–5 | Matched raw journals, workspace contents, process observations and samples. Checked source and proof assumptions and reviewed the binder correction. | About six minutes |

All three subthreads were assigned GPT-6.3 Astra Max. Runtime confirmation
of Codex model and effort, lead assignment telemetry, token counts and
monetary costs were unavailable. The work overlapped. Summing elapsed
times would misstate delivery time.

The reviewer checked [4cc995b4c9](https://github.com/berkeleynerd/silver/commit/4cc995b4c9402a8bb100cc6795b2d4bea6e44b07)
against all seven raw runs, including 1,250 manifest entries, 162 selected
processes, 91 descriptor sizes, 25 configurations and 30 solver samples.
The reviewer identified the two binder warnings. We confirmed the source
path, the failed lookups and the unchanged observed outputs.
[919d12e426](https://github.com/berkeleynerd/silver/commit/919d12e4267a64f71a03c6a298105b885cc40afc)
retains those mappings and misses and checks for a lost warning. The
reviewer verified the archive delta and all 20 adverse controls, checked
the isolated Lean source and receipt, and found no remaining material
issue with that evidence. No expensive success was repeated.

The same reviewer checked the [synthesis and replay instructions](https://github.com/berkeleynerd/silver/commit/c4f2795c85e7435fd298f7c42fbeb25031b628aa)
in about 35 seconds. We confirmed the isolated trace's 512-byte setting
against its command and runner and corrected the description. We also
clarified that differing outcomes at equal lengths can still have a
common upper bound. The reviewer reported no material blocker.
