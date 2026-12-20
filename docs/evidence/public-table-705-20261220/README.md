# Main’s public procedure table

**[Research #705](https://github.com/berkeleynerd/silver/issues/705) · Linux x86-64 · 2026-12-20**

The unchanged reader agreed with the defining positions on all **275
admitted originals**. All **341 rejections** returned the complete empty
table. This includes malformed bodies and suffixes after valid headers.
Silver still rejects source longer than 4,096 bytes. Only the isolated
[#702 reader](../declaration-702-20261220/README.md) found defining
positions on the 34 oversized controls.

The [Lean proof](lean/README.md) connects the physical input to both
public spans **conditional on two remaining declaration choices and
the stop test**. It proves the header, first declaration choice and
exact subtype endpoint. It also proves the actual procedure installation
and preservation through an object declaration when the scanner takes
those steps. [The open premise](lean/README.md#remaining-premise)
concerns the scanner's choice after Small on each admitted original.
There is no general proof here that admission alone implies those choices.

[The native trace](dependencies/README.md) identifies the earlier length
check at `Read_Form` and the public selector's contracts. The
[next experiment](scale/README.md) under [#708](https://github.com/berkeleynerd/silver/issues/708)
separates physical text positions from fixed storage in a private reader
copy. Changing one shared constant would resize the declaration tables
and confound the result.

## What ran

| Managed Linux run | Elapsed seconds | Tool seconds | Result |
| --- | ---: | ---: | --- |
| `20261220T134531-70bc093b4439` | 65.68 | 51.19 | Focused experimental SPARK export lemma |
| `20261220T134704-6b18bc25006d` | 16.03 | 3.71 | Unmodified production reader and test adapter built |
| `20261220T134806-bc1a7a3416f6` | 24.36 | 2.43 | 616 distinct originals |
| `20261220T141047-5971ad686f4c` | 53.79 | 42.26 | Lean 4.34.1 integrated replay and axiom audit |

All four runs used four reserved workers on CPUs 4–7. The
[development log](iterations.json) includes intermediate failures and
overlapping work. Elapsed durations sum to 893.39 seconds across the
29 invocations. This is neither CPU time nor time on the critical path.

**Native.** [The experimental lemma](native/export.inc) is appended to
a private copy of the body before the package end. The only new code is
a static ghost procedure. It derives the length rejection, empty table
on failure and direct-before-argument result from the production
contracts for an arbitrary Ada String. The run is scoped to this
procedure. GNATprove 16.1 discharged one dependency check and one
postcondition, with two trivial and seven Z3 branches. The Why3 session
has 17 trivial and seven Z3 leaves. CVC5 and Alt-Ergo attempts on the
nontrivial goals reported signals or step exhaustion. Each goal has a
valid result. The report retains 81 recursive-contract and 50 numeric
variant advisories in dependencies. The [retained audit](retained/README.md)
separately checks unchanged production, including both selector and
form postconditions. No production proof was regenerated for this study.

**Comparisons.** The [fixture generator](compare.py) records offsets
before the executable sees a file. The [adapter](native/read_table.adb)
checks the entire original and the same Ada String rebased at index 11.
It checks ownership, slice, mode, bounds, lookup, both exclusive ends
and the unused slots. The build kept the [existing warning](../declaration-702-20261220/native/src/defining.ads#L45-L49)
about the first index of W. That expression is guarded by the lower
bound check. Assertions and overflow checks were enabled.

| Group | Files | What varied |
| --- | ---: | --- |
| Archive | 5 | 284, 4,095, 4,096, 4,097 and 65,536 bytes |
| Edge | 268 | Every one of the 67 gaps in each of four templates at 4,096 bytes |
| Over | 32 | One more byte at eight selected gaps in each template |
| Compact | 4 | Remove all unnecessary gaps |
| Prefix | 283 | Every incomplete prefix of the base program |
| Broken | 24 | Twelve syntax, name, suffix and alphabet failures at two lengths |

The [record](records.json.xz) contains normalized input hashes and
commands, outputs, reports and Why3 session. The [collector](collect.py)
checks original managed journals and file digests. The [offline check](audit.py)
reconstructs the private body, compares the unmodified source tree,
regenerates all cases, checks the reports and tests removal of a proof
branch and changes to both aggregate proof flags. Binary and external
tool hashes alone cannot reproduce an execution. Native contract to
Lean correspondence still uses source checks and inspection.

## Replay

From the repository root run the following offline checks with assertions enabled.

```sh
D=$PWD/docs/evidence/public-table-705-20261220
python3 -B "$D/audit.py"
python3 -B "$D/dependencies/references.py"
python3 -B "$D/retained/audit.py"
```

For fresh Linux checks use a configured checkout with the matching
production cache and available CPUs 4–7. Inspect the managed summary
first. Use separate output directories and the [project resource rules](../../../AGENTS.md).
The original run used the configured regression wrapper and the
stage cache. Both had matching proof inputs.

```sh
export R=$PWD
export BIN=$(python3 -B scripts/dev.py paths --field lean)/bin/lean
export CACHE=$PWD/.silver/linux-x86_64/proof/.lake/build/lib/lean
work=$(mktemp -d)
bash "$D/native/prove.sh" "$work/export"
bash "$D/native/build.sh" "$work/build"
bash "$D/native/test.sh" "$work/build" "$work/check"
bash "$D/lean/check.sh" "$work/lean"
```

## Review and cost

The owner selected [continued research](../../session-memory.md#2026-12-20--follow-defining-positions-through-the-compiler).
The three subthreads were assigned GPT-6.3 Astra Max. Live settings,
lead model and effort, token counts and monetary cost were unavailable.
The times overlap. The work began around 13:43 UTC.

| Assignment | Result | Observed cost |
| --- | --- | --- |
| Lead on CPUs 4–7 | Native experiment, context, range, dispatch, composition, integrated replay and archives | 526.55 managed seconds |
| Lean on CPUs 0–2 | Gaps, physical name and installation proofs, chosen walk | 366.85 managed seconds |
| Source and artifact inspection on CPU 3 | Selector trace, retained proof inputs and fixed-storage investigation | About 19 minutes across three assignments |
| Independent review on CPU 3 | Fresh interpretation of fixtures, archive reconstruction, proof and correspondence review | About 200 s plus 80 s for the delta |

The independent reviewer checked [the first integration](https://github.com/berkeleynerd/silver/commit/465cd5097f450bff551ccb0beaad76a867c5c466)
against `58c6bc3fd7`. Both findings were confirmed. The trace described
an earlier gap after it had been addressed, and the offline check omitted
the Why3 file and theory status flags. Both flags were true in the
original. The [reviewed delta](https://github.com/berkeleynerd/silver/commit/096a9c4435dc5136caf44fa5093061cfd8e2f8a7)
clarifies the trace and checks both flags with negative controls. It also
includes the declaration walk and the final combined proof. The reviewer
independently reconstructed all 616 expected observations, the archive
byte for byte, the run inventory, import links and retained evidence.
No blocking finding remained within the scope of #705. The open
dispatch premise remains a separate assurance task under #90.
