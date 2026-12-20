# Fresh project discovery and direct SPARK controls

[Conclusion for #693](../../research/project-discovery.md) ·
[Dependencies on source length](scope/README.md) ·
[GPR2 source and binary analysis](kb/README.md) ·
[Earlier controls and predictions](../main-capacity-689-20261220/README.md)

Two questions drove these Linux x86-64 experiments on 2026-12-20.

* Can the [#689 configuration templates](../main-capacity-689-20261220/limits.py)
  predict the same discovery behavior for a 284-byte Main in two new
  workspaces, then predict the effect of one more temporary path byte?
  A different outcome at equal lengths would refute exact prediction
  from lengths alone. A common upper bound might still cover both.
* Does ordinary SPARK stop where Silver rejects this Main? Keep the
  original bytes and proof options, try both naming conventions and
  separate a tool failure from an admission decision.

## What ran

[trials.py](trials.py) uses the [original generator](../main-capacity-689-20261220/family.py).
Main imports Silver_IO, declares a subtype 0 through 9 and conditionally
increments X below 9. The addition requires a range check for all inputs
to Update. Extra bytes are leading spaces and LF in short lines.

| Path | Main bytes | Compile or prove seconds | Sampled peak tree KiB | Separate build seconds | Addition line and column |
| --- | ---: | ---: | ---: | ---: | ---: |
| Silver left | 284 | 17.066 | 519,480 | included | 8, 18 |
| Silver peer | 284 | 17.089 | 520,144 | included | 8, 18 |
| Silver next | 284 | 17.182 | 519,536 | included | 8, 18 |
| Direct indexed | 4,097 | 6.801 | 211,560 | 0.535 | 67, 18 |
| Direct default | 4,097 | 6.624 | 212,048 | 0.517 | 67, 18 |
| Direct default, more padding | 65,536 | 6.605 | 211,468 | 0.516 | 1,027, 18 |

Each proof succeeded with five reports, 19 flow checks, 48 proof checks,
447 Why node occurrences in Update and two valid CVC5 goals. All six
builds bound and linked. All six programs exited zero with empty output.
The first three executables also matched the earlier base executable by
hash. The sampled tree sizes cover traced Silver compile commands or
untraced direct proof commands. Their different scopes preclude a speed
or memory comparison.

The two 4,097-byte files exactly match [the earlier Silver rejection](../main-capacity-689-20261220/README.md#controls)
(`matrix/over`, exit 2, before project creation). The indexed direct
run used the admitted base's [541-byte project](../indexed-main-20261018/programs/argument/program.gpr)
and six companions. Default naming removes just the Naming package,
leaving 460 project bytes and the same six companions. The two Update
models both have 17,295 bytes with different hashes. The 65,536-byte
example's model has 17,325. Equal counts alone cannot establish identity.

Both paths used the same explicit proof settings including all units,
100,000 steps, 1,000 MiB, no loop unrolling or inlining, and one job.
The native build added `-gnatdM`. Silver used its Image overlay. The direct
commands resolved vendor tools under managed Alire, with distinct workspace
and search paths. The runner recorded tool hashes via PATH resolution.
No direct command was traced. Direct runs checked original files around
proof, build and execution, with proof success and a Main report check
before build. The full offline audit followed the trials. These were
isolated experiments outside Silver admission.

## What the processes looked up

The comparison holds the installation, target, switches, project, names
and contents fixed. Start with a fresh directory, no prior project index,
no alternate configuration or path aliases, eight regular files, stable
reads and faithful metadata. The configured root has 96 bytes. Each
private application root has 132 including its random suffix. The eight
full file names total 1,189 bytes. The companions total 10,590 bytes.
The [walk argument](kb/README.md#what-varies-in-a-fresh-application-source-walk)
allows representable timestamps and varying insertion order in the
empty initial state. It leaves hash collisions and table growth open.

[freeze.py](freeze.py) selects five process prefixes per trial from
`strace -ff -y -s 2048 -e trace=%file,fstat,getdents64`. For each
process it keeps the operation, first nonempty quoted path argument and
success or errno for access, openat, newfstatat, readlink, readlinkat and
chdir. It stops at the parent's read-only open of silver_runtime.ads or
each child's first read-only Main open, inclusive. It replaces known
roots and seven-digit GPR process IDs, and hashes remaining home paths.
Across the three trials these **5,814 selected observations per trial**
agreed in order within each process. This omits other syscalls, directory
list contents, descriptor context, timing, later activity and other
processes. Relative names alone cannot establish resolved identity.

| Process | Events | ENOENT | EINVAL | Selected file lengths per open, summed in bytes |
| --- | ---: | ---: | ---: | ---: |
| GNATprove parent | 2,348 | 141 | 1,054 | outside this sum |
| GPRbuild data representation | 867 | 74 | 302 | 1,103,330 |
| GPRbuild globals | 907 | 72 | 335 | 1,103,662 |
| GPRbuild translation | 875 | 68 | 335 | 1,103,724 |
| GPRbuild native | 817 | 72 | 272 | 1,103,330 |

Failures include normal probes such as readlink on a regular file.
The parent checked Main metadata and opened the project and companions.
The prior index and default.cgpr each had two misses and autoconf.cgpr
one. Each proof GPRbuild had two x86_64-linux.cgpr misses and native
had four default.cgpr misses. Each opened 63 XML and 151 ENT files
(seven distinct ENT paths) in the classic database plus system.ali.
Globals and translation each opened a different extra config.xml.
The last column counts those files at their recorded lengths, including
repeat opens. Actual bytes read and peak live storage are unknown.
These opens are separate from the [71 entries embedded in GNATprove](kb/README.md#which-inputs-the-executable-fixes).

[Bootstrap](../../../scripts/bootstrap.py#L159-L183) clears selected
overrides before Alire. Thirteen initial process environments sampled via
/proc had GPR_PROJECT_PATH and LD_LIBRARY_PATH present and the other
seven [sampled keys](sample-environment.py) absent, including PIKEOS_VERSION
and WIND_BASE. PATH had 21 entries and 1,095 bytes in the parent and
native build, 23 entries and 1,391 bytes in the proof children. Each
group had one PATH hash. Sampling started during left and missed its
first two GPRbuild processes. It covered all five for peer and next.
The samples omit GNSA_ROOT, later environment mutations, path contents
and candidate command responses.

## What the lengths predict

For the [known templates](../main-capacity-689-20261220/README.md#predicting-configuration-lengths),
vary temporary root length T and decimal PID width p. The following
figures use p = 7. The last two columns give the calculated Main start
in each process. Charge a retained file of n bytes the next multiple of
4,096 strictly above n to include EOF. The 541-byte project costs 4,096.
[Native fallback](../main-capacity-689-20261220/discovery/README.md#which-classic-buffers-coexist)
reuses the project but retains two distinct configuration paths.

| Phase | Bytes per generated file | T = 811 | T = 812 | Start at 811 | Start at 812 |
| --- | --- | ---: | ---: | ---: | ---: |
| Data representation | 7,049 + T + p | 7,867 | 7,868 | 12,288 | 12,288 |
| Globals | 7,309 + T + p | 8,127 | 8,128 | 12,288 | 12,288 |
| Translation | 7,373 + T + p | 8,191 | 8,192 | 12,288 | 16,384 |
| Native, twice | 7,087 + T + p | 7,905 | 7,906 | 20,480 | 20,480 |

Left and peer used T = 811 and next used T = 812. All 15 sampled
configurations matched the earlier normalized templates and descriptor
lengths. The binder mapping paths were T + 33 bytes and opened in full.
[check.py](check.py) enumerates all 5,663 pairs of T = 4 through 812 and
p = 1 through 7 **assuming these same templates, path multiplicities and
lifetimes**. Only (812, 7) crosses the translation boundary. All have
maximum prior extent 20,480. This applies the [existing position proof](../main-capacity-689-20261220/lean/README.md)
under its assumptions. Only the two observed pairs ran on this control.

**First gap.** The installation and widths do not establish that the
[compiler search](kb/README.md#where-selection-can-diverge) visits the
same candidates and selects the same compiler, runtime and configuration
for every fresh run. Enumeration can skip entries on errors. Candidate
sets and transient storage may grow even at equal path lengths. This is
where the pre-launch argument stops. A change in installation, effective
search order, directory entries, runtime additions, project state, target,
tool responses or fallback invalidates transfer without separate analysis.
The fixed database bytes and single companion decode leave parser, table
growth and simultaneous allocation costs open.

If later needed, hold PATH spelling and length fixed and vary candidate
entries or responses in an isolated directory. Compare the chosen tools,
configuration and missed lookups first. A supported launch restricted to
controlled directories, overrides and runtime responses would reduce the
cases, but would change installation requirements. It would still need
evidence for fallback, table growth and input identity. No such restriction
is adopted here.

## Offline replay

Run from this research revision with Python 3.14 and assertions enabled.
The first checks need no installation or solver.

```sh
set -eu
D=$PWD/docs/evidence/project-discovery-693-20261220
O=$PWD/docs/evidence/main-capacity-689-20261220
printf '%s  %s\n' 940f2d87a63b2b3173a122503354f2105f90d7a488bc7b015ff0dc6678ed31f8 "$D/records.json.xz" | sha256sum -c -
printf '%s  %s\n' 432cf1f7741e1c8e17dcde81e53901b9686933d9d0d5f5b4df8134a41f7e363e "$O/records.json.xz" | sha256sum -c -
taskset -c 6,7 python3 -B "$D/check.py"
```

The checker uses [#689's report and session checks](../main-capacity-689-20261220/replay.py),
matches the six sampled Silver CVC5 inputs by tokens against both
endpoints, and checks the direct reports, models, sessions and SARIF.
It rejects a changed lookup, wrong configuration length, removed goal
(with its manifest updated), altered original and missing report.
The [binary replay](kb/README.md#replay) separately needs the pinned tools.

The archive contains normalized observations, logs, selected files,
input and tool hashes, and raw file manifests. Whole traces, complete
environments and executables stay out of Git. The [observer](../main-capacity-689-20261220/observe.py)
polls for configurations and solver inputs every millisecond. Short
lifetimes, overwrites and intermediate writes can escape observation.
With the original scratch H, configured installation and managed
registry REG still present, reproduce the selection exactly with

```sh
taskset -c 6,7 python3 -B "$D/freeze.py" "$H" "$REG/runs" "$H/repacked.xz"
cmp "$D/records.json.xz" "$H/repacked.xz"
```

## Linux run record

[Runner revision cee095ec8d](https://github.com/berkeleynerd/silver/commit/cee095ec8d2dcd7913479ff993fe21a3edf7f34c)
and configured checkout `ac4519e3a9` agree on src, scripts, tests, proof,
catalogue, silver.gpr and alire.toml. Both successful journals supplied
333 input hashes each and the same twelve managed tool hashes as the
[#689 matrix](../main-capacity-689-20261220/README.md#linux-trials).
Silver SHA-256 was `98802ac94f8f117656c6e9c5a32093835bdb9f9282b134638311a1750aa9a2ae`.
The same installation used GNAT and GNATprove 16.1.0, native GPRbuild
26.0.0 (Alire 26.0.1), CVC5 1.3.2, Python 3.14.8 and strace 6.13.
The classic proof GPRbuild is bundled separately.

| Group | Managed ID | Managed seconds | Tool seconds |
| --- | --- | ---: | ---: |
| fresh | 20261220T123921-5aa59b6c7de2 | 63.169 | 51.634 |
| direct | 20261220T124035-6a8d079c8286 | 33.531 | 21.946 |

Both runs used four managed workers on CPUs 4–7 of 0–7, 64 MiB stack
and serial trials. The [shared guard](../segmented-positions-20261220/paired/runner.py)
requires 16,000 MiB available RAM and 6,000 MiB free disk before dispatch.
It limits address space to 12 GiB per process and stops at 120 s, 8 GiB
tree RSS, 16 MiB logs, or below 12,288 MiB available RAM or 4,096 MiB
free disk. The 20 ms samples can miss peaks and count shared pages more
than once. No guard fired.

For a new experiment, start in this research tree with R set to an
absolute configured checkout matching the inputs. Set TRACE and TRACE_LIB
to the absolute [strace and library locations](../main-capacity-689-20261220/README.md#linux-trials).
Check for a free CPU share and adjust the affinity to the guest mask.
Use a short private root. Preserve the original data separately. New paths,
environment, process IDs and samples may differ from the frozen comparison.
The [environment sampler](sample-environment.py) is a cleaned-up version
of the polling loop. Its stop test and start time can change capture.

```bash
set -euo pipefail
D=$PWD/docs/evidence/project-discovery-693-20261220
O=$PWD/docs/evidence/main-capacity-689-20261220
paired=$O/../segmented-positions-20261220/paired
export H=$(mktemp -d)
cd "$R"
python3 -B scripts/dev.py runs status --task '#693'
silver=$(python3 -B scripts/dev.py paths --field executable)
ulimit -s 65536
run_discovery_trial() {
    local dir="$H/$1"
    local extra=()
    mkdir "$dir"
    if [[ $1 == fresh ]]; then extra=(env "LD_LIBRARY_PATH=$TRACE_LIB"); fi
    taskset -c 4-7 python3 -B scripts/dev.py tool --task '#693' --jobs 4 \
      --workspace "$dir" --workspace "$R/.silver/linux-x86_64" --input "$D/trials.py" \
      --input "$O/family.py" --input "$O/measure.py" --input "$O/observe.py" --input "$O/collect.py" \
      --input "$O/../indexed-main-20261018/programs/argument/program.gpr" \
      --input "$paired/runner.py" --input "$paired/inputs.py" --input "$TRACE" --input "$silver" \
      --input "$R/src" --input "$D/../../../src" -- "${extra[@]}" python3 -B "$D/trials.py" \
      "$dir" "$silver" "$TRACE" "$1" 2>&1 | tee "$dir.log"
}
taskset -c 4-7 python3 -B "$D/sample-environment.py" > "$H/env.jsonl" &
sampler=$!
run_discovery_trial fresh
run_discovery_trial direct
wait "$sampler"
```

## Review and cost

Work began about 12:36 UTC. The two managed trials took 96.7 seconds
combined. No compiler code, language, proof policy, Rosetta coverage or
tool changed. This investigation ran no full compiler proof, new Lean
campaign or macOS trial.

| Assignment | Result and disposition | Elapsed evidence |
| --- | --- | --- |
| Lead | Ran both groups, integrated the comparisons, checked the recording and separated conditional arithmetic from observed behavior. | 73.58 s in the managed tool phases |
| GPR2 analysis | Matched the embedded database to the installation, traced the walk and identified the selection gap. | About eight minutes |
| Assurance scope | Located the report matching dependency and classified shared and Silver-specific stops. | About four minutes |
| Independent review on CPUs 4–5 | Repacked the archive, checked raw data and independently compared all 71 embedded entries. | About four minutes |

All three subthreads were assigned GPT-6.3 Astra Max. Live model and
effort confirmation, lead settings, token and cost telemetry were
unavailable. The assignments overlapped.

The reviewer checked [da218428ca](https://github.com/berkeleynerd/silver/commit/da218428ca31ffad06ac5d14bd8e8e206ebefa31)
against both journals, 750 workspace files, 81 selected file contents,
17,442 selected events, 2,586 file references, 15 configurations, six
sampled solver inputs and 13 environment samples. No material blocker
was found. We qualified the direct launch comparison, sampler coverage
and [decoder assumption](kb/README.md#what-varies-in-a-fresh-application-source-walk).
[534fdc56ae](https://github.com/berkeleynerd/silver/commit/534fdc56ae26faee55cae19b2427cce44d2f6518)
also strengthens the offline checks and enumerates the conditional
position cases. The raw inputs and archive are unchanged.

The same reviewer checked the [conclusions and replay instructions](https://github.com/berkeleynerd/silver/commit/5b4ebbf350714251baef12313ea8bde7922d86a4)
and the checker and decoder changes in about 30 seconds. The offline
checks passed all 5,663 arithmetic cases and rejected all five mutations.
The reviewer reported no further corrections. No native trial was repeated.
