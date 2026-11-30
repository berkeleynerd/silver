# Seven changed output-source chunks

Managed Linux x86_64 run `20261130T011847-2b94b546b766` passed the focused
`Silver.OutputBodyLines1`–`Silver.OutputBodyLines7` batch under Lean 4.34.1.
All seven changed chunks were freshly built. The fresh focused audit covered
**13 distinct modules and 28,213 declarations**, with only `propext`,
`Classical.choice` and `Quot.sound`. Actual outer exit was zero at
`2026-11-30T01:33:01.520270Z`.

This checks those generated source-chunk declarations and their imported
closure. It does **not** establish the authoritative-source union, closed
import/source endpoint integration or complete project module/axiom/provenance
checkpoint. Those remain separate validation scopes.

| Timing | Recorded seconds |
| --- | ---: |
| Managed run | 850.760 |
| Outer launch-to-exit UTC interval | 854.472 |
| Build phase | 836.533 |
| Fresh audit phase | 2.962 |

Lake reported individual fresh chunk builds as follows. These builds overlapped;
their durations must not be summed as wall time.

| Chunk | Seconds |
| --- | ---: |
| `OutputBodyLines1` | 738 |
| `OutputBodyLines2` | 808 |
| `OutputBodyLines3` | 770 |
| `OutputBodyLines4` | 804 |
| `OutputBodyLines5` | 800 |
| `OutputBodyLines6` | 786 |
| `OutputBodyLines7` | 833 |

## Frozen inputs and resources

The driver captured validator commit
`4832249801dbc960ce4a5c427246fcbca91541d6` and an empty proof-source delta.
Every one of the 1,796 captured source/configuration SHA-256s matched that
immutable Git snapshot. Each corresponding Git blob also matches primary
`233b4dc6ea`. The captured start, successful preflight and focused evidence
agree on the two Lean/Lake tool hashes. This compares completed captures and
Git snapshots; it does not assert that the mutable validator's later files
still equal this snapshot.

Actual allocation was eight automatic Lake workers and eight Lean threads per
process, with affinity CPUs 0–7 and a 6,144 MiB per-process memory threshold.
The driver recorded both soft and hard OS stack limits as 16,777,216 bytes.
The recorded Lean audit command uses `-j8 -M6144 -DwarningAsError=true`.
The workspace was warm (`clean_build=false`), and matching prerequisite
objects were reused. No clean rebuild or independent kernel replay is claimed;
the seven target builds and the focused audit were fresh.

The retained resource log contains 86 approximately ten-second observations,
from `01:18:47.010548Z` to `01:32:57.579276Z`. Maximum **sampled summed RSS**
was 9,054,900 KiB across nine processes at `01:20:37.095922Z`; minimum sampled
host `MemAvailable` was 58,039,540 KiB at that same observation. The largest
single-process RSS sample was 2,329,456 KiB (`OutputBodyLines4`). Separately,
the outer driver reported `RUSAGE_CHILDREN` maximum child RSS of 2,328,780 KiB.
These are distinct counters: sampling can miss peaks and RSS sums can
count shared pages repeatedly. Neither is an aggregate true peak for the job.

## Evidence

[summary.json](summary.json) records commands, outcomes, allocation, exact
input scope, build times and memory observations.
[run-packet.tar.gz](run-packet.tar.gz) retains the exact launch/exit/outer log,
empty frozen delta, driver, resource JSONL, managed events with full input/tool
maps, native Lean log, completed focused evidence/module list and the per-input
Git comparison. All ten archive members were read back and compared byte for
byte with their original files or derived Git/input records.
[artifact-manifest.json](artifact-manifest.json) records original locations,
sizes and digests.

Collection used only read-only evidence/Git inspection and writes to this new
packet. No compiler/prover, Lean/Lake, test, managed-tool or validation/scheduling
process was launched; no cache or active source-union file was copied or changed.
Selected routine setting was GPT-6.1 Sol / High; actual live model/effort and
whole-team token/cost measurements were unavailable. CLI memory was not updated.
