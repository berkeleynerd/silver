# Failed authoritative-source and Imports union

Managed Linux x86_64 run `20261130T013359-d1462217fc20` ended with **actual outer
exit 1** at `2026-11-30T05:08:31.931888Z`. The only failed build target was
`Silver.ApplicationPackageModelImportsLibraries`. Its four diagnostics concern
private proof references in the frozen file: unknown `helpers.toRawHelperEquations`
at 25:15, unknown `helpers` at 77:13, and `lexical` type mismatches at 84:76 and
160:13 (`Calls → Calls` where `Lexical.Meaning` was expected).

This is a retained failure, not a successful source/Imports union. The build
failure prevented the fresh union audit and focused success-evidence JSON.
There is no fresh module/declaration total or foundation result for this run.
Later repaired proof bytes and their validation are outside this packet.

| Requested endpoint | Observed result |
| --- | --- |
| `Silver.ApplicationPackageModelImports` | Blocked by the failed ImportsLibraries dependency. |
| `Silver.PredicateCorrespondence` | Fresh successful build logged (1.4 s). |
| `Silver.PredicateExamples` | Matching cached prerequisite reused; no fresh build logged. |
| `Silver.SourceCertificates` | Fresh successful build logged (1.1 s). |

The warm build continued productive siblings after the Imports failure. It
logged 242 successful individual builds, including the Compose source candidates,
Predicate scalar/flow/native/body source candidates, Function source candidate,
procedure source parts and checks, and AuthoritativeSource. The exact logged
module/duration map is retained in [summary.json](summary.json). These individual
builds and reused prerequisites do not establish a successful union or audit.
Dynamic Lake job counts are not a completion percentage.

| Timing | Recorded seconds |
| --- | ---: |
| Managed run | 12869.1265476 |
| Outer launch-to-exit UTC interval | 12873.036106 |
| Build phase | 12856.717 |
| Fresh audit | Did not run |

Individual build durations overlap and must not be summed as wall time.

## Frozen inputs and resources

The driver captured validator commit `4832249801dbc960ce4a5c427246fcbca91541d6` and an
empty proof-source delta. All **1,796** captured source/configuration SHA-256s
match that immutable Git snapshot. Every corresponding Git blob also equals
primary `11381916fa6c52f132b1611b509d929f18623436`. This is source equivalence for the old failed
snapshot; it makes no claim about later repaired files or mutable validator
contents. The captured managed start and successful preflight agree on both
pinned Lean/Lake tool hashes. The packet retains the complete captured input/tool
map and per-file comparisons against both immutable Git snapshots.

Actual allocation was **three Lake workers and three Lean threads per process**,
affinity **CPUs 0–2**, and **16,384 MiB per process**. The outer launch initially
records CPUs 0–7; the managed run's effective affinity is the narrower 0–2.
Both driver OS stack limits were **16,777,216 bytes (16 MiB)**. The recorded build
uses `-j3 -M16384 -DwarningAsError=true`. Lean's memory setting is an internal
per-process threshold, not a hard OS cap or a whole-job budget. The explicit
worker reduction reserved headroom for independent dense source leaves; its
launch rationale is retained verbatim. No clean rebuild, independent kernel
replay or provenance check is claimed.

The existing sampler retained **1,287** approximately ten-second records, from
`2026-11-30T01:33:58.857215+00:00` to `2026-11-30T05:08:24.370380+00:00`. Maximum **sampled summed RSS**
was **30,241,708 KiB (28.84 GiB)** across five processes at
`2026-11-30T03:14:31.375004+00:00`. Minimum sampled host `MemAvailable` was
**35,080,788 KiB (33.46 GiB)** at the same observation. The largest single-process
RSS sample was **15,286,640 KiB** (`ApplicationPackageBodiesTailCandidate`) at
`2026-11-30T01:42:19.060045+00:00`. Separately, the outer driver's `RUSAGE_CHILDREN`
maximum child RSS was **15,286,188 KiB**. These counters differ: sampling can miss
peaks and RSS sums can count shared pages repeatedly. Neither measures an
aggregate true job peak.

## Evidence

[run-packet.tar.gz](run-packet.tar.gz) retains 13 members: exact launch/exit/outer
log, empty source delta, driver and sampler scripts, resource preflight and all
resource observations, immutable managed events, both the failure-era current
focused log preserved before retry and the identical managed retained failure
log, the captured input/tool map, and derived per-input Git comparisons.
All archive members were read back and compared byte for byte with their
original files or derived Git records. The two failure logs have SHA-256
`5fa191816df3c8d0714489ef6cfb21d4ad53e162a164d58834eead78ff5908b2`.
[artifact-manifest.json](artifact-manifest.json) records original locations,
sizes and SHA-256s. Previous-success evidence in the managed ledger is historical
and is not included as evidence of this failed run.

Collection used read-only completed evidence/Git inspection and writes only to
this new packet. No compiler/prover, Lean/Lake, test, validation or scheduling
process was launched. Validator sources, new retry outputs and caches were not
changed or copied. Selected routine setting was GPT-6.1 Sol / High; actual live
model/effort and whole-team token/cost measurements were unavailable. CLI memory
was not updated. This packet records the failed checkpoint for Refs #416 and
#439; it does not close either issue.
