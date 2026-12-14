# Linux validation work through the staged regression review

The first managed run for #417 started at 04:17:38 UTC on December 11,
2026. The 64 MiB regression suite finished at 05:57:21 UTC on December 13.
These events span 49 hours 40 minutes. At 06:10 UTC the only active
managed job was full native verification `20261213T032836-14d24d2ab52e`.
Its cost and outcome belong to the complete native record.

The Linux x86-64 run registry contained 986 invocations for #417, its
increments, #513, #514 and #515 since the recorded authorization.
The table covers the 985 inactive invocations. Each row sums recorded
managed durations, including setup, failed checks and overlapping jobs.
The figures measure cumulative run time. A three-worker invocation lasting
an hour contributes one hour. One interrupted native job lacks a duration.

| Work through this checkpoint | Passed | Failed | Interrupted | Recorded hours |
| --- | ---: | ---: | ---: | ---: |
| Lean, including focused builds and audits | 242 | 389 | 17 | 71.03 |
| Focused GNATprove | 148 | 19 | 2 | 30.49 |
| Builds | 26 | 3 | 0 | 0.25 |
| Tests | 40 | 17 | 0 | 10.62 |
| Managed tool experiments | 63 | 19 | 0 | 0.62 |

The table counts invocations, including diagnostic controls and partial
development attempts. The only complete Lean invocation passed. The
[complete Lean record](README.md#complete-lean-check-on-the-repaired-sources)
separates its incremental build and fresh axiom audit from earlier work.
The sole full native invocation was still in progress at this cutoff.
Some unsuccessful batches built modules used again by later checks.
Elapsed delivery time, CPU utilization and avoidable delay cannot be
recovered by adding these rows.

## Lean memory diagnostics

The [module observations](lean-memory-513.csv) count each module once per
managed attempt. The input was Lake's build log for each of the 648 Lean
invocations, except `20261211T090234-7de2059573db`, which failed the input
identity check without an archived module log. The table uses the reported
module durations. A single attempt can report the same memory problem
at several definitions. The 136 diagnostics correspond to 60 failed
attempts across 36 modules and 31 managed runs.

| Module work | Attempts | Combined duration |
| --- | ---: | ---: |
| Only memory errors observed | 52 | 7 h 41 min 04 s |
| Memory and other errors observed | 8 | 2 h 51 min 36 s |
| First observed successful rebuild after one or more failures | 40 | 4 h 31 min 40 s |
| Selected supporting splits and normalization helpers | 17 | 20 min 47 s |

The CSV gives the run, module, category, seconds, configured MiB, memory
diagnostic count, other error count and log digest. The rebuild count
uses run start order and allows a later failure of the same module to
begin another sequence. A rebuild could finish while the original batch
continued on other modules. The helper sample includes the expression
header, declaration tokens, array initializers, Boolean arrays, predicate
flow and output-text normalization. It is a selected sample of work
associated with the repairs. Its cost includes useful proof work.
All 36 modules subsequently built successfully.

Of the failed attempts, 46 used an 8,192 MiB process threshold, one used
12,288 MiB and 13 used 16,384 MiB. These are Lean process diagnostics.
They do not establish host memory exhaustion. Module inputs, simultaneous
jobs and the proof structure changed between attempts, so the counts
cannot predict a speedup from increasing the threshold.

For example, `20261212T234655-c2ac9e960d76` reached the 8,192 MiB
threshold in six modules. A two-module check at that same threshold
passed after changing the grouping of the token lists. Commit
[`efad995ec4`](https://github.com/berkeleynerd/silver/commit/efad995ec4)
uses a shared flattening proof and preserves extraction and implementation
order. All six modules built in `20261213T000302-297a8e3e8f99` with
12,288 MiB. The separate declaration candidate that hit this limit in
`20261213T001225-f042d3a5ac5d` built in 233 seconds in
`20261213T002121-d1f2116ec0c6` with 16,384 MiB. The
[extraction and component repairs](README.md#full-source-extraction-of-concatenated_last)
address separate recursion and elaboration failures.

## Native work and regression controls

The [report-policy history](../../protected-call-reports-511-20261211/README.md#complete-library-report-unit)
preserves the earlier four undischarged checks after 17,265.836 seconds
and the coordinate and qualified-name repairs. The managed registry
classifies `20261211T161854-178f207f474f` as interrupted without a duration.
The subsequent whole-unit check reused its solver cache and passed in
10,651.387 seconds. Further changes to report ownership and assumption
sets required the later [4,428-check unit run](README.md#final-focused-native-coverage).

The [stack investigation](../stack/) and
[regression record](README.md#regression-coverage-before-rosetta-promotion)
distinguish the unsuccessful 16 MiB suite from the passing 64 MiB suite
and focused replacements. The two suites together account for about
9.57 run hours. They overlapped for more than four hours.

## Review and follow-up

The [review reports](README.md) record the scoped proof, compiler and
regression reviews and the work repeated after their findings. The final
inventory check used GPT-6.2 Sol Extra High for 5 minutes 55 seconds.
It matched the original reviews to 14 distinct dispositions and kept the
long-name and related SARIF repair under #514. A separate documentation
check used the same selection for 4 minutes 46 seconds and identified
the cross-references to refresh when support changes. Both were static
inspections. These are selected settings and observed intervals.
The lead runtime identified the GPT-6 family. Exact backend settings,
token usage and cost were unavailable.

## Final Linux validation on December 14

The following 15 invocations complete the accounting above through
06:16:59 UTC. They include the active run excluded from the earlier
totals. Durations include setup, failed attempts and overlapping work.

| Additional managed work | Passed | Failed | Recorded seconds |
| --- | ---: | ---: | ---: |
| Builds | 3 | 0 | 52.019 |
| Lean | 3 | 1 | 403.686 |
| GNATprove, focused and complete | 3 | 2 | 96,075.762 |
| Tests | 3 | 0 | 563.660 |
| Total | 12 | 3 | 97,095.128 |

The original full audit took 44,095.741 seconds. The second used the
higher limit and shared cache and took 23,479.801 seconds. The
[successful audit](native-full-531.md) took 27,601.789 seconds. The three
audit durations differ in inputs, worker allocation or cache state.
They cannot isolate the cost of a particular limit. The Lean source
equality failed again with 8,192 MiB, costing 90.243 managed seconds.
The unchanged [16,384 MiB retry](focused-repair-531.md) passed. The
[fresh regression selection](affected-regressions-531.md) retained
815 earlier method assignments and replaced 169.

The compiler budget and cache diagnosis, proof design fallback, independent
helper review, regression and Singleton assessment were separate from the
managed runs. The solver review took 6 minutes 58 seconds. The alternative
proof design remained unused. Two GPT-6.2 Sol Extra High evidence
subthreads prepared the native comparisons in at least 4 minutes 50 seconds
and 8 minutes 14 seconds. The [helper review](independent-530.md) and
[regression review](independent-984.md) took at least 179 and 221 seconds,
respectively. Their reports identify selected settings and measurement
limits. These intervals overlap. Runtime variant, effort, token and cost
telemetry were unavailable to the lead.

## Final independent acceptance

Both reviewers selected GPT-6.3 Astra Max and inspected retained Linux
evidence at `5e8a4a7a2e`. They confirmed only the GPT-6 family at runtime.
The observed intervals overlap and exclude the earlier managed runs.
Exact variant, effort, token usage and cost were unavailable.

| Review | Observed seconds | Outcome |
| --- | ---: | --- |
| [Terminal native verification](terminal-native-review.md) | ≥447 | Accepted provenance, report coverage and solver results. The summary now separates body and specification coordinates. |
| [Delivery against the parent criteria](final-delivery-review.md) | ≥313 | Accepted the implementation and Linux assurance. Required the general language and report descriptions to include the protected route. |
| [Documentation follow-up](final-delivery-review.md#follow-up-on-the-documentation-correction) | 37 | Confirmed the corrections in `c524313cea` and cleared publication. |
