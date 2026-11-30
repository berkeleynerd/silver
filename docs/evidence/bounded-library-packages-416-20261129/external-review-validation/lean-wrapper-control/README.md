# Checked phase-split wrapper control

On Linux x86_64, the isolated target
`Silver.ApplicationAdmissionPackageComposition` passed in
`20261130T005146-8fc8ef140e69` after the retained failed attempt
`20261130T004958-58935b615192`. Lean 4.34.1 freshly built the corrected target
and the fresh focused axiom audit covered **790 distinct modules and 85,812
declarations**, using only `propext`, `Classical.choice` and `Quot.sound`.
Actual outer exit was zero. This is focused wrapper-control evidence;
authoritative wrapper source checks, concrete callee joins, the closed joint
Imports model, public original-source endpoints and the complete assurance
checkpoint are outside its scope.

| Run (prefix `20261130T`) | Actual result | Managed seconds | Outer interval seconds |
| --- | --- | ---: | ---: |
| `004958-58935b615192` | Exit 1: three default 200,000-heartbeat `simp` timeouts and two unused `String.reduceEq` hints | 24.794 | 28.586 |
| `005146-8fc8ef140e69` | Exit 0: corrected target built; focused module/axiom audit passed | 20.581 | 24.260 |

The failed proof locations were lines 99, 111 and 175; unused hints were at
136 and 148 in the captured old module. It produced no fresh successful audit.
Its 17.096-second build phase and failed status remain recorded. The successful
build phase took 5.381 seconds and the audit 4.245 seconds; Lake reported the
changed target itself built in 1.7 seconds. Outer intervals are computed from
the retained driver's launch/exit UTC timestamps; the exit records are actual
subprocess outcomes, not inferred from the producer log.

Both attempts used eight automatic Lake workers and eight Lean threads per
process on CPUs 0–7, with a 16,384 MiB per-process threshold and
`warningAsError=true`. The driver captured a 16,777,216-byte soft OS stack
and unlimited hard stack. Captured maximum child RSS was 1,069,668 KiB for the
failed attempt and 2,110,876 KiB for the successful one; these driver
`RUSAGE_CHILDREN` measurements are not aggregate machine memory peaks.

## Exact checked source and reuse

Both launch records name HEAD `8c3c57994191bd90308911b28c4594be767e0874`.
The first driver patch is empty. The second captures the 4,690-byte uncommitted
proof patch that exactly matches the Git delta to
`065bab040f8db76bf46f0a4cb0bff8b40e28e88d`. It changes eleven added and twelve
removed lines, confined to proof bodies in
`proof/Silver/ApplicationAdmissionPackageComposition.lean`: guard congruences
reuse the existing phase results, loop continuation equality is passed by
function extensionality, and two unused hints are removed. Public statements,
command definitions, native source, premises and prover options are unchanged.

The 1,796 captured source/configuration maps have identical keys and differ
only in that module. Its failed-source SHA-256 is
`a1a24655cb105d682ad0ad3858028f1a11a60d628ed3c89a1bced7567b34f68f`;
the successful captured hash is
`61fa51732e3b21be817b14e4a84ec895c4e79a9f1790595b6f7d521b5ffdcead`.
The corrected Git snapshot and primary integration
`933c5541ba1f071d67f085109242cd17a9499f87` have those exact successful bytes.
The two captured tool/configuration maps are identical.

The workspace was warm: `clean_build=false`, with no independent kernel replay.
Matching dependency objects from earlier checks and the failed attempt remained
available; the corrected target was freshly built and the focused audit was
fresh. These times are not a controlled cold-build comparison. Subsequent
validator edits are outside these past captures; no claim is made that all
current validator files equal either earlier input map.

The [independent checked-proof review](https://github.com/berkeleynerd/silver/blob/fb4c0acf99/docs/reviews/review-f6b7e22223/wrapper-control-checked-review.md)
found no actionable defect in the correction and checked the patch, captured
hash, guard/failure paths and universal callee/local-store statement. Its exact
record is retained in the packet. That review did not run a compiler or prover.

## Retained evidence

[summary.json](summary.json) records both outcomes, commands, resources,
phase timings and captured-source comparisons. [run-packet.tar.gz](run-packet.tar.gz)
contains the exact two launch/exit/outer logs, managed event streams with full
input maps, native Lean logs, successful focused evidence/module list, driver,
old/checked Git source snapshots, exact patch and independent review.
All 18 archive members were read back and compared byte for byte with their
original files or Git-derived snapshots. [artifact-manifest.json](artifact-manifest.json)
records original locations, sizes and hashes.

This packet was collected through read-only inspection; no proof, test, build,
Lean/Lake or managed validation command was launched, and validator sources and
existing evidence packets were untouched. Selected routine setting:
GPT-6.1 Sol / High; actual live model/effort and token/cost measurements were
not independently confirmed. CLI memory was not updated.
