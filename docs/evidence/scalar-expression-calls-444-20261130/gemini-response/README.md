# Gemini response validation

Linux x86-64, December 4, 2026. The joined endpoint run used `fa5734803e`.
The focused amendment, complete audit and stable regressions use
`b8d8e0472768dcfe0b90f76d183532f07136c3e7`. The owner-authorized repair covers sequential
procedure-output assignments, the single-file source checks and the five
regression additions. [Review response](../../../reviews/review-c266f90cd0-gemini-response.md)

## Lean and actual source

Four focused helper and caller runs checked the Main-local and package streams
at full domain before they joined. Two batches covered the Main-local executor
and its direct declaration callers. Two package batches covered the original
output layout, entry and locality proofs, installation agreement and the packed
object walk. The split-run index retains all 4 successful and
13 failed attempts, including their commands, input identities, logs
and development diagnostics. The package object transfer preserved newer
primary artifacts. The canonical builds rechecked dependencies.
[Focused runs](focused-run-summary.json)
[Managed focus diagnostics](focused-diagnostics.jsonl.gz)
[Cache seed](package-cache-seed.json.gz)
[Cache integration](package-cache-integration.json.gz)

| Check | Managed run | Modules / declarations | Lake workers / Lean thread setting, memory ceiling | Build / fresh audit (seconds) |
| --- | --- | --- | --- | --- |
| Joined public endpoint | [`20261203T223356-045d87319f25`](final-runs/20261203T223356-045d87319f25) | 2,205 / 229,695 | 2 / 2, 24,576 MiB | 5140.480 / 9.632 |
| Final five source checks | [`20261204T000027-330d94d524af`](final-runs/20261204T000027-330d94d524af) | 2,205 / 229,695 | 8 / 8, default | 6.780 / 7.945 |
| Complete incremental audit | [`20261204T000127-b21bb6ba0e1c`](final-runs/20261204T000127-b21bb6ba0e1c) | 2,521 / 260,567 | 8 / 8, default | 44.786 / 8.369 |

All three fresh audits found only `propext`, `Classical.choice` and
`Quot.sound`. The final inventory matches all 2,521
tracked Lean modules, 2,631 committed
inputs, 2,523 prepared inputs and both selected
Lean tools. The complete managed run recorded 15,118
compiled artifact hashes. It reused the populated cache and performed the
whole-project axiom and import-coverage audit. Separate kernel replay was
outside this run.
[Run and input reconciliation](final-results.json)
[Independent proof review](../../../reviews/review-c266f90cd0-sequential-outputs.md)

The joined run reserved CPUs 0,1. From
2026-12-03T22:48:11.286780+00:00 through 2026-12-04T00:00:41.361275+00:00, the
passive monitor took 146 samples at 30-second intervals.
Peak summed process RSS was 17.37 GiB,
and minimum sampled host MemAvailable was 44.62 GiB.
The source-candidate process peaked at 16.21 GiB RSS.
The runtime created up to 100 observable OS threads with its Lean thread setting of two.
Each sampled thread ran within the reserved CPU affinity. Summed RSS can count
shared pages twice. The sampler can miss short-lived processes and peaks
between observations. The monitor recorded no affinity or memory-event exceptions.
[Resource summary](joined-resource-summary.json.gz)
[Resource samples](joined-resource-samples.jsonl.gz)

## Native and regression applicability

The retained native proof `20261202T150232-bff294c5404c` discharged
22,324 checks across 81 units and 1,407 entities. The final comparison
rehashes all 154 governed repository inputs against both the checkout and
the commit, all 12 selected native binaries and the selection lock. Across
all 2,691 prepared native inputs,
2,688 matched byte for byte. The comparison
identifies three previously reconciled checkout-local paths and one
additional unselected Alire index entry.
[Final native input and tool comparison](final-native-applicability.json.gz)

The stable run [`20261204T000918-522eb80993d1`](final-runs/20261204T000918-522eb80993d1)
passed all 15 selected identities in 415.563
seconds of unittest time. These comprise five additions and ten affected
prior identities. Three new fixtures ran the Silver application proof/report
audits, compilation and their executable checks. The observed unittest
process used a 16 MiB soft stack on Linux. The full final census is
864 prior applicable results and 15 fresh results. The prior
873-test run and the five-case development run retain their original
failures. The first stable run, `20261204T000259-3fbf5580551a`, also failed.
All five new cases passed in it, but three platform-test methods reached
`ENOSPC` on the overlay backing `/tmp`. Its five failure records include
three per-host subtests of one method. The overlay had 203 MiB available
after fixture cleanup. The replacement ran the same 15 selectors with the
same inputs, automatic allocation and 16 MiB stack, using a private
workspace directory on a filesystem with 491 GiB free for temporary files.
The Rosetta inputs and all 12 existing fixture results retain their
earlier reviewed applicability.
[Regression partition](regression-partition.json.gz)
[Independent input and identity reconciliation](regression-review.json.gz)
[Observed test process settings](final15-process-settings.json.gz)
[First stable attempt](final-runs/20261204T000259-3fbf5580551a)
[Temporary-storage diagnosis](test-tmpdir-recovery.json.gz)
[Failed attempt process settings](failed-test-process-settings.json.gz)
[Independent regression review](../../../reviews/review-c266f90cd0-regressions.md)
[Earlier acceptance](../regression-20261203/final-acceptance.json.gz)

## Native applicability — December 3, 22:18 UTC

`native-input-applicability.json.gz` compares the 154 tracked inputs of successful
native run `20261202T150232-bff294c5404c` with both HEAD `1648bb500a` and current
worktree bytes, and rehashes all 12 selected tool binaries. All match. The earlier
checkout-local prepared-input reconciliation remains in
`../native-terminal-20261203/final-delivery-input-comparison.json.gz`.
This comparison reuses the existing compiler proof; it is not a new proof run.
The final comparison above uses the repaired snapshot.

## Five new regression cases — December 3, 22:16 UTC

Managed run `20261203T221650-6c42c5a91313` executed all five new identities on
test commit `1648bb500a`. The three full compilation fixtures and two admission
control methods all returned `ok` in 27.426 seconds. The wrapper then failed
because proof inputs captured by the managed run changed during the concurrent
proof repair. **The run remains failed development evidence.** The stable run above covered the five
identities together with the affected proof tests.

The invocation set the Linux soft stack to 16 MiB and reserved one worker.
The lead directly observed parent PID 1116089 with a 16,777,216-byte soft stack,
CPU affinity 0 and one thread. No descendant snapshot was retained by the lead;
the managed reservation/affinity record and inherited process settings are
separate evidence. The unchanged package/local/concat fixtures passed their
required report auditing, compilation and executable-result assertions.

The compressed `events.jsonl` and `native.log` files are byte copies of the
managed run's records, retaining the terminal input-change failure.
