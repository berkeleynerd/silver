# Linux validation for static tasks, December 15, 2026

[PR #553](https://github.com/berkeleynerd/silver/pull/553) extends
[main at c5536ea9c6](https://github.com/berkeleynerd/silver/tree/c5536ea9c63586da8d8230780a6c1944ecbb69ab).
The implementation under review is
[`337427a7f0`](https://github.com/berkeleynerd/silver/tree/337427a7f0e26aa8cf12694a4d8516839cdc107c).
The [first delivery review](delivery-review-a17f.md) covered
[`a17fcdb8bf`](https://github.com/berkeleynerd/silver/tree/a17fcdb8bf6fecd03f3e8cb507ff793e99955f2f).
The [form-reader repair](focused.md#repair-of-the-form-reader) is the
only later implementation change. The [independent repair review](repair-proof-review.md)
covers that change, the focused helper proof and both Lean runs.
The [independent closing review](qualification-review.md) accepted
the Linux evidence at [`0cc110e03f`](https://github.com/berkeleynerd/silver/tree/0cc110e03fe446cfb9354767b1fd6b1e4d5f36e1)
with no blocking findings. The final record adds that review and
this summary. The owner retains the merge decision. Keep #418 open
until the reviewed change reaches main.

The results here apply to Linux x86-64. No macOS run is claimed.

| Item | Evidence |
| --- | --- |
| #547 · Form, activation and capacity | [Original producer probes](../README.md), [bounds](../capacity.md) and [initial review](../admission-review.md) |
| #548 · Readers and original units | [Focused native and Lean checks](focused.md), [source-shape review](pin-inventory.md) and [physical comparison](../../../assurance.md#static-tasks-and-persistent-loops) |
| #549 · All finite schedules | [Execution, interference and exclusion](delivery-review-a17f.md#execution-and-interference-549-and-543-f3) and [runtime assumptions](../../../trusted-boundary.md#static-task-boundary) |
| #550 · Discharge and reporting | [Review findings and fixes](findings.md), [ALI](ali-review6544.md), [policy](policy-followup-c5e1.md) and [delivery](delivery-review-a17f.md) |
| #551 and #554 · Delivery and samples | [Test applicability](regression-delta.md), [Rosetta assessment](../../../../rosetta/assessment-static-tasks-20261215.md) and [execution limits](../../../static-tasks.md#execution-and-evidence) |

## Matching inputs

The [input comparison](input-comparison.json) ties the Linux runs to
`337427a7f0`. The focused and complete Lean runs used the same 3,133
source inputs. Every one matched the final regression selection, and
all 159 inputs shared with the native proof matched. The comparison
also checks the regenerated Lean workspace files against Git.

The native verifier and regression compiler used separate worktrees.
All 12 tool digests and 2,729 of 2,732 build inputs were identical.
The generated `silver_build.ads` and `silver_image_config.ads` differ
only in absolute checkout paths. Alire's local settings also differ
in the index update timestamp. Replacing just those path prefixes and
that timestamp for comparison accounted for all differing bytes. The
original hashes remain in the respective run records.

## Native compiler

The integrated compiler proof uses a **warm solver cache** under the
4,000 MiB compiler policy. The [seed manifest](cache-seed.json) identifies
165,129 copied entries from `20261214T155520-2461d6aa5d38` under matching
policy, lock and tool hashes. The entries had independent inodes and
matching content. No prior report, proof session or focused cache was
copied. The [ten focused checks](focused.md) and the project-wide check
have separate results. Sample application proofs use their own policy.

The [first integrated attempt](first-full-failed.json) on `a17fcdb8bf`
ended after 27,882.586 seconds. Of 2,423 flow and 21,369 proof checks,
the only unresolved check was the postcondition for `Read_Form`.
[Three solvers timed out](read-form-diagnosis.md). An isolated focused
run reproduced it. Both failures remain in the [run history](runs.json).
The successful focused repair used separate storage. The next full run
used the original policy cache, including results from the failed attempt.
No entries were selectively removed. It started with no proof sessions.
The reports and sessions of the first attempt were preserved separately.

That [second attempt](interrupted-native.json) on `337427a7f0`, run
`20261215T141013-450e5cb25ec9`, stopped before writing a terminal
journal event or a complete provenance record. The cause is unknown.
The preserved directory held 84 of 85 unit reports and 297 Why3
sessions for the remaining unit, `silver_output_profile`. No complete
result or elapsed duration is assigned to that attempt.

At 22:26 UTC the managed registry showed the interrupted run inactive
and all workers released. The next run, `20261215T222819-6d18d1416112`,
started at 22:28 UTC on CPUs 0–7. The native command changed only the
worker count from four to eight. All 2,732 prepared inputs, 12 tools
and the policy-specific cache path matched. GNATprove retained the
sessions and cache and forced unit analysis to regenerate the reports.

The [full audit](native-full-inventory.json) passed at 22:51:39 UTC
after 1,389.986 managed seconds. It covers **85 units, 2,423 flow
checks and 21,368 proof checks**. Of 1,553 entities, 1,473 were in
mode `all`. The specification-only count comprises 18 imported and
62 vendor entities. The inventory lists the five local helpers
analyzed in their calling contexts.

The audit compared all 87 report digests against the live and retained
outputs, checked the provenance manifest, and matched the 23,791 checks
and 6,834 diagnostics to all 30,625 SARIF results. The comparison
included the related location for the loop in
`silver_static_task_evidence.adb`. All ten focused selections matched
the corresponding full check records, including multiplicities.

All 67,620 proof-attempt groups had a valid answer. Individual attempts
included 15 timeouts and two Z3 memory failures. Other solvers proved
each affected group. Attempt records can reflect cache hits and do
not measure the time or memory spent in this invocation. Separately,
the 305 saved Why3 sessions marked all 34,983 recorded goals proved.
Session counts depend on reuse. Coverage comes from the regenerated
unit reports and the full audit.

## Lean

The [complete Linux audit](lean-complete-verified.json) on `337427a7f0`
passed in run `20261215T172007-2eb8757f6bb7`. Lean 4.34.1 built
`Silver.Audit` incrementally and ran a fresh axiom audit. The audited
module list matched all 3,017 project modules, including the 48 static
task modules. The 290,597 declarations used only `propext`,
`Classical.choice` and `Quot.sound` as foundations.

Both the [focused run](focused.md#lean) and the complete run used
three Lake workers and three threads per process on CPUs 5–7, with a
16,384 MiB setting per process. The complete run took 120.955 seconds
in the managed journal and 130.111 seconds including runner setup.
Both phase exits, the log digest, 3,133 source inputs, 3,019 workspace
inputs, 18,094 artifacts and both tool hashes were checked. The run
reused existing build products and omitted the optional separate
kernel replay.

The [earlier complete audit](lean-complete-a17f.json) at `a17fcdb8bf`
predates the invariant change. Across the two full audits, exactly
two source digests changed, for the Ada body and `ReviewedOutputShape`.
The workspace comparison also identified the regenerated
`OutputBodyCertificate` and line files 0, 5 and 6. All six changed files
matched their Git contents at `337427a7f0`. The tool hashes were unchanged.

## Regression and sample execution

[Full suite and rerun](regression-verified.json) ·
[Independent dependency comparison](regression-delta.md)

| Revision | Run | Inputs rehashed | Test seconds | Result |
| --- | --- | ---: | ---: | --- |
| `2d14b1c31d` | `20261215T033705-acd97f41de31` | 3,391 | 15,548.015 | 1,087 of 1,087 passed |
| `a17fcdb8bf` | `20261215T075657-672714950d97` | 3,399 | 582.904 | 33 of 33 affected methods passed |
| `337427a7f0` | `20261215T140956-279c9b8a43a0` | 3,399 | 913.243 | 191 of 191 affected methods passed |

All three runs used one worker on CPU 4, a 65,536 KiB soft stack and private
host-backed temporary storage. Each run retained its compiler and adapter hashes
from start to finish. Each expected method occurred once per
selection, with no missing results, skips or failures. The full run
includes 72 new tests, both sample manifests and the maximum dynamic
expression. The [20-file change](https://github.com/berkeleynerd/silver/compare/2d14b1c31da8dd76a3180b7be1f9d7162b7f26a2...a17fcdb8bf6fecd03f3e8cb507ff793e99955f2f)
affected 18 Lean sources and two documentation pages. All 17
`test_lean_source` and 16 `test_platforms` methods ran again. The final selection
supersedes those 33 results.

The [independent comparison for the repair](regression-proof-delta.md)
checked the six changed files, both builds and every changed compiler
byte. The adapter was identical. In the loaded compiler image, two
ELF section-table offset bytes and the four-byte GNAT binder checksum
changed. Instructions, dynamic relocations and unwind data matched.
The rebuilt compiler came from `20261215T140639-d375db70ebcd`.
The final selection covered all 189 source-dependent tests, including
the earlier 33, and two installed-compiler controls. All 3,399 prepared
inputs and the 191 terminal method IDs were checked. The remaining 896
passes come from the full run, giving 1,087 distinct methods. The
[reconciliation](regression-verified.json) lists both sets by method ID.

The [initial coverage review](regression-inventory.md) led to a complete
Linux run and three focused controls. In `20261215T033600-f7c0b86396f7`
the driver checked a long logical package through its physical alias and
rejected a mixed package before proof. A controlled producer replay
showed that a missing worker witness or a mismatched ALI prevented build
and publication. Its complete control reached publication.

Two additional [CLI cases](additional-cli.json) used the compiler built
in `20261215T061654-1378bd68ecc1` at `a17fcdb8bf`. Run
`20261215T061731-80b77d1d0331` called the existing
[application observer](../../../../tests/test_static_task_execution.py)
on the single-worker package with a Boolean cell initialized to False.
One procedure contained only `null;`. The other initialized an unused local
Boolean and assigned True then False to the cell, provoking an advisory.
Both passed admission, compilation, byte and configuration comparison,
independent report audit and one second of silent two-thread execution.
SIGTERM stopped each process group and the observer reaped each program.
The [rerun](repair-cli.json) on the repaired regression binaries
passed both cases again in `20261215T142548-f570897eb5a6`. All 257
prepared inputs and the hashes of both binaries matched. These extra
cases are separate from the unittest inventory.

The [checkpoint sample](../../../../samples/rosetta_checkpoint_synchronization/main.adb)
exercises two distinct workers. Each can advance only after the other
completed the previous step. Eventual advancement requires both workers
to keep acquiring the lock. The observation interval establishes neither
that progress assumption nor universal safety. The latter follows from
the [finite-prefix argument](../../../assurance.md#static-tasks-and-persistent-loops).

At `1bf395a86b`, all 1,782 generated task pages plus the list and
progression matched a separate render. The SHA-256 digest of the sorted
JSON map of paths to file digests was
`1403dbf0cc8fd5ac9e9938eec450e41d432e4b70cd6eee881ca5547dac0e2a1f`.
The render inputs and outputs are unchanged. Checkpoint synchronization
is item 96 in Stage 1. The [16 project stage fields](stages.json)
agree with the generated positions for both open and closed stages.
Each row lists the issue number, stage and construct identifiers. [#554](https://github.com/berkeleynerd/silver/issues/554)
tracks only `static-protected-task-loops`. Broad tasking stays unsupported.

## Timing and scope

From the [planning merge](https://github.com/berkeleynerd/silver/commit/c5536ea9c63586da8d8230780a6c1944ecbb69ab)
at 01:35 UTC through native success at 22:51 UTC on December 15,
validation and implementation spanned about 21 hours 16 minutes.
The [120 managed runs](runs.json) include three full compiler attempts,
two complete Lean successes, focused work, regression and producer
checks. Independent work overlapped. The recorded worker affinities
were disjoint during concurrent runs and covered at most eight CPUs.
The interruption's lease observation bounds overlap only. The interval
includes waiting and recovery and excludes the closing review.
The closing review took 345 seconds and finished at 22:59 UTC,
about 21 hours 24 minutes after the planning merge. The reviewer
checked the retained results without rerunning builds, tests or proofs.
The PR description clarifies that a separate Main imports the package
and executes only `null`.

This delivery adds one Rosetta mapping, Checkpoint synchronization.
The long compiler attempts and repeated source-proof work support
keeping the next proposed entry and barrier increment separately
scoped, with focused checks before integrated validation. The owner
has selected no further tasking increment.

## Rework and review scope

The [earlier findings](findings.md) include the repairs to the independent
audit. The exact review targets remain in the historical reports. The
[initial native inventory](native-inventory.md) and [regression analysis](regression-delta.md)
predate terminal results. Their pending items are reconciled in the
current record. The [source review](delivery-review-a17f.md) covers the
proof, compiler, assumptions and sample, without a reviewer rerun.

Four early test runs failed. An unconstrained aggregate prevented the
report probe from compiling. The corrected report tests passed in
`20261215T020523-2082dd9d332a`. The old catalogue assertion and the
keyword case are covered in the findings. The deep producer test exceeded
its original 120-second allowance. Only that test was given 600 seconds.
The repaired focused selection passed 177 tests in
`20261215T030922-4b51b1a4d0e2`. The additional malformed ALI controls
passed with 28 tests in `20261215T031339-7a85f95ed389`. The
[focused proof record](focused.md) describes the Lean repairs.

The review assignments for admission, native reports, source and
correspondence, ALI, policy and final delivery selected GPT-6.3 Astra
at Max. Recorded intervals were 282 seconds for admission, 513 seconds
for native reporting and 397 seconds for the combined source review.
The Main proof diagnosis, the 637-second reader diagnosis and the
268-second review of the repair and Lean evidence also selected Astra
Max. The final regression comparison took about four
minutes on the repaired inputs. The dependency and
findings inventories and the recovery timing check selected GPT-6.2
Sol at Extra High. The closing
findings inventory took about 294 seconds. The lead integrated the
worker, safety, native reporting, ALI, driver, tests and documentation
contributions. Independent runtime confirmation of model variants and
efforts, settings for assignments without a retained record, other
agent intervals, token totals and cost are unavailable. The execution
times of parallel jobs overlap.
