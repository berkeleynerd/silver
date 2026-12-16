# Independent Linux qualification review for #418 and PR #553

**Accept the evidence for the bounded delivery.** I found no blocking
discrepancy in the remaining proof, regression or scope checks.
The owner retains the merge decision. Keep #418 open until the reviewed
change reaches main.

| Role | Commit |
| --- | --- |
| Reviewed tree | `0cc110e03fe446cfb9354767b1fd6b1e4d5f36e1` |
| Implementation | `337427a7f0e26aa8cf12694a4d8516839cdc107c` |
| Main baseline | `c5536ea9c63586da8d8230780a6c1944ecbb69ab` |

The reviewed tree is a documentation-only child of the implementation.
I used the [source review](delivery-review-a17f.md) at `a17fcdb8bf` and
the [review of the six-file repair](repair-proof-review.md) at `337427a7f0`.
I checked the [delivery record](README.md), prior [findings](findings.md),
issue criteria and proposed PR claims against the pinned files and retained
Linux x86-64 evidence. I ran no builds, tests or proofs.

## Native closure and source correspondence

* The first full run and focused reproduction failed on the `Read_Form`
  postcondition. The [repair](read-form-reconciliation.json) retained that
  postcondition, the full domain and executable behavior. Across all units
  the only removed site was the precondition at line 9714 for the replaced
  scan call. The repaired postcondition at 9699:27 has a valid Z3 answer.
  I matched the ten [focused selections](focused.md) to the full site
  counts by unit, owner, rule and locations, preserving multiplicity.
* I assigned no success to interrupted run `20261215T141013-450e5cb25ec9`.
  Its preserved output lacks the profile report and complete provenance.
  I checked the released reservation and the matching prepared inputs for
  `20261215T222819-6d18d1416112`. Its GNATprove command changed the
  worker count from four to eight, retained sessions and the same cache,
  and forced full analysis. The donor, first run and recovery used the
  same policy, lock-specific cache suffix and tool digests. I verified the
  manifest digest for 165,129 seed entries. Solver timings can reflect reuse.
* I rehashed the 2,732 native inputs, 12 tools, receipts and all 87 live and
  retained reports. The complete provenance, invocation and successful
  journal agree. The 85 unit reports have 1,473 entities in full mode and
  80 specification-only entities in imported and vendor groups. No task
  implementation depends on a new exemption. I found no skipped proofs,
  `pragma Assume` entries or unresolved checks. All 67,620 proof groups contain
  a valid answer, including groups with a timeout or memory failure.
* The 2,423 flow checks, 21,368 proof checks and 6,834 diagnostics matched
  all 30,625 SARIF entries by owner where present, location, rule, message,
  related location and disposition. The related site in the task evidence
  unit points from line 239 to line 241. The 34,983 saved goals in 305
  Why3 sessions are marked proved. The regenerated reports establish
  coverage independently of those session counts.
* I checked complete Lean run `20261215T172007-2eb8757f6bb7`, its receipts,
  3,133 input digests and audited module list against the implementation.
  Its incremental build and fresh audit covered 3,017 modules, including
  all 48 task modules, and 290,597 declarations with only `propext`,
  `Classical.choice` and `Quot.sound`. The [input comparison](input-comparison.json)
  holds across source, build and test worktrees. The differing build bytes
  are checkout paths and the Alire index timestamp. The repair review covers
  certificate reconstruction and compiled Lean artifacts. No independent
  kernel replay or macOS execution is claimed.

## Regression and samples

I reconstructed 1,087 methods from the final test files, including 43
inherited cases, and matched the terminal results and hashes of all three
[regression runs](regression-verified.json). The full run at `2d14b1c31d`
passed every method once. All 33 intermediate methods are among the 191
passes on the repaired build. The other 896 retained passes and those
191 form disjoint sets covering the final inventory.

I checked the [dependency review](regression-proof-delta.md), the rebuilt
compiler and unchanged adapter, the 3,399 repaired inputs, selectors and
logged settings. I independently compared all loaded ELF segments. The
only six changed bytes are the section-table offset and exported body
checksum. This supports reuse for installed-compiler behavior, including
the two manifest tests. The source-dependent probes and two additional
installed-compiler controls passed on the repair. Both extra single-worker
CLI cases also passed on that build.

## Applicability and remaining scope

The language, catalogue and source agree on one singleton, one or two
workers, complete ordered bodies, one direct parameterless protected
procedure call per loop and a separate null Main. The finite route retains
precedence. I checked the exclusion in `StaticTaskInspectSource` through
`physical_delivered` and the passing two-getter regression. The concurrent
form has no ordinary wrapper, getter, output prefix or copy-back path
for #543 F3. The finite control remains admitted.

The source duties and generated obligations in `StaticTaskToolSafety`
and `StaticTaskToolPipeline` cover the initializers, operations and distinct
worker sites even on a shared target. The delivery argument uses observations
for that job, work and proof count. It reaches the publication request.
The native raw policy and independent audit have separate roles. The
[documented premises](../../../trusted-boundary.md#static-task-boundary)
on the producer, selected libraries, runtime, compilation and workspace
still apply. The physical reader remains parameterized as described under
#542. I found no Oracle change, new project axiom or additional premise
needed to reconcile the evidence.

The counter and checkpoint had the bounded Linux observer, with explicit
stop and reaping. The checkpoint assignments preserve the three arrival
states at release. A pending worker cannot advance again until its peer
finishes the round. Eventual advancement requires both workers to keep
completing calls. Finite-prefix safety includes waits and preemption
without this progress premise. I matched the retained render digest over
1,784 files, the 16 recorded stage rows and Stage 1 item 96 for #554.
Only `static-protected-task-loops` is gained here.

The [bounded scope](../../../static-tasks.md#why-the-form-is-bounded)
accounts for omitted task identities, local control, ownership and
multi-acquisition forms. Entries and barriers, clocks and delays, and
broader runtime integration stay with #419–#421. Jorvik remains a later
reassessment. I matched all 120 recorded run outcomes or interruption
states and reservation intervals to the journals and release evidence.
The failed attempts retain their dispositions. The documented repairs for
#555–#568 and the two earlier independent reviews cover the critical
implementation changes for #547–#551.

## Review accounting

The lead selected GPT-6.3 Astra at Max effort. Independent confirmation
of the runtime model and effort, token usage, token budget and cost was
unavailable. This read-only review used CPUs 0–3 for substantial reads.
Measured on December 15, 2026 from 22:53:50 to 22:59:35 UTC,
345 seconds elapsed from the first clock reading to report creation.
