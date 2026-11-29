# Performance-ticket review and response — 2026-11-29

The owner requested Claude Fable 5.2 at Max to assess the remit of #373, #381,
#382, #432 and #433 without experiments, then instructed: **“Let's update the
tickets with the refinements suggested before proceeding to 424”.** The
implementing response below is separate from the verbatim external report.
Ticket updates select planning only; all five implementation children remain
Backlog behind #416 / PR #424. Milestone 24 and the reduced delivery stay complete.
No new implementation milestone or feature merge is selected; the Ravenscar
sequence and existing holds remain.

## Review inputs and observed execution

The fixed packet used planning commit `2a39f14000aa62150d75619f7b31ce1cc5087253`
and implementation/evidence snapshot `d8b1a6140ddd0e90fc84b1d8fea9ab2dea285aff`.
It included captured issue bodies, the three current planning documents and a
readable decompression of the retained package Lean log. Source paths in the
verbatim report refer to the reviewed worktree at that evidence snapshot, not
to paths relative to this document or a claim about later #424 inputs. Short
evidence paths such as `final-lean/README.md` use the packet’s November 28 package
evidence root; `inputs/…` paths refer to the captured review packet.

The retained `monitor-check.json` records actual model `claude-fable-5-2`, explicit
CLI effort `max` (server-side effort was not independently exposed), 1,178.988 s
launcher elapsed and 1,184.193 s managed elapsed. The reviewer used 115 read-only
tool calls: 55 Read, 13 Glob and 47 Grep. No subagents, experiments, builds,
proofs, tests or repository/GitHub edits were performed. The fixed reviewed
worktree was clean at the recorded evidence snapshot and all 14 captured packet
files matched their recorded hashes. Monitoring also made read-only status,
hash and process observations; sampled affinity was CPU 0 under a one-worker
reservation, not a continuous audit.

The CLI reported 108 input, 381,183 cache-creation input, 12,509,976 cache-read
input and 112,941 output tokens, including 86,472 thinking tokens. Its reported
$13.1194272 list-price cost is not independent billing evidence. The retained raw
report SHA-256 is
`685d4b47e394916ec650d064d9fa842a07e267e779aedc6ae6c94a46ebe75cd5`.
The launch/request/monitor packet remains at
`tmp/claude-performance-review-373-20261129/`; the report itself is preserved below.

## Implementing response

Accept the concrete refinements while preserving the assessment order
#432 → #433 → #381, with #382 conditional. Child issues own detailed experiment
and completion criteria; the
[performance record](../proof-iteration-efficiency.md#build-and-proof-performance-tracking--2026-11-29)
and [roadmap](../../roadmap.md#build-and-proof-performance-tracking--2026-11-29)
record the bounded scope and order.

| Owner | Disposition |
| --- | --- |
| [#432](https://github.com/berkeleynerd/silver/issues/432) | Accept two stages: freeze one generated project for bounded proof-worker comparison, then select and integrate a production policy. Use adaptive points 1 → 4 → 2 or 8 only within the managed share. Require matching timed phase/cache baselines, retained reports, strict acceptance/report-record comparison, the final full route and an ordinary package-mode sample. Keep build jobs unchanged. |
| [#433](https://github.com/berkeleynerd/silver/issues/433) | Accept the shared per-check scan/memory hypothesis as the first question on a small leaf, such as `CallsIncludedImpl`. Measure where work and memory go before selecting new proof design. Distinguish actual work reduction from factoring, critical-path/interruption changes and dependency invalidation; retain exact checked structures and bridge meanings. |
| [#381](https://github.com/berkeleynerd/silver/issues/381) | Accept context-first work using verified callee contracts and only proof-safe selective hiding. `Array_Declaration_Model` is an evidenced starting candidate; retain strategy comparison for solver-bound residuals. Preserve all source-policy and correspondence obligations when assessing adoption. |
| [#382](https://github.com/berkeleynerd/silver/issues/382) | Accept passive per-module and concurrent whole-workload memory observations during necessary runs, consulting #433’s first result. Keep the trigger conjunctive: idle CPUs, independent ready work and simultaneous measured headroom. Make no scheduling change from a per-process limit alone. |
| [#435](https://github.com/berkeleynerd/silver/issues/435) | Add the small early-audit child. Reuse the complete audit’s source-policy scan in preflight and its selected-unit advisory classification after focused checks. Retain the final complete audit and one policy/classifier definition. |
| [#373](https://github.com/berkeleynerd/silver/issues/373) | Retain the umbrella and completed delivery. Qualify the long native run as a fresh namespace under a changed timeout policy. Record unit-size sensitivity as a shared hypothesis and prefer useful adoption batching, without making it mandatory or opening decomposition work. |

Several external inferences remain hypotheses or need qualification. The
hand-tallied Lake durations do not establish 99% saturation, task/process
identity or the absence of a serial bottleneck; thread behavior and overlapping
work need evidence. Whole-list scans and similar per-site timings motivate #433,
but do not constitute causal profiling or establish linear growth. The cited
51-second leaf figure is whole-module elapsed, not isolated scan time. Historical
application timings with differing source, host and allocations imply no speedup
ratio or continued scaling.

The prover’s per-process memory option does not bound the concurrent whole
workload at worker count times 1,000 MB. #382 therefore needs simultaneous
whole-workload observations as well as module/process measurements, rather than
assuming that only one condition remains open. Generated-input bytes and Why3
counters are useful #381 diagnostics, not universally load-independent primary
metrics or additive wall time.

The #432 integration examples are alternatives to assess, not approved designs.
An opt-in argument still needs its admission/correspondence analysis; a fixed
count does not acquire permission to exceed its managed share merely through
inherited affinity, and an environment/affinity probe needs an explicit boundary
assessment if proposed. The external report’s “cold” label needs qualification:
the native run used a fresh report namespace without sessions, but
`cache_entries_present=true` and an existing 30,316-file cache were recorded.
A changed cache salt does not establish that every cache lookup missed. This
record does not establish a universal full cold-run cost for policy changes.
Prefer batching where it avoids redundant validation and fits authorized work; do not make every
compiler/tool/token-list change wait for a feature checkpoint. Optional launch
and module-splitting ideas remain suggestions, not additional selected work.

The review’s code/evidence observations inform ticket scope. They do not replace
complete obligations, native/Lean audits, exact source correspondence, unchanged
full domains or required independent review. No implementation validation was
run for this Markdown-only refinement.

## External report — verbatim

The following fenced block reproduces the retained report exactly. Its findings,
recommendations and limitations remain the reviewer’s words; the response above
states what the ticket update adopts or qualifies.

````markdown
# Review of Silver's performance ticket plan (#373, #381, #382, #432, #433)

## Bottom line

Keep the four tickets and the order (#432, then #433, then #381, with #382 conditional). The split targets real costs, but three tickets aim slightly off the mechanism the retained evidence shows, and one recurring cost has no owner.

- **#432** is the best first experiment. The same stress test ran in 139–172 s with automatic jobs on the earlier host and 4,420–6,973 s at one worker, so 1/2/4 is probably too timid a range. Its real difficulty is integration: `-j1` is a literal inside the verified compiler.
- **#433** names the wrong first target. `PredicateBodySourceCandidate` is not special; it is 106 copies of a roughly 50-second check. The target should be that per-check cost, tested on a one-minute leaf module.
- **#382** has two of its three trigger conditions already met by the retained log. Only per-process memory is unmeasured, and that can be collected passively.
- **#381** should be narrowed to context reduction, and its adoption cost stated.
- **One small addition** is justified: the complete audit's source-policy and advisory rules run only after a full native run, and that has caused late failures in three deliveries.

## Per-ticket verdict

| Ticket | Verdict | Change |
| --- | --- | --- |
| #373 | Keep, modify | Record the shared mechanism, the adoption-batching rule and the one-off nature of the 5h18m run |
| #432 | Keep first, modify | Two-stage design, wider worker points, explicit integration decision, report comparison |
| #433 | Keep second, retarget | Per-check scan cost and memory on a single-check leaf; separate work reduction from factoring |
| #381 | Keep third, narrow | Context-first with named mechanisms and load-independent metrics; strategy comparison only as fallback |
| #382 | Keep conditional, narrow and retitle | Open question is per-process peak memory; collect passively; likely resolved by #433 |
| New | Add (small) | Apply complete-audit source-policy and advisory rules before or at focused native checks |

## Established observations

All of this is from reading the packet; nothing was run.

1. **The Lean recovery was limited by total work, not a serial chain.**
   - Lake job durations in `inputs/package-lean-focused.log:3-591` sum to about 40.7k s (my manual tally; the 72 jobs of 100 s or more sum to about 33.1k s).
   - Three workers for 13,674.777 s is 41,024 worker-seconds, so the workers were about 99% busy. Workers are set by `LEAN_NUM_THREADS` (`scripts/check_lean.py:511`).
   - The longest job, 5,335 s, is 39% of elapsed. CPUs 3–6 were idle (`final-lean/README.md:52-55`).

2. **Each kernel-decided check against the output-profile token list costs about 50–62 s, whichever declaration it checks.**

   | Module | Kernel-decided sites | Lake seconds | Seconds per site |
   | --- | ---: | ---: | ---: |
   | `FunctionSourceParts.CallsIncludedImpl` | 1 | 51 | 51 |
   | `PredicateLoopSourcePart` | 1 | 58 | 58 |
   | `FunctionSourceParts.CallsArrayActual` | 4 | 220 | 55 |
   | `PredicateBodySourceCandidate` | 106 | 5,335 | 50 |
   | `PredicateNativeShapeCandidate` | 58 | 3,198 | 55 |
   | `ComposeHelperSourceCandidate` | 39 | 2,406 | 62 |

   - The cause is visible in source: the extractors walk the whole token list and collect every match to prove uniqueness (`proof/Silver/SourceDeclarations.lean:37-51`).
   - The list is the reviewed token copy of the 9,720-line `src/silver_output_profile.adb` (`proof/Silver/ReviewedOutputShape.lean:15-6399`).
   - Checks against small units are far cheaper: `ApplicationPackageFramesCandidate` has 4 sites in 38 s.

3. **Memory, not CPU, set the worker count.**
   - A dense candidate exceeded 8,192 MiB and passed at 16,384 MiB.
   - "Several remaining failing header leaves already consist of one exact equality. Factoring monolithic files alone cannot fix those per-fact limits" (`dense-source-trial/README.md:3-7, 20-26`).
   - Three workers were chosen as 3 × 16 GiB (`driver-launch.json:12-13`). The retained records hold only before and after `MemAvailable`, with no per-process peak.

4. **The application proof command is a constant in verified source.**
   - `-j1` is at `src/silver.adb:214-223`; the command is executed and matched at `:390-401`.
   - It is pinned by `tests/test_samples.py:171`, `tests/test_static_proof.py:37`, `docs/assurance.md:1575` and `docs/trusted-boundary.md:1337`.
   - The policy is steps-based with no timeout. `src/silver.adb` is not a Lake input file.

5. **Existing plumbing already enforces the ceiling.**
   - The managed run narrows affinity for the launcher and every descendant (`scripts/run_history.py:58-84`).
   - `dev.py tool` appends `-j{run.workers}` to direct `gnatprove` calls (`scripts/dev.py:574-575`).
   - `dev.py test` runs unittest serially (`scripts/dev.py:450`).

6. **The stress test has retained history at automatic jobs.**
   - 138.741 s on 2026-10-27 (`docs/reviews/review-fixed-arrays-closing-899a15a5a0.md:157`).
   - 171.737 s on 2026-11-08 under `--jobs 22`, full 22-CPU affinity, production options, no competing run (`scalar-functions-20261107/final-regression/isolated-final/README.md:4-21`).
   - 4,420.116 s at `-j1` on 2026-11-22, with six CPUs reserved and one used (`review-response/maximal/README.md:3-10`); 6,973 s is cited in `tests/test_samples.py:332`.
   - Source, host and CPU count differ, so no ratio follows.

7. **Heavy native helpers are bound by context transformation, not solving.**
   - `Array_Declaration_Model` took 725.575 s with counters of 280.851 s (`inline_trivial`), 148.043 s (`remove_unused`) and 75.873 s (scheduling). Its generated input was 18,342,837 bytes and its Z3 fragments were under 0.151 s (`native-span-repair/README.md:41`).
   - `Signature` is solver-heavier: 1,020.79 s with counters of 124.52 s and 73.35 s (`native-performance-diagnosis/README.md:70-76`).

8. **The 5h18m native run was a cold run under a new policy.**
   - It used a fresh report namespace with `sessions_present: false` (`summary.json:97-100`).
   - The 60-second timeout has a different cache salt from the 30-second caches (`timeout-semantics.md:99-101`).
   - The 75-second audit started from 746 copied sessions (`native-driver-repair/README.md:79`).

9. **Complete-audit rules run only after a full native phase.**
   - `audit_sources` is called at `scripts/dev.py:610-612`; focused runs call only `focus.check_report` (`:608-609`).
   - Late failures of this class: four `Hide_Info` annotations (`docs/scalar-functions.md:312-314`), a reassociation advisory in #410 (`docs/named-array-parameters.md:430`), and again in #416.
   - In #416 the monitor saw the two rows at 18:40:17, 55 minutes into a run that could only fail at 23:03 (`monitor-observation.md:7`).

10. **A context-hiding mechanism is already in use.**
    - The pinned SPARK guide documents `Hide_Info` for large proof contexts (`references/spark/16.1/docs/ug/en/appendix/additional_annotate_pragmas.rst:1178-1199`).
    - `src/silver_library_reports.adb:1979-1991` uses it; the auditor allow-lists it for that file only (`scripts/check_evidence.py:1048-1074`).
    - `silver_output_profile.adb` does not use it.

## Prioritized edits

### 1. #432: measure directly, then decide the integration

- **Run stage A without touching the compiler.**
  - Why: "compare 1, 2 and 4 GNATprove workers" (`432.md:19`) hides that each variant is a compiler source edit.
  - Smallest scope: freeze one generated project from a compile of the stress source. Run the exact policy flags through `dev.py tool --jobs N -- gnatprove … --subdirs=explore/…`. The runner supplies `-jN`, the grant, the affinity and the ledger. Stage B implements only the selected setting and runs the full route once.
- **Change the worker points to baseline, then 4, then 8 or 2 depending on the result.**
  - Why: the grants that occur are 2 (beside dense work) and 6–8 (alone), and observation 6 suggests scaling continues past 4.
  - This costs less wall time than 1, 2, 4. If inputs match, the retained #424 serial result can serve as the reference.
- **Keep the baseline's reports and add a stopping rule.**
  - Why: the test deletes its workspace (`tests/test_samples.py:344`), so nothing shows whether one prover chain dominates.
  - If one chain is most of the time, stop with a no-change result.
- **Replace "memory headroom permits".** The real bounds are N × 1,000 MB of prover memory and the managed share; memory is not the constraint here.
- **Add two correctness checks.**
  - Compare the one-worker and N-worker `.spark` reports as sets of check records, ignoring timing. One pass at N does not show that report acceptance is independent of completion order.
  - Compile one ordinary package-mode sample at the chosen N, because the policy applies to every compile in the suite.
- **State the integration decision openly.** "Smallest allocation-aware policy" (`432.md:23`) assumes a runtime-informed count inside verified code. The options, smallest first:
  1. An opt-in bounded argument through the existing argument interface, defaulting to 1.
  2. A fixed constant confined by inherited affinity. This needs the owner to accept a count above the share, against `AGENTS.md:66-68`.
  3. An environment or affinity probe, which adds a trusted boundary. Avoid this.
- **Batch adoption with the next feature's checkpoint.** A compiler binary change invalidates every retained application test result.
- The build-jobs boundary is sensible as written.

### 2. #433: retarget from one candidate to the shared check cost

- **Change the first target** (`433.md:25`) to the per-check whole-list scan, on an existing single-check leaf such as `Silver.FunctionSourceParts.CallsIncludedImpl`.
  - Why: a trial there costs about a minute; a trial on `PredicateBodySourceCandidate` costs about 89 minutes for the same mechanism.
  - First deliverable: where the 50 s and the memory go for one leaf.
- **Separate two kinds of change in the acceptance criteria.**
  - Work-reducing changes are judged on summed module-seconds and peak memory at fixed workers and threads.
  - Pure splitting into leaves reduces neither. At three saturated workers it gives no elapsed gain; its value is a shorter critical path and less loss on interruption, and only with more workers.
- **Add memory to the motivation** (observation 3). It is the constraint that links this ticket to #382.
- **Add the growth rule:** cost is roughly checks × token-list length, and both grow with each feature added to that unit.
- **Land an adopted change in a commit that already changes the output-profile token list,** so it adds no rebuild of its own.
- Keep the existing constraints. Acceptance should include a diff showing every `Checked` structure and bridge statement unchanged.

### 3. #382: narrow to one measurement

- **Record that the retained run already shows idle CPUs and ready work** (observation 1). The one open condition is measured per-process peak memory (`382.md:9`).
- **Collect it passively** on the next necessary dense Lean run, per module, using existing monitor sampling.
- **Decision rule:** if peak × workers fits with headroom, raise workers and consider one thread per process; otherwise record no change until #433 lowers memory.
- **Retitle.** The title still says certificate chunks and aggregate scheduling.
- **Make it depend on #433's first result.** A real per-check reduction probably closes it.

### 4. #381: context-first with concrete mechanisms

- **Freeze the first candidate from retained data:** `Array_Declaration_Model`, which is transformation-bound.
- **Name the two evidenced mechanisms:** verified callee facts (the span repair) and `Hide_Info` on expression-function bodies the helper does not need.
- **Make generated-input bytes and the Why3 counters the primary metrics,** with elapsed time secondary. These barely depend on cache, workers or concurrent load, which removes most of the matching problem.
- **Demote the strategy comparison to a fallback** for a helper that stays solver-bound.
  - `--proof` is global in `PROOF_OPTIONS` (`scripts/check_evidence.py:92-94`), enforced at `scripts/proof_provenance.py:228`.
  - Adopting a different strategy is therefore a policy change, and by the 30-to-60-second precedent probably costs one cold full run.
- **List the adoption cost.** A `Hide_Info` change needs the auditor allow-list and `docs/trusted-boundary.md:1000-1003` updated. Any edit to the monolith changes its token list and reruns about 11 CPU-hours of Lean checks at the current check form. Adopt after #433, or inside a feature's own edits to that file.

### 5. #373: umbrella text

- **Qualify "5h18m substantial native verification"** (`373.md:28`) as a cold run under a newly changed timeout policy. State that a proof-policy change costs about one cold full run.
- **Record one shared hypothesis:** native context cost and Lean check cost both scale with the size of `silver_output_profile.adb`. Ask #381 and #433 to report cost against unit size. Open no decomposition work until both confirm it.
- **Add the batching rule:** changes to the compiler, `scripts/` or the output-profile token list are adopted inside a feature checkpoint.

## One justified addition

**Apply complete-audit rules early.**

- Why: three deliveries had a native run prove every obligation and then fail the strict audit on something visible in seconds (observation 9).
- Smallest scope:
  - Run `audit_source_policy`, a source-only scan (`scripts/check_evidence.py:1042`), in preflight.
  - Run the non-info row classification on the selected unit's report after a focused `--unit` check.
  - Report violations in the focused summary; add one regression test.
- Owner: a new small child of #373. It is not an experiment, and none of the four tickets fits.

No other new ticket is warranted. Interrupted runs and handoff waits are already handled by the durable launcher and direct handoffs.

## Hypotheses needing later measurement

- The stress test scales with workers well beyond two.
- One shared scan can serve many checks, cutting per-check time and memory while leaving every statement and kernel check unchanged. The form would be a kernel-checked index of declaration sites plus a general lemma per extractor. This is new proof design, not a mechanical edit.
- More Lean workers shorten the dense batch if peak memory allows.
- Hiding unneeded expression-function bodies reduces the transformation counters.

## Optional ideas

- Until #432 lands, launch the serial stress test as its own one-worker run as soon as the compiler binary is frozen, overlapping Lean work.
- `ReviewedOutputShape.lean` holds ten token lists in one module (lines 9, 15–6399, 6401–6423). An edit to any of them rebuilds every check on the output implementation. Splitting is cheap, but only worth it if history shows such edits happen without a body edit.

## Inferences the evidence cannot support

- Any speedup ratio from the 139–172 s and 4,420–6,973 s results.
- That 5,335 s is specific to `PredicateBodySourceCandidate`.
- That three workers was the memory limit; only thresholds were recorded.
- That a focused pass predicts a complete-audit pass.

The ticket disclaimers on 3h48m against 40 s and 5h18m against 75 s are correct.

## Unexamined areas and limits

- Compressed logs, events and monitor samples could not be read.
- The Lean saturation figure is hand arithmetic and assumes Lake durations are action run-times.
- I did not read the compiler's report reader for order sensitivity.
- I did not confirm how Lean 4.34.1 uses threads within a file.
- I did not examine pin edit history, the composition of the full suite, the 880-second Image certificate (`final-chain-repair/README.md:43`), the multi-hour monolith unit run, macOS, or #398.

## Review record

- Selected model and effort: claude-fable-5-2 at Max, per `request.json`. I am running as Claude Fable 5.2; the effort setting is not observable from inside the session.
- Tools used: Read, Glob and Grep only. No subagents, nested sessions or Worca.
- No commands, builds, proofs, tests or experiments were run. No repository, issue or GitHub changes were made.
- Reviewed against planning commit `2a39f14000` and evidence snapshot `d8b1a6140d`.

````
