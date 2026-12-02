# Native contract failures and resource diagnosis — 2026-12-02

The owner requested an explanation of solver time/memory failures, then agreed
to repair missing contract facts before changing budgets. The owner also noted
that 4 GB per solver is reasonable on the host's eight-CPU, 64 GB allocation.
That is the next proposed memory comparison if a repaired complete helper still
hits its cap; no global limit or application proof recipe has changed here.

## Failed containing-unit run

Canonical focused run `20261130T211729-e7b57117a8fc` failed on December 1 at
07:22:42 UTC after 36,308.747 seconds (about 10.1 hours). It checked the whole
`silver_output_profile.adb` unit on CPUs 0–3 with four workers, level 2,
CVC5/Z3/Alt-Ergo and a configured 60-second timeout. Level 2 supplies the
otherwise implicit 1,000 MiB solver address-space limit. The timeout is a policy
value, not a measured wall/CPU limit; see the explanation below. Its source SHA-256 was
`ec82bcd6863ef0b9c7d4e69635520d0415266f7149b0a6e02cc9b6f73962515a`;
the retained `.spark` SHA-256 is
`c9686c7150c6319fddd1879693ef03248459a0b88f6242b46f879098acac194f`.

The report contains 759 flow diagnostics and 5,573 successful proof diagnostics,
plus 18 unproved source sites. The adjacent compressed JSON is an agent-produced
extraction of each failing root, including the separate counterexample followup.
It excludes successful sibling subgoals from these totals:

| Solver | Results on the 18 unproved roots |
| --- | --- |
| Z3 | 12 timeouts; 6 out-of-memory results |
| CVC5 | 10 timeouts; 8 unknown/incomplete results |
| Alt-Ergo | 14 timeouts; 4 unknown/unrecognized results |

No counterexample was reported. The combined diagnostic limit flags can include
the optional counterexample attempt: the primary-condition postcondition at
original line 5715 had CVC5 incomplete, Z3 out of memory and Alt-Ergo unrecognized,
with a timeout only in the later counterexample attempt. The extraction retains
that distinction. Source diagnostics also expand to many Why3 subgoals, so the
18 failing roots do not account for the full run's cost.

There is no retained evidence of whole-host memory exhaustion. Historical peak
RAM was not recorded, and the host rebooted afterward. Current free RAM or
current-boot OOM counters cannot establish conditions during that failed run.

## Configured timeout versus actual process limits

Current live solver processes independently confirmed the
[November 28 timeout diagnosis](../../bounded-library-packages-416-20261128/native-performance-diagnosis/timeout-semantics.md):
`--timeout=60` gives these attempts a **241-second Linux CPU guard**. Why3 sees
`%t` in the expanded cache-wrapper command and assumes the solver enforces an
internal time limit. With zero steps it grants an outer `4*t+1` allowance.
The wrapper actually uses that number only as a cache-key salt; the main
solver receives no internal timeout argument. Qualifying unsuccessful attempts
are then reported as `Timeout` with the original time value, 60. Successful or
memory-limited answers can also occur after 60 CPU seconds.

The exact pinned [limit adaptation and reporting code](https://github.com/AdaCore/why3/blob/9390baf120ef260547dfa14f08e11c890b203d9c/src/driver/call_provers.ml#L448),
[OS-limit implementation](https://github.com/AdaCore/why3/blob/9390baf120ef260547dfa14f08e11c890b203d9c/src/server/server-unix.c#L359)
and [cache-wrapper argument handling](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/gnatprove/spark_memcached_wrapper.adb#L294)
agree with the installed-binary diagnosis and current `/proc` observations.
The observed soft and hard limits were 241 CPU seconds and 1,048,576,000 bytes
of address space. The latter is 1,000 MiB, despite the command help's MB label.

These guards apply per process, not per source diagnostic or complete helper.
Splitting, additional provers, counterexample attempts and scheduling add work.
Summing normalized report times cannot reconstruct actual CPU use or explain
the whole unit's elapsed time. No timeout adjustment or tool patch was made.

## Repair-first checks

The private worktree `tmp/native-containing-unit-444-dec2` keeps its writable
focused sessions/cache separate from the delivery workspace. The first patch
exports successful atom operand counts, factors fixed-array equality through
checked ghost helpers, and preserves package completion counts. It changes no
runtime parser branch or admitted input domain. Whole-helper checks retain the
original policy and all runtime, flow, contract and termination obligations.

| Helper | Successful managed run | Total checks |
| --- | --- | ---: |
| `Same_State_Set` | `20261202T005504-f5b542f96a3e` | 3 |
| `Same_Read_Effect` | `20261202T005601-0e1de58b1cfc` | 3 |
| `Same_Body` | `20261202T005642-6796e05cc4d0` | 3 |
| `Same_Condition` | `20261202T005714-f3b0184fe19d` | 3 |
| `Lemma_Condition_Equality` | `20261202T005746-f37f84211610` | 70 |
| `Lemma_Body_Equality` | `20261202T005842-3711f272a1a1` | 7 |
| `Image_At` | `20261202T005915-2cfeaa1d5b3a` | 28 |
| `Value_At` | `20261202T010103-ae1e1036fb6e` | 33 |
| `Expression_Step` | `20261202T010245-dbe82e9ab639` | 25 |
| `Package_Signature_At` | `20261202T010406-4bac4aaae137` | 81 |
| `Package_Completion_At` | `20261202T011548-2603c5f1334b` | 59 |
| `Model_Union_Reads` | `20261202T012618-b996377c1a46` | 3 |
| `Expression_Tail` | `20261202T012701-10ea07068a24` | 17 |
| `Condition_Tail` | `20261202T013546-0911768bcef7` | 28 |
| `Expression_At` | `20261202T013855-4721ff51d529` | 41 |
| `Condition_Model` | `20261202T014130-c1a0460139cb` | 16 |
| `Read_Primary_Into` | `20261202T015532-4f7627fea615` | 113 |
| `Read_Chain_Into` | `20261202T020420-c09a401c0ae7` | 252 |
| `Read_Condition_Into` | `20261202T024340-3bf73cfed36f` | 100 |
| `Package_Spec_At` | `20261202T025651-992319b7c212` | 45 |
| `Read_Boolean_Factor_Into` | `20261202T030231-4b6fee2e8fab` | 92 |

These clear all eighteen original failing sites at unchanged solver limits. The first eleven were
2509, 2556, 4868, 4874, 4925, 4945, 10624, 10644, 10665, 10703 and 10709;
the later checks cover the expression and condition model/loop repairs.
The expression-state postcondition previously exhausted Z3's memory; the
operand-count range check timed out in all three solvers. Both now pass without
raising either limit. The first repair is committed on the native worker branch at `9530750b59`.
The primary-reader check covers original lines 5715, 5825 and 5845;
`Read_Chain_Into` (5753) passed at 02:43:40 UTC after 2,354.718 s,
with 4 flow and 248 proof checks. The three affected-caller checks then passed
on CPUs 0–3: 2 flow / 98 proof in 786.392 s, 9 / 36 in 335.657 s, and
4 / 88 in 412.757 s respectively. Their source is the final repaired
`silver_output_profile.adb`, SHA-256
`34dad57ba1969d4fcea502d394ed77b4b0b674829877c204c4c858d11c394230`.
These successes do not
turn the failed containing-unit run into a passing result or establish complete
native assurance.

Two unsuccessful repair attempts remain retained as failures:

- `20261202T012809-2ff0288a7c0f` exposed a termination precondition on an
  added unconditional ghost call when `Next.Position = 0`. The repair retained
  three-case equality transport and removed that call; the complete
  `Expression_At` check above then passed.
- `20261202T014301-0268005aadf4` proved the original primary-reader failures,
  but a new `Same_Condition (Result, Expected)` assertion in the validity-call
  branch remained unproved. CVC5 returned incomplete, Z3 and Alt-Ergo reported
  normalized timeouts, and no prover reported out of memory. The next repair
  transports equality through the checked invalidation and path updates;
  the complete 113-check primary-reader run above then passed. The successful
  validity-call path already clears `Result.Reads` before its cursor/path
  updates; no missing runtime initialization or changed precondition was found.

The native repairs are integrated in delivery commits `0edb8c6ecb` and
`e2d1afb8d5`, with the final source hash matched to the worker. Final delivery
integration must still reconcile the changed ghost model equations with their actual
source correspondence, including `Model_Union_Reads`; these focused results do
not justify updating source pins alone.

## Current resource observations

The host reports eight CPUs and about 62 GiB of RAM. The pinned GNATprove
[scheduler source](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/gnatprove/gnatprove.adb#L940)
passes the native worker allocation to `why3server -j`. The early observed
server had `-j 4`; the three configured prover kinds share those slots. The pinned
[configuration](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/gnatprove/configuration.adb#L2389)
supplies the 1,000 MiB level-2 default, while Silver overrides its timeout to 60 s.

`live-samples.json.gz` contains 61 agent-collected `/proc` samples at two-second
intervals, 01:00:38–01:02:38 UTC. These are observations, not runner-produced
peak measurements. They saw at most four simultaneous solver processes; every
observed native thread was confined to CPUs 0–3, and the two observed Lean lanes
to CPU 4 or 5. The lowest sampled MemAvailable was 58.29 GiB. This short window
covers early repaired helpers and cannot represent the later expensive checks.

After the four-worker primary run ended naturally, run
`20261202T015532-4f7627fea615` reserved six automatic workers on guest CPUs
0–3 and 6–7. Main/initializer Lean work retains CPU 4 and control-flow Lean
work CPU 5. An independent `/proc` inspection at 01:59 UTC confirmed that every
observed thread of GNATprove, Why3, GPRbuild, gnat2why and the solvers used the
six-CPU mask, and the active Main Lean/Lake threads used CPU 4. Detection reports
eight CPUs. This is a point observation, not continuous peak telemetry.

`focused-resource-samples.jsonl.gz` retains 1,477 agent-collected observations
at approximately five-second intervals from 01:01:34 to 03:09:25 UTC, with
the producer `sample-focused-resources.py.gz`. The minimum sampled
MemAvailable was 48.756 GiB; at most six CVC5/Z3/Alt-Ergo process IDs were
observed simultaneously. The sampled solver process affinity masks were 0–3
and 0–3,6–7. These process samples are not continuous all-thread measurements
or a proven peak. The observer exited after the native queue completed.
`native-repair-coverage-20261202.json.gz` is the agent-produced mapping of
helper selections, original reports, hashes, counts and terminal outcomes.

At `--memlimit=4000`, eight solver slots permit 31.25 GiB of solver address
space; four slots permit 15.625 GiB and six slots 23.4375 GiB. These are caps,
not reservations or predictions of use. GNATprove's frontend, Why3, concurrent
Lean jobs and the OS need their own headroom. A higher cap is plausible on this
host and remains available for a residual memory-limited complete helper after
the fact repairs. All eighteen original sites and the affected caller checks
passed without such a residual, so no larger-budget comparison was needed.
The existing shared worker budget and affinity remain in force;
no new scheduler is proposed.

### Partial complete-run observation — 08:20 UTC

The continuing full run `20261202T034213-27109db2e7a1` has three individual
Z3 out-of-memory results in the emitted `silver_library_reports.spark`:
two split goals at `silver_library_reports.adb:4384:22` and one at
`:4409:22`. Alt-Ergo proved each of those same goals; both enclosing assertions
have severity `info` and message `assertion proved`. CVC5 records a signaled
failure on those attempts, which this observation does not classify as a
memory failure. These are discharged checks, not three unresolved obligations
or evidence of whole-host memory exhaustion.

The [agent extraction](complete-native-partial/observation.json.gz) records
the exact split indices, per-prover results, source/report identities and
observation time. The adjacent compressed report preserves the bytes observed
while the full audit was still active. It is partial-run evidence, not a
completed native checkpoint. Earlier observations of no failure markers referred
to buffered managed stdout; they did not inspect every raw solver subattempt.
The productive run continues at its original policy. No memory-budget change
or comparison is claimed.

The parent artifact manifest records the uncompressed hashes and producer paths
for both compressed JSON files. Selected original managed logs/reports are retained in the parent `runs/`
directory; the complete local records remain in `.git/silver-runs/linux-x86_64/78cde64c3e47f2cb/runs/<run-id>/`.

### Later Lean source-process kill — December 2, 21:50 UTC

The frozen source batch `20261202T174031-61e5399f074e` reported
`PredicateNativeShapeCandidate` killed with exit code 137 after 3,491 seconds.
The [host observation](lean-source-oom-observation-2150.json) records one
OOM kill in both `/proc/vmstat` and the container's memory events, plus a
66,983,751,680-byte memory peak (about 62.4 GiB). Kernel logs were inaccessible,
so the victim and event timestamp cannot be independently identified here.
The combination strongly suggests total-memory pressure; it is not evidence
of GNATprove's 1,000 MiB per-solver cap. Current memory was well below that
peak when observed. The surviving checks and completed objects are preserved.

Before repeating this dense source candidate, check for a successful donor
with matching source and dependency inputs. If a rebuild is necessary, run
it with enough memory headroom and reduced concurrent dense Lean work, then
perform the fresh required audit. Do not infer that eight reserved CPU workers
also bounds their combined memory, or raise native solver limits to address
this separate Lean event. The complete batch already has other diagnosed
source-assembly failures and remains unsuccessful.
