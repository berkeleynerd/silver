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
CVC5/Z3/Alt-Ergo and a 60-second timeout. Level 2 supplies the otherwise
implicit 1,000 MB solver limit. Its source SHA-256 was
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

These clear six original sites: 2509, 2556, 4868, 4874, 4925 and 4945.
The expression-state postcondition previously exhausted Z3's memory; the
operand-count range check timed out in all three solvers. Both now pass without
raising either limit. Package completion and expression/condition loop-model obligations remain
in progress. These successes do not turn the
failed containing-unit run into a passing result or establish complete native
assurance.

## Current resource observations

The host reports eight CPUs and about 62 GiB of RAM. The pinned GNATprove
[scheduler source](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/gnatprove/gnatprove.adb#L940)
passes the native worker allocation to `why3server -j`. The live server has
`-j 4`; the three configured prover kinds share those slots. The pinned
[configuration](https://github.com/AdaCore/spark2014/blob/42554fc241fcd1fdf08d3a2feccb3f86912acbc0/src/gnatprove/configuration.adb#L2389)
supplies the 1,000 MB level-2 default, while Silver overrides its timeout to 60 s.

`live-samples.json.gz` contains 61 agent-collected `/proc` samples at two-second
intervals, 01:00:38–01:02:38 UTC. These are observations, not runner-produced
peak measurements. They saw at most four simultaneous solver processes; every
observed native thread was confined to CPUs 0–3, and the two observed Lean lanes
to CPU 4 or 5. The lowest sampled MemAvailable was 58.29 GiB. This short window
covers early repaired helpers and cannot represent the later expensive checks.

At 4,000 MB per solver, eight solver slots permit roughly 32 GB of solver memory;
the current four-slot native allocation permits roughly 16 GB. These are caps,
not reservations or predictions of use. GNATprove's frontend, Why3, concurrent
Lean jobs and the OS need their own headroom. A higher cap is plausible on this
host and will be evaluated on any residual memory-limited complete helper after
the fact repairs. The existing shared worker budget and affinity remain in force;
no new scheduler is proposed.

The parent artifact manifest records the uncompressed hashes and producer paths
for both compressed JSON files. Selected original managed logs/reports are retained in the parent `runs/`
directory; the complete local records remain in `.git/silver-runs/linux-x86_64/78cde64c3e47f2cb/runs/<run-id>/`.
