# Complete Linux compiler proof for PR #513

**All 23,304 obligations passed on the repaired inputs.** The
[managed record](native-full-531.json) covers Linux x86-64 run
`20261213T223647-e51b206cfa2b` at
[006bd7af11](https://github.com/berkeleynerd/silver/tree/006bd7af11).
It began on December 13, 2026 at 22:36:57 UTC and finished on December 14
at 06:16:59 UTC. It took 27,601.789 managed seconds with eight workers
on CPUs 0–7 and a 65,536 KiB soft stack for the managed command.
GNATprove, the evidence audit and the shell wrapper succeeded.

## Inputs and proof mode

The build, [protected reader selection](reader-530.json) and full proof
agree on all 2,724 captured inputs and 12 tool identities. All 156 tracked
native inputs match the delivery candidate. Three generated units identify
the installation, library source and image configuration in the validator.
Their bytes match the previous validator after substituting the checkout
root. The lead compared the actual files and tool binaries with the
recorded hashes. All 84 archived report files matched the live reports
and the completed manifest. This check is local evidence under the
[documented trust assumptions](../../../trusted-boundary.md).

The ordinary `--full` path began with **no existing sessions or cache
entries**. The runner used the policy digest beginning `68de4363` and the
Alire lock digest beginning `ea6aba21`. The two previous attempts used
the lock-only directory and remain failed. The new path isolates those
[earlier replies](cache-budget-531.md). This was a fresh start in the normal
workspace, without the separate `--cold` mode or any copying of old results.

The actual all-units command requested level 2, warnings and checks as
errors, CVC5, Z3 and Alt-Ergo, a timeout option of 60 and 4,000 MiB per
solver. Linux process samples showed the 4,194,304,000-byte address space
limit on all three solvers and the expected affinity on the sampled
threads. The timeout option does not bound the observed elapsed duration
of every attempt. The [declaration proof](declaration-531.json) took
203.054 seconds in Alt-Ergo. All 194 of its split goals passed, including
the original unresolved equality. The parser and its contracts are
unchanged.

## Complete report comparison

The [obligation inventory](native-obligations-531.json) and
[diagnostic inventory](native-diagnostics-531.json) reconcile all 30,122
entries with SARIF across 82 units and 1,510 entities. All 2,324 flow
checks and 20,980 proof checks passed without skipped, justified or
suppressed obligations. The remaining 6,818 entries include 6,276 trusted
math messages, 420 proof limitation notes, 43 operator reassociation
advisories, seven array initialization advisories and 72 informational
messages. There was no new diagnostic class. The separate dispositions
of 18 imported entities and 62 vendor specification entities remain in the
managed audit.

All 1,148 Why3 session files had proved marks. Each of the 66,376
nonempty groups of solver attempts had a valid result. Alt-Ergo recorded
29 timeouts, Z3 five and CVC5 one. Z3 recorded two out-of-memory
responses on `Read_Chain_Into` and `Read_Relation_Into`. Both CVC5 and
Alt-Ergo discharged each of those goals. Signaled or interrupted attempts
are recorded separately. They do not by themselves establish a memory
failure.

All 68 focused selections match within their actual scope. The
[original index](focused-native-513.json) contributes 60 output-profile
selections, five other whole units and two overlapping report selections.
The [new reader selection](focused-repair-531.md) replaces the earlier
caller-only result. The earlier successful results retain their original
settings. The full proof independently uses the new policy on every unit.
For the output profile body, 2,568 physical or check coordinates were unchanged
and 435 moved on byte-identical source lines. All 22 specification
coordinates were unchanged. The separate 4,000 MiB
declaration focus matched all 16 checks. The driver checks at
`silver.adb` lines 546, 549, 551 and 624 passed.

The protected reader matches the replacement focus for all 28 entities,
60 flow checks, 179 proof checks, 11 diagnostics, 42 claims and their
premises. Four standalone global dependency checks and three standalone
runtime checks replaced ten earlier call-context rows. This accounts for
the change from 23,307 to 23,304 total checks. The
[independent review](independent-530.md) covers the full input domains
and the Lean correspondence of the changed headers.
