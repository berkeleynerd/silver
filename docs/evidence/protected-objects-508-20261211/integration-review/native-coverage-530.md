# Linux native coverage review for PR #513

Two independent reviews of [the December 13 candidate](https://github.com/berkeleynerd/silver/tree/b3d18d380a)
found that four new private procedures still needed separate verification.
[Finding #530](https://github.com/berkeleynerd/silver/issues/530) corrects
the earlier [entry assessment](native-eligibility-513.md). This affects the
evidence for the compiler's report reader. Neither review identified an
incorrect application result.

## Original full run

Linux x86-64 run `20261213T032836-14d24d2ab52e` used three workers,
retained sessions and the 1,000 MiB level 2 default on `245c444ac1`.
It finished at 15:43:42 UTC after 44,095.741 managed seconds. The
managed command and shell wrapper both exited 1 before a successful
audit. The archived 82 SPARK unit reports, text summary and SARIF file
match the 84 files retained by the runner. All 30,129 entries agree
across SPARK and SARIF by rule, location, message and multiplicity.
The 23,307 obligations also agree by owner.

| Check | Discharged | Unproved |
| --- | ---: | ---: |
| Flow | 2,320 | 0 |
| Proof | 20,986 | 1 |

There were no skipped, justified or suppressed obligations. The other
6,822 entries comprise 6,276 vendor validity messages, 420 proof
limitations, 43 reassociation and seven array-initialization advisories,
and 76 informational messages. There were 11 explicit memory failures
and ten timeouts among individual attempts, including a counterexample
attempt. Only one obligation remained open.

The failed postcondition at `silver_output_profile.adb:4344:27` produced
the diagnostic at 4345:19. It requires the result of `Read_Declarations`
to equal `Declarations_At` on the initial state. CVC5 and Z3 exhausted
memory and Alt-Ergo timed out on the same goal. The [complete focused
selection](compiler-budget-513.md) at 4,000 MiB passed all 16 checks
and 194 Why3 subgoals. The review matched the owner, rules and check
coordinates to the original report. The parser and contract were
unchanged. This leaves the original full result recorded as failed.

The 2,694 inputs and 12 tools of the later build
`20261213T154612-d2148a0d84c0` match the subsequent full run
`20261213T154834-e00aeb9308d3` at `b3d18d380a`. The only change from
the earlier full input set was the compiler policy in
`scripts/check_evidence.py`. The new command forces analysis with
eight workers and a 4,000 MiB limit. It uses the normal warm workspace
and predates the helper repair.

## Caller and standalone coverage

The original full report matches the reported sites of all 68 prior
focused selections. That comparison missed a limitation of the 28-entity
protected reader unit. The whole-unit checks in
`20261211T070818-024c8cb3a475`, `20261212T223206-35e35dd8227a` and
`20261213T010019-4806ad2c0a3d` each carry four explicit notices of
analysis only in the context of calls. The checks belong to the callers.
An entity listed as fully in SPARK can still have this limitation.
Zero proof rows alone would be inconclusive.

| Procedure and declaration line | What the caller evidence covered | Domain to check separately |
| --- | --- | --- |
| `Reset` at 40 | Calls in `Read_Unit` and `Model_Byte` | Any word, including empty and overlong states |
| `Append` at 46 | Range and index pairs at 51–52 under the same two callers | Any word and character, including a full 4,112-byte buffer |
| `End_Line` at 347 | Only a call from `Read_Unit` when `State.Good` holds | Every parser state, including failed and empty rows |
| `Scope_Event.Advance` at 520 | Four range checks at 522 under `Scope_Event` | Every field number from 0 through 10, including saturation |

The other contextual notices concerned helpers that predate #417.
The [SPARK guide](../../../../references/spark/16.1/docs/ug/en/source/how_to_write_subprogram_contracts.rst#L886-L968)
explains how an explicit global contract separates both flow and proof.
[Repair 67d3e2f2d5](https://github.com/berkeleynerd/silver/commit/67d3e2f2d5)
declares `Global => null` on all four procedures. They operate only on
their formals. No precondition, executable statement or input bound
changed. The [ALI renderer](../../../../proof/Silver/ProtectedAli.lean)
and [Why3 renderer](../../../../proof/Silver/ProtectedWhySource.lean)
contain the identical four header edits. The
[body equality](../../../../proof/Silver/ProtectedAssessmentSource.lean)
still compares their composition with the actual reader source.

The new unit selection must show separate analysis, the appropriate
owners of the increment and index checks, and successful checks of
the callers. Complete native, Lean, regression and independent delivery
evidence must cover the repaired source before support is declared.

## Review scope

The launcher selected GPT-6.3 Astra Max for the terminal evidence review
(15:45:14–15:51:42 UTC) and the independent domain review (observed
15:52:02–15:54:22 UTC or longer) on December 13, 2026. The reviewers
inspected the recorded Linux results and source. Neither ran additional
proofs. Exact runtime model and effort, tokens and costs were unavailable.
