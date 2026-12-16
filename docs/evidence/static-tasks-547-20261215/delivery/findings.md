# Review dispositions for static tasks

The table records the original finding and the repair in [PR #553](https://github.com/berkeleynerd/silver/pull/553).
Each row is confirmed and fixed in the proposed delivery. Severity applies
to the earlier revision. A blocker prevented qualification of that revision.
A mutation that the audit missed does not imply a real producer emitted it.

The [first proof review](independent-proof-review.md) inspected working
files over `8bf53b26d9`, including the native files identified in that report.
The [follow-up at 647cfc3719](followup-proof.md) still found gaps. The
[ALI follow-up](ali-review6544.md) accepted the reader and path argument.
The [policy review](policy-review6544.md) required further work, which
the [follow-up at c5e100a9cd](policy-followup-c5e1.md) accepted. The
[independent delivery review](delivery-review-a17f.md) evaluated the combined
implementation at `a17fcdb8bf`, including the repairs to the independent
audit. These historical reports describe the inputs available to each reviewer.

| Issue | Review | Severity | Finding and disposition |
| --- | --- | --- | --- |
| [#555](https://github.com/berkeleynerd/silver/issues/555) | [A2 · `6e7b4512df`](../admission-review.md) | Medium | The intermediate body reader can return a worker with cursor zero after a missing semicolon. A single lookup did not imply acceptance of the task suffix. The traversal in `622a77c144` and inspection in `647cfc3719` require the remaining bodies, footer and trailing trivia. A failed cursor cannot complete the package. |
| [#556](https://github.com/berkeleynerd/silver/issues/556) | [P2 · `8bf53b26d9`](independent-proof-review.md) | Blocker | The review of the working copy over this commit found that the physical comparison required a successful finite parse. The finite reader declines a task suffix. In `647cfc3719`, the proof follows the reached declaration frame through protected completion, rejection and task selection after the finite analysis. The worker interpretation is still a parameter as recorded under #542. |
| [#557](https://github.com/berkeleynerd/silver/issues/557) | [P3 · `8bf53b26d9`](independent-proof-review.md) | Blocker | In the working copy over this commit, the observation could be supplied independently of the proof that produced the work. The delivery theorem in `647cfc3719` uses the observation issued for the same invocation, generated work, proof count, libraries and paths. Driver integration ends at `a17fcdb8bf` with a publication request. |
| [#558](https://github.com/berkeleynerd/silver/issues/558) | [F1 · `647cfc3719`](followup-proof.md) | Blocker | The initial review found invisible short dependency and premature graph rows. Although the concrete cases were corrected, the follow-up found a direct graph read in place of the native parser. Changes through `77cdd81290` derive coverage from the bounded byte loop, section transitions, paired files and final census. The controls in `e61be07abe` reject a bare D and premature GG. The independent ALI review accepted the producer-domain argument at `6544d3b1f6`. |
| [#559](https://github.com/berkeleynerd/silver/issues/559) | [F3 · `647cfc3719`](followup-proof.md) | Blocker | The initial projection assumed inventory validity and width bounds. The follow-up identified missing directory and package stem checks. The bounds in `449a0cc740` and `647cfc3719` follow from accepted spans and ordinals. The assessment in `eb8d0fc804` checks the directory, four paths and package stem. Successful reads and suitable installation paths remain external. |
| [#560](https://github.com/berkeleynerd/silver/issues/560) | [P4 · `6544d3b1f6`](policy-review6544.md) | Blocker | The report correspondence relied on supplied claim and reference decisions. The first repair still copied shared policy branches without interpreting the decisions. The claim table and scans through `c5e100a9cd` bind both warning orders, owners, fresh claims, exact references and targets. An advisory can remove the action’s own Effects claim. Its callers still need their dependencies. The independent policy follow-up accepted the repair. |
| [#561](https://github.com/berkeleynerd/silver/issues/561) | [S1 · `77cdd81290`](pin-inventory.md) | Medium | Two handwritten whole-unit token lists for the specification and body predated the task suffix. Unchanged partial pins alone could not account for the new reader. Commit `6544d3b1f6` updates the reviewed lists alongside the semantic inspection and traversal arguments. The complete Lean audit includes the source reconstructions and the null Main proof. |
| [#562](https://github.com/berkeleynerd/silver/issues/562) | [N1 · `f056676e4f`](native-report-review.md) | Medium | A legal operation named Check was rejected when its Why short name was escaped. Commit `3f20f89f56` follows the pinned producer’s keyword mapping and keeps the qualified module comparison. The original failure was reproduced and the repaired CLI case passed. |
| [#563](https://github.com/berkeleynerd/silver/issues/563) | [N2 · `f056676e4f`](native-report-review.md) | Medium | A legal line break can place the expression start and arithmetic check on different lines. Commit `3f20f89f56` permits an earlier start in the same action while retaining the exact report site and worker location. The multiline producer case passed. |
| [#564](https://github.com/berkeleynerd/silver/issues/564) | [N3 · `f056676e4f`](native-report-review.md) | Blocker | The independent Why audit could accept an assumption as the ceiling check, or a Boolean as an integer payload. These were mutation cases. Commit `3f20f89f56` checks the exact integer kind for EW_Check and requires the literal payload to be an integer. The focused mutation tests reject both substitutions. |
| [#565](https://github.com/berkeleynerd/silver/issues/565) | [N4 · `f056676e4f`](native-report-review.md) | Medium | The independent audit missed truncated dependencies, unit records and ordering restrictions enforced by the native reader. Commits `3f20f89f56` and `e61be07abe` enforce row shape, release bounds, header order and call before lock, retaining the cross-unit specification checksum comparison. Both consumers passed the negative controls. |
| [#566](https://github.com/berkeleynerd/silver/issues/566) | [N5 · `f056676e4f`](native-report-review.md) | Medium | The application source bound still permits nested Why work orders beyond the standard decoder’s recursion depth on supported interpreters. Commit `3f20f89f56` uses iterative container handling. A 2,500-level synthetic control and the actual 550-operation source passed. The longer test allowance applies only to the deep producer example. |
| [#567](https://github.com/berkeleynerd/silver/issues/567) | [T1 · `647cfc3719`](regression-inventory.md) | Medium | Fixture checks alone did not exercise the driver response to mixed task packages, damaged worker evidence or an aliased long package name. The observer also used the physical name as the logical one. Commits `3f20f89f56` and `2d14b1c31d` recover the logical identity and add the three driver controls. Run `20261215T033600-f7c0b86396f7` passed. The additional null and advisory CLI probes passed in `20261215T061731-80b77d1d0331`. |
| [#568](https://github.com/berkeleynerd/silver/issues/568) | [D1 · `a17fcdb8bf`](delivery-review-a17f.md) | Low | The admission review called out ordering within initialization. The native review distinguished driver checks from the independent audit. The closing review requested explicit reasons and links for omitted task forms. Changes in `8f29cf8720`, `3f20f89f56` and `1bf395a86b` clarify independent defaults, witness ownership, raw and normalized checks. The capability record explains the scope and links #419 through #422. |

The [admission review](../admission-review.md) and [native report review](native-report-review.md)
also inform the documentation corrections in #568. The [test inventory](regression-inventory.md)
prompted the three CLI checks in #567 and the full Rosetta render comparison.
The catalogue assertion failure was an outdated expectation in the test.
Commit `301a5752ac` separated the exact task context and the affected test
passed in `20261215T024955-7bf090bba745`.

[Scope and deliberate limitations](../../../static-tasks.md#why-the-form-is-bounded) ·
[Linux qualification](README.md)
