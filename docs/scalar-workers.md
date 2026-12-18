# Scalar worker computation

[Milestone 31](https://github.com/berkeleynerd/silver/milestone/31) ·
[Delivery #615](https://github.com/berkeleynerd/silver/issues/615) ·
[Owner decision](session-memory.md#2026-12-18--implement-scalar-worker-computation)

## Delivery plan

The [worker assessment](jorvik-reassessment.md#smallest-useful-language-proposal)
identified a missing step between the periodic mailbox and a command
processor for [two-user chat and a multiplayer game](../roadmap.md#playable-multiplayer-mud).
Deliver a static worker that receives an Integer, computes privately and
publishes under a fresh protected action. The [original Linux experiment](evidence/worker-computation-422-20261218/README.md)
uses a player code and a protected key owner. Its program illustrates the
intended language form. Support remains pending through validation.

Keep the existing configuration, Sequential elaboration, aggregate
4,096 bytes and 63 charged operators, original specification, body and
null Main. Use one protected object with three call-free operations in
order. A parameterless procedure offers data. A Boolean-barrier entry
writes one out Integer. A procedure takes one input Integer to apply
a result to the current state. Use a single ordinary package function
from Integer to Integer with checked locals, assignments, tests and
return, safe on the full domain and independent of shared state.
Use two static tasks in either order, completed in declaration order.
One loops on the first procedure. The other declares two private
Integers and loops on entry, assignment from the function and
publication. Names and computed values come from the original units.

The protected operations must be safe on every declared cell and
formal domain. Preserve the caller's pending result through queued and
immediate service. Copy-back occurs outside the protected action.
The worker can resume before unlock, and a new offer may intervene
before publication. Test the case where 101 has been taken, 102 arrives
and publishing the decoded 1 must preserve 102. Check activation in both
orders and all finite prefixes. Waiting may be indefinite.

The [work order](../roadmap.md#near-term-feature-queue) separates runtime
qualification, admission, execution safety, proof evidence and delivery.
Check each changed native helper and affected caller with managed focused
proof, and check Lean source, safety and discharge targets over full
domains. Compare source spans, both ALI phases, Why calls, flow, claims,
native reports and SARIF. Reject omissions, swaps and stale evidence.
Cover variable names, guarded arithmetic, hiding, narrowed actuals and
read-before-write. Check actual linked tasks, stack, queue and report
limits. Keep previous finite, static and periodic applications working.

At one stable checkpoint, require matching original proof, compilation and
runtime inputs, complete native Bronze and Silver and Lean audits, affected
regressions, sample proof, build and bounded observation in both orders,
and independent review. Reuse only matching evidence. Source, runtime,
reader, policy or tool changes require checking applicability again.
[The verification study](research/compositional-verification.md)
supports fresh whole-application checking. Update the specification,
catalogue, assurance, trusted boundary, samples and Rosetta records
together. Record elapsed time and attempts at handoff.

Reassess [Active object](../rosetta/a/active-object/task.wiki),
[Events](../rosetta/e/events/task.wiki) and
[Chat server](../rosetta/c/chat-server/task.wiki). A silent Integer cycle
does not by itself implement timed integration, a manual-reset interface
or Telnet. Keep interactive I/O, arbitrary worker control flow, retained
private state across iterations, general procedure calls, extra entry
callers and timed combinations separate. They introduce additional
effects, loop invariants, scheduling or lifetime obligations.
