# Static worker computation on Linux x86-64

[Capability](../../../scalar-workers.md) · [Original sample](../../../../samples/scalar_worker/) ·
[Assurance](../../../assurance.md#scalar-worker-computation) ·
[Trusted boundary](../../../trusted-boundary.md#scalar-worker-boundary)

The [implementation](https://github.com/berkeleynerd/silver/tree/225b10334be832597c8603ca6a8d547a2bd0c88c)
adds a static worker that receives one Integer through a protected
entry, computes in an ordinary function and publishes under a fresh
lock. In the sample, the worker can receive 101, then claim the key
for player 1 even if 102 has since arrived. Its local copy survives
the new offer. The new pending code remains available to the next
iteration. Claim sees the current owner under the lock.

The feeder and computing worker are the only application tasks.
The three original units use 1,802 bytes and zero charged arithmetic
or concatenation operators. The existing 4,096-byte and 63-operator
limits remain in force. The example has no session I/O or clock.
Waiting can be indefinite. The proof covers finite histories, including
queueing, immediate service, private computation and publication.
It gives no scheduling or eventual service guarantee.

## Delivery scope

| Issue | Evidence |
| --- | --- |
| [#616](https://github.com/berkeleynerd/silver/issues/616) | [Runtime](../../../scalar-worker-runtime.md), [report capacity](../capacity.md) and [both linked programs](product.md) under the same configuration and storage assumptions. |
| [#617](https://github.com/berkeleynerd/silver/issues/617) | [Reader](../../../../src/silver_static_tasks.adb) and [source delivery](../../../../proof/Silver/ScalarWorkerSourceDelivery.lean) bind the role, original call sites and operands in both orders. |
| [#618](https://github.com/berkeleynerd/silver/issues/618) | [Execution](../../../../proof/Silver/ScalarWorkerExecution.lean) and [example](../../../../proof/Silver/ScalarWorkerExample.lean) separate the result owned by the waiting caller from the task executing service. |
| [#619](https://github.com/berkeleynerd/silver/issues/619) | The [driver](../../../../proof/Silver/ScalarWorkerDriver.lean) and [delivery proof](../../../../proof/Silver/ScalarWorkerDelivery.lean) connect source selection, both original ALI phases, report ownership and automatic discharge. |
| [#620](https://github.com/berkeleynerd/silver/issues/620) | [Focused checks](focused.md), complete audits, [regression](regression.md), [findings](findings.md), [review and execution costs](effort.md). |
| [#640](https://github.com/berkeleynerd/silver/issues/640) | [Rosetta](../../../../rosetta/assessment-scalar-workers-20261219.md) records the precise scalar-worker construct. No complete task mapping was added. |

Each program order passed 23 flow checks and 52 proof checks, with
174 proved Why3 goal nodes. Both processes remained silent with three
threads at one second. The observer then stopped each with SIGTERM.
The internal example follows from the model. The observation checks
startup and silence. The existing runtime, tool, original workspace
and decoded producer premises apply. [#542](https://github.com/berkeleynerd/silver/issues/542)
tracks the separate physical witness and uniqueness questions.

## Lean and original source

At `225b10334b`, the [combined focused check](lean-focused-verified.json)
covered 2,893 modules including 115 changed modules and audited
283,561 declarations. The [complete project run](lean-complete-verified.json)
`20261219T070511-46b03ee294f9` included the two remaining roots.
It covered all **3,126** tracked modules and audited **302,373**
declarations. Only `propext`, `Classical.choice` and `Quot.sound`
were used as foundations. An independent import traversal from
`Silver.Audit` and the module list from the live environment agreed.

Both runs used Lean 4.34.1, three Lake workers, three threads per
process, a 24,576 MiB per-process threshold and CPUs 3, 5 and 7.
The build reused checked objects. The module and axiom audits ran
afresh. The [input comparison](input-comparison.json) includes 3,242
source and configuration inputs and 3,128 proof workspace inputs.
The detailed receipts bind 18,748 compiled artifacts. No separate
kernel replay, macOS run or hosted CI result is claimed.

## Native compiler

The [complete proof](native-full-inventory.json)
`20261219T053055-339780a7c130` proved **24,342 checks** across
85 units and 1,602 entities. All 2,535 flow and 21,807 proof checks
passed. The 87 reports matched the retained copies. The independent
comparison accounted for 31,188 SARIF results, including related
locations, and reconciled all nine focused selections by owner and site.
The audit counted 18 imported and 62 vendor specification entities,
435 limitation notes, 6,279 trusted mathematics notes, seven array
initialization advisories and 45 operator reassociation advisories.

All 69,061 solver groups had a valid answer. Individual attempts
included 14 Alt-Ergo timeouts, three Z3 timeouts and one Z3 memory
exhaustion on the assertion at `silver_output_profile.adb:6527:32`.
CVC5 and Alt-Ergo both proved that assertion. No timeout or memory
exhaustion was counted as a proof. The full command used level 2,
60 seconds and 4,000 MiB per prover on five workers pinned to CPUs
0, 1, 2, 4 and 6. The run took 43,015 seconds, including 42,995 in
the native tool and 8.6 in the audit.

The forced full run started with a [private copy](cache-seed.json)
of 562,890 solver entries and [704 Why3 session pairs](session-seed.json)
from the previous full compiler run. Tool, policy and lock hashes were
checked. No reports or work orders were copied. The [comparison](session-comparison.json)
verified 1,212 fresh work orders, 704 rewritten session pairs and
13 new pairs. All 55,461 goal nodes, including subdivisions, were proved.
These counts do not measure solver cache hits.

Compiler build `20261219T014302-9d45cb16eed3` and the full proof
matched on 2,770 inputs and twelve tools. The [comparison](input-comparison.json)
checked all 159 inputs shared with Lean, 168 shared with the final
test run and 3,518 tracked inputs overall. The [later integration](https://github.com/berkeleynerd/silver/commit/2ca0d623d427d3810752106b16f3718c2b649df4)
included [upstream changes](upstream-645.json) to research and
guidance. They did not change the measured inputs. The optional
factory pilot covers separate sequential examples.

## Independent closing review

The [closing review](closing-review.md) found no remaining blocker in
the [delivery candidate](https://github.com/berkeleynerd/silver/commit/d30b350b7370043dd7b84703a8b19e778e2ea5da)
against [main at review](https://github.com/berkeleynerd/silver/commit/413c67120b9a02e756dd60e577aadb5f03241403).
The reviewer checked the original source, caller and report obligations,
managed journals, five regression selections and both sample orders.
The [findings record](findings.md) links each material repair to its issue
and evidence. The reviewer also checked the wording correction in the
[Rosetta assessment](../../../../rosetta/assessment-scalar-workers-20261219.md).
The final documentation preserves all 3,518 measured inputs.

## Regression and the next measurement

The [regression inventory](regression-verified.json) covers 1,136
distinct methods. The [applicability review](review-regression-shape.md)
and [run comparison](regression.md) distinguish earlier passes from
the final checks. Both orders of the original worker sample remain
subject to the same application proof and report requirements.

The [next proposed measurement](../../../../roadmap.md#verification-research-for-the-multiplayer-game)
would compare a fixed transcript with an interactive local command
loop. The [earlier probes](../../composition-601-20261218/README.md)
used library rules without an interactive Main. They provide no size
or proof-cost measurement for repeated bounded input and replies.
The owner retains the next research and merge decisions.
