# An optional software factory for Silver

[Owner decision](../session-memory.md#2026-12-19--separate-the-software-factory-from-silver) ·
[Research responsibilities](https://github.com/berkeleynerd/silver/issues/622) ·
[Pickup experiment](../evidence/factory-pickup-644/README.md)

Silver should remain usable offline with its installed toolchain and
ordinary Ada/SPARK source. The factory is an optional client. Its job is
to help people specify an application, let agents implement and check it,
and show what evidence supports delivery. A developer can remove the
factory and still obtain the same mandatory Silver checks.

## Who decides what passed?

| Responsibility | Authority | Example |
| --- | --- | --- |
| Language and libraries | The [Oracle](../../oracle.md), [language rules](../../language.md) and catalogue define membership, meaning and mandatory guarantees. | Can a worker call the function? |
| Verification toolchain | Bind actual inputs to obligations and check their discharge. Identify precisely which units, domains and assumptions a result covers. | Did the original function pass required flow and runtime safety checks? |
| Factory harness | Keep the owner's requirement and its history, coordinate work, run tools, compare evidence and explain gaps. | Did we ever try giving an unowned key to player 2? |

The owner decides the intended behavior. An agent can propose changing
a requirement or finding a better proof. Review a proposed change against
the previous decision, including imported definitions and assumptions.
Keep old results attached to the old inputs. An agent editing code or
searching for proofs cannot silently weaken the question it must answer.

For a future functional proof, the verifier would construct the claim
from the selected original source, independently reviewed requirement and
declared scope. A proof search can run in the harness. The checker must
determine whether the proof establishes that exact claim. If a report
reader could turn missing obligations into a successful verdict, its
correctness would also need to be trusted. Keep evidence independently
checkable and the factory's presentation replaceable.

## What to borrow

| Project | Useful idea | How to try it here |
| --- | --- | --- |
| [Chopin](https://githubnext.com/projects/chopin/) | Preserve who decided what as a plan changes. | Link each requirement to its decision and show changes beside it. Keep [existing records](../planning.md#where-each-fact-lives) authoritative. |
| [Spec Kit](https://github.com/github/spec-kit/blob/ef49c03881f773da55019f50bc41156a6334ec43/templates/commands/analyze.md) | Check for inconsistencies between requirements, plans and tasks. | Give each clause a stable name. Flag missing examples, uncovered requirements and work without an identified purpose. |
| [PDD Kit](https://githubnext.com/projects/pdd-kit/) | Ask the missing converse, test a deliberate mistake per clause and show where proof stops. | Require a successful claim by each eligible player. Keep separate records of proof, empirical checks and assumptions. Keep integration and source correspondence checks. |
| [Anneal](anneal.md) | Separate the reviewed specification from proof generation and compare the scope of results. | Derive claims in the toolchain. Show changed evidence and unresolved claims in the harness. |

These are design references. The pickup pilot uses existing Silver tools
and Python's standard library. It imports no new verifier or service.

## Research sequence

1. **Exercise the boundary.** [#644](https://github.com/berkeleynerd/silver/issues/644)
   ties a fixed decision to three clauses, six Silver applications,
   native report audits and a readable or JSON receipt. All four faulty
   applications passed the automatic checks. Each failed a behavioral
   example. The [worked comparison](../evidence/factory-pickup-644/README.md)
   shows how to reproduce the result and where trust remains.
2. **Next factory study, if selected.** Under
   [#641](https://github.com/berkeleynerd/silver/issues/641), change only
   the eligibility definition while leaving the caller untouched.
   Compare a genuine rule change, a silent weakening and an irrelevant
   edit. Under [#642](https://github.com/berkeleynerd/silver/issues/642),
   show the affected requirements, checks and assumptions side by side.
   Measure review effort and false alarms. A harmless change can alter
   a digest. The reviewer still judges its meaning.
3. **Investigate stronger evidence.** Use
   [#631](https://github.com/berkeleynerd/silver/issues/631) to state the
   exact game behavior and [#632](https://github.com/berkeleynerd/silver/issues/632)
   to check for lost obligations. Under
   [#638](https://github.com/berkeleynerd/silver/issues/638), first assess
   Oracle compatibility and isolation from mandatory checks. Optional
   Gold could cover selected properties. Platinum would require coverage
   of all stated behavior within the declared scope. A project could
   require that evidence for delivery while Silver membership stays fixed.
4. **Decide whether to extract the harness.** Try a second workload and
   a second toolchain under the [shared cost comparison](rattle.md).
   Consider a standalone repository once the shared interface is useful
   across both. Compare elapsed time and total cost per independently
   accepted application, including retries and review.

Only the bounded pilot was selected here. The
[playable MUD path](../../roadmap.md#playable-multiplayer-mud) can proceed
independently. There is no new merge gate or change to language support.
