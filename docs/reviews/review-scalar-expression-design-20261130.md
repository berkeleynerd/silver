# Scalar expression design review and response — 2026-11-30

The owner authorized Claude Fable 5.2 Max to review proof designs for
[#444](https://github.com/berkeleynerd/silver/issues/444). The
[verbatim report](../evidence/scalar-expression-calls-444-20261130/external-design-review/report.md)
reviews source snapshot `9cfb5a9553` and the retained proposed interfaces for
#462–#464. It is a design review, not a review of the completed implementation.
The [execution record](../evidence/scalar-expression-calls-444-20261130/external-design-review/execution.json)
confirms the selected/applied and observed `claude-fable-5-2` model and Max effort,
1,656.14 seconds, and read-only tools: 55 Read, nine Glob and 22 Grep calls.
The review ran directly through Claude CLI, without Worca or subagents. Its
one-CPU local process and threads shared the host's eight-CPU managed allocation.

The reviewer supports the common typed reader, occurrence-key interpretation
closed by a real evaluator, and concrete-snapshot/abstract-interval invariant.
It finds one structural dispatch defect and several interfaces to settle before
implementation. The lead agrees with that assessment. Inspection confirms
payload reads before head rejection in `Indexed_At` and `Boolean_Array_After`,
repeated Boolean-array reading and unconditional scalar attempts in relations.
Once those paths admit nested typed calls, repeated deep parsing can multiply.
This must be repaired before enabling the new call paths.

## Required design repairs

Three concrete design findings are tracked as subissues of #462 in milestone 29:

| Review ID | Tracking | Required outcome |
| --- | --- | --- |
| N1 | [#467](https://github.com/berkeleynerd/silver/issues/467) | Resolve and classify before descending; consume a committed payload once; prove predictive completeness and agreement on existing call-free inputs. |
| L1, with L2 | [#468](https://github.com/berkeleynerd/silver/issues/468) | Use checked call evaluation, prove flow-indexed success/containment and close it over real source-derived callable environments. |
| L3 | [#469](https://github.com/berkeleynerd/silver/issues/469) | Retire the old whole-RHS call assignment route with meaning-preservation and unique-reading proofs. |

These have repository severity **medium**: concrete design defects that must be
fixed before capability completion. The review's phrase “design blocker” bars
the proposed dispatch from being enabled; it does not allege that current main
admits the new failing programs. No finding is treated as optional hardening.
Other items below refine explicitly included work on #462–#465 rather than
creating duplicate implementation tickets. No additional full checkpoint per
finding is required; all repairs join the shared final checkpoint.

## Disposition of every review item

| ID | Lead disposition and completion boundary |
| --- | --- |
| N1 | Accepted; #467. Move eager reads behind cheap resolution, share already parsed indexes and Boolean-array results, and classify grouped conditions without speculative recursive reads. Preserve malformed-input behavior and original source. After calls are enabled, measure the three review witnesses at increasing depth; termination alone is insufficient. |
| N2 | Accepted with the documented **16 MiB** Linux setting. The earlier 8 MiB grouping comparison remains input-specific regression evidence. Use point lookup, compact association state and source/closer accounting, then measure actual frames and mixed-depth inputs. No new source or call-depth cap. Runtime contract checks are not removed merely to reduce frames; any annotation change needs its semantic/source proof. |
| N3 | Accepted as required #462 legality, not optional summary precision. Every committed call must add its resolved callee's transitive reads, including initializers, output prefixes, guards, loop bounds and returns. Keep syntactic effects in dead arms and empty loops. Alias checks must distinguish actual object reads from formal labels. |
| N4 | Accepted in #462. Separate Main, closed Main-local and package-routine caller roles; `Pure` alone does not grant package visibility. |
| N5 | Accepted in #462. Resolve masks, visible bindings and the complete current formal slice before callable names. All unavailable closed-local initializer formals can hide a callee, not only `out` formals. |
| N6 | Accepted in #462. Inventory all direct and indirect expression entry points. Prefer flat forward-declared helpers and existing function/model structure, with complete precondition domains. First preserve call-free behavior, then enable calls. Source extraction and native-to-model correspondence must describe the final bodies. |
| N7 | Incorporate the single-read counted-bound mode as part of #462 dispatch; do not launch a separate optimization project. |
| L1 | Accepted; #468. The call-bearing endpoint uses an Option-valued evaluator and proves `some` for accepted reached states. Preserve the existing total call-free interface through a conservativity theorem; no arbitrary default enters an accepted endpoint. |
| L2 | Accepted in #468. Call soundness is indexed by the checking flow. Unreached short-circuit occurrences need not evaluate. Separate decreasing source-span/fuel reasoning for nested actuals from earlier-declaration induction for callable bodies. |
| L3 | Accepted; #469. Preserve old whole-RHS calls by translation/equivalence while removing overlapping original-source readings, in both native walkers and Lean. |
| L4 | Adopt the smaller interface where possible: array-read mode is a reading/admission condition, not extra arithmetic semantics. Still propagate it through every nested call actual; a low-level generic fold must not erase the restriction. |
| D1 | Accepted in #463. One heterogeneous ordered initializer fold supplies the abstract analysis and relates it to each concrete execution. Do not execute all Integer declarations before all Boolean declarations, and do not obtain admission facts by choosing a concrete execution. |
| D2 | Accepted in #463. Keep the singleton premise of `freezeArrays_infer`; replace declaration execution equality with containment where necessary. Runtime freezing uses that execution's actual snapshot store, with call-aware evaluation. |
| D3 | Select **per-cell intervals** in #463, retaining exact singleton cells. Keep the table outside recursive body frames. Actual program values remain separate in the runtime semantics. Do not store `.Lower` as a fictitious runtime value or relax the singleton gate alone. |
| D4 | Select **uniform guard refinement** for immutable interval-valued Integer objects across Main, closed locals and package routines. Refinability is separate from writability. Prove flow inclusion, joins and concrete-store fit; immutable snapshots remain unchanged. For a `0 .. 10` result, `N /= 0` can justify division; a result spanning both signs still cannot exclude zero with a convex interval. Use `N > 0` for the signed control. Existing singleton behavior is preserved. |
| D5 | No independent repair: the reviewer found the named consumers interval-safe. Their composition with the ordered initializer invariant still receives focused coverage in #463. |
| E1 | Initial producer coverage completed after the review began: local/package expression functions have the expected termination evidence, no observed user Post claim, accepted positive reports and a rejected unused narrowing return. This settles those observed shapes, not the full producer theorem. The later neutral-X control confirms the exact unused-formal advisory for both body forms; the original `Unused_Input` spelling suppressed it under a producer naming convention. |
| E2 | Accepted in #464. Seven bounded producer probes now pass, including used/unused deep chains and matched guarded expression/ordinary bodies. The expression form adds 27 defining axioms and takes 547.38 s versus 15.83 s for the ordinary form; one CVC5 step-limit result is followed by a successful Z3 attempt. Retain the enriched-context/defining-equality and split-goal correspondence work under the existing completion premise. These observations establish no universal fallback or solver-completeness result; see the [matched producer packet](../evidence/scalar-expression-calls-444-20261130/deep-expression-functions/README.md). |
| C1 | Accepted in #465. Re-derive local and package dependency, conversion, result, filename and warning charges. The separate capacity analysis bounds distinct callee heads by disjoint two-byte windows, even for bare names; it preserves the procedure hidden-write charge. Additional conversion allowances can fit the existing allocation, but actual producer paths and multiplicities remain required evidence. |

## Producer evidence and implementation order

The [producer review](../evidence/scalar-expression-calls-444-20261130/expression-function-producer/producer-review.md)
records managed local `20261130T154427-0ef009045fd1`, package
`20261130T154450-f8ccc9ece78d`, and negative-unused
`20261130T154509-3554011f192a`. Both positives pass the existing independent
Python auditor. The negative remains a failed run: its unused function has a
proved termination record and an unproved return range check with `X = -1`.
Neither positive exercises an unused formal merely by declaring an uncalled
function; those are distinct observations. No report-policy widening is selected
from this round.

Proceed with the call-free dispatch repair and final shared-reader interfaces,
then nested executable calls and their checked source interpreter. Follow with
ordered initializer semantics and expression-function bodies. Complete the
producer/capacity argument and all focused helper contracts before the single
integrated native/Lean checkpoint, regression and Rosetta delivery. The
[capability record](../scalar-expression-calls.md) remains explicit that #444 is
unfinished. The review changes no Oracle requirement, declared input domain,
source capacity, external assumption or feature-merge authorization.
