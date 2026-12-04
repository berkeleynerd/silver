# Expression-function producer review and assessment — 2026-11-30

The [original Fable report](../evidence/scalar-expression-calls-444-20261130/external-expression-producer-review/run/report.md)
reviews frozen `257ec7797f` and the separately retained producer/design inputs.
Fable 5.2 Max was selected, applied and observed. The read-only review ran from
18:57:35 to 19:12:25 UTC (890.391 seconds), using 44 Read, 30 Grep and 13 Glob
calls on CPU 5. No compiler, prover, Lean or test execution was permitted or
reported. The original input and execution files are retained with hashes in
the [packet manifest](../evidence/scalar-expression-calls-444-20261130/external-expression-producer-review/manifest.json).
The reported cost is $10.2795826, with 82,879 output tokens including 65,289
thinking tokens; these are vendor-reported review figures, not whole-team usage.

The reviewer expressly could not inspect the cited `gnat2why-subprograms.adb`,
`gnat2why-expr.adb` or driver files in its supplied vendor directory. Its source
conclusions have that limit. The retained SMT task confirms additional
quantified definitions and a call-site body equality. The matched experiment
confirms a slower successful portfolio run; one prover exhausting its step
budget does not establish a failure of the portfolio or a universal bound.

## Accepted implementation direction

Use the existing checked function definition with no locals or body statements
and the expression as its return value. Add original-source reading and native
recognition for `is (E);`, including package completions, instead of building a
new model of Why3's logical theories or split goals. This semantic model does
not rewrite the source sent to GNATprove or GNAT. Full declared-domain checking,
unused definitions, termination, earlier-only calls, actual ordering and package
state remain required. Existing definition and obligation theorems can be
reused only after their source and domain premises are established.

The proposed all-binder logical model and split-task relation have not been
implemented. They would not prove that a resource-bounded solver completes,
and the existing external-tool contract operates on normalized check records.
They are therefore removed from the implementation plan unless a concrete
uncovered semantic obligation later requires a smaller specific lemma.

## Completion-boundary disposition

Fable rates admission of the full expression-function increment as a blocker
and recommends deferral or an owner decision about restrictions/trust. The
[independent Astra Max assessment](review-expression-function-completion-boundary-20261130.md)
checked that claim against the actual tool contracts, governing documents and
pinned producer files missing from Fable's packet. The lead accepts its
conclusion: the proposed need for a stronger premise or owner scope decision
is not established. No current-main counterexample or failed portfolio run was
found, and expression functions are not yet delivered.

The existing documents already make physical portfolio completion an explicit
unproved premise for the source schemas accepted by the endpoint. Their
description of declared call-result intervals also describes the admission
model; it is not by itself an assertion that native solver contexts contain
only those intervals. Neither the contract nor its documented physical
interpretation restricts the producer to ordinary block bodies or to a
quantifier-free backend context. The new source form requires its actual
producer interpretation and complete source/schema coverage to be established
within that boundary. It does not require a search-preserving reduction to a
block-body task. Semantic implication does not prove monotonicity of solver
search; physical completion remains the same explicit unproved tool premise.
Success of one physical task must never stand in for another task merely
because their normalized schemas agree.

Two concrete corrections remain in the implementation work. First, the old
empty statement-tail reading expects a literal `return` token; it cannot be
instantiated at the expression in `is (E);`. Factor the shared semantic return
argument and construct the new original-source reading from the actual typed
expression at entry flow. Second, distinguish the verified package visibility
rules from their observed outputs. The pinned producer places a body
completion's equality in its refined post; external Main selects the standard
post and applies the refinement mask. The retained package fixture has no
submitted Main proof task establishing its resulting context. Record that
limit and cover the new local/package routes, required checks and termination
witnesses in the final producer and validation account.

The implementing design's proposed generalized Why model is dropped as
unnecessary work, as Fable recommended. The observed context/performance
difference is accepted; the 4096-byte source
budget bounds chain depth but supplies no solver-step bound. The required
source, producer and documentation work stays in #464, rather than becoming a
new decision or an extra proof framework. Any concrete full-portfolio failure
on admitted source remains a defect requiring repair under the Oracle.

No new premise, narrowed expression-body scope, deferred increment or Oracle
amendment is selected by this record. Continue the authorized full #464
increment using the smaller source-constructor plan. Exact producer coverage
and the remaining evidence must be complete before any support claim; #465
still requires complete native and Lean/source assurance, regressions and
independent review. This disposition is a design judgment, not completed
implementation assurance.

**23:30 UTC evidence update.** The [admitted Main producer fixture](../evidence/scalar-expression-calls-444-20261130/package-main-producer/README.md)
now retains a submitted and proved Main division task after a call to a
package expression function. The saved CVC5 input contains the abstract
function result, its declared interval and the reached guard, without a
package body equality. This closes the missing concrete task observation;
the original zero-task fixture and the wider completion-boundary limitations
above remain accurately recorded. It is an experimental application producer
result, not complete native or feature assurance.
