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

## Completion-boundary assessment remains open

Fable rates admission of the full expression-function increment as a blocker
and recommends deferral or an owner decision about restrictions/trust. Its
argument distinguishes the existing schema-level completion assumption from
the new quantified producer contexts. The lead has not adopted that proposed
scope change or its severity. No current-main counterexample or failed
portfolio run was found, and expression functions are not yet delivered.

The existing documents already make physical portfolio completion an explicit
unproved premise for the source schemas accepted by the endpoint. Their
description of declared call-result intervals also describes the admission
model; it is not by itself an assertion that native solver contexts contain
only those intervals. The question requiring independent assessment is whether
the proposed source form merely needs its actual producer interpretation
documented within that boundary, or would require a materially stronger
external assumption. Semantic implication alone cannot prove monotonicity of
solver search. Equally, the task must not acquire a new requirement to verify
the solver implementation beyond the approved boundary.

No new premise, narrowed expression-body scope, deferred increment or Oracle
amendment is selected by this record. The typed-call and initializer work
continues. The final #464 disposition must name the exact producer coverage and
remaining evidence before any support claim; #465 still requires complete
native and Lean/source assurance, regressions and independent review.
