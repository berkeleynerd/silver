# Scalar expression sample review — 2026-11-30

The three sample mappings below are included in the validated #444 / #465
capability. Their [final reconciliation](#final-delivery-reconciliation--2026-12-03)
links applicable application evidence, complete assurance, regression coverage
and independent review. Tau function and Named parameters improve existing
mappings. Function definition adds one mapping. The dated November 30 and
December 2 sections retain their original preparation and validation scopes.
PR #466 remains separate from the owner's required feature-merge instruction.

The implementing lead performed this bounded task/source review under the
project-selected Astra Extra High setting. Runtime-confirmed model/effort and
whole-team cost telemetry are not independently exposed. It is not an
independent implementation review.

| Task and cached revision | Candidate and task fidelity | Expected result |
| --- | --- | --- |
| Tau function, 413079 | `samples/rosetta_tau_function.adb` retains all inputs 1 through 100 and the original divisor-counting function. Main now places `Tau(N)` directly inside Integer Image. The declared result interval stays 0 through 100; no argument-based specialization is used. | All 100 existing labelled output lines stay identical. Their counts can be derived independently by prime factorization and multiplying the exponents plus one. |
| Named parameters, 411871 | `samples/rosetta_named_parameters.adb` retains positional, reordered named, mixed, and exchanged-value calls to the noncommutative Subtract function, now directly in Image. It adds a nested named call through Keep, whose Difference formal contains Subtract's entire declared result range. Every actual is supplied; omission/defaults remain excluded. | Original results 2, 2, 2 and -2, followed by `Nested: 2`. |
| Function definition, 415026 | `samples/rosetta_function_definition.adb` defines the required two-argument Multiply function with an ordinary Ada expression body `is (Left * Right)`. Separate explicit `in` Factor formals range from -1000 through 1000; Product ranges from -1000000 through 1000000. No conversion, grouped formal syntax, new scalar type or floating point is needed. | 42, -42, 42, 0 and -1000000, printed with ordinary Integer Image spacing. |

Tau's guard remains semantically inert for these inputs: before candidate
divisor d, at most d-1 contributions have been counted, so a contribution never
encounters Count = 100. The named-argument example preserves subtraction's
observable ordering distinction. For Multiply, the product of any two Factor
values lies in Product; the sample cases include both signs, zero and a range
endpoint, but these executions do not establish the universal proof.

The intended delivery improves two existing mappings and adds one faithful
mapping. Function definition was already expressible with a block body and a
temporary; this is a newly delivered sample, not a newly expressible algorithm.
Higher-order Function composition and the optional Roots of a function sample
are not part of this delivery.

## Focused application validation

Linux x86-64 run `20261130T194105-08623043886e` uses compiler source
`c3983faa0e` and sample/manifest source `a0fe2a5ed8`, with a 16 MiB soft stack
and five managed workers on CPUs 0–4. The compiler and build process threads
were observed with the same affinity. All three original sample sources were
admitted, proved and built unchanged; the separate Python auditor accepted
every required report, and execution matched both streams and exit status.
The managed run took 27.079 seconds; this is a warm-toolchain observation,
not a clean build benchmark or a complete regression result.

| Sample | Report units / entities | Flow / proof checks | Termination witnesses |
| --- | ---: | ---: | ---: |
| Tau function | 5 / 18 | 20 / 51 | 1 |
| Named parameters | 5 / 19 | 21 / 52 | 2 |
| Function definition | 5 / 18 | 20 / 47 | 1 |

The [capability evidence packet](../docs/evidence/scalar-expression-calls-444-20261130/README.md)
retains original source, reports, runner, exact outputs and hashes under
`rosetta-focused/`, plus the managed events and log. Earlier sample evidence
does not cover these changed bytes. Final language/source proofs and complete
applicable regression coverage are still required for delivery.

## Earlier assessment and review provenance

The original task assessments remain in `coverage.json`: Tau function and
Function definition were assessed on 2026-10-15 with Claude Sonnet 5.5 at medium;
Named parameters was assessed that day with Claude Opus 5.5 at high. Retain
those `assessed`, `revision`, `tier`, `model` and `effort` fields when recording
this later targeted review.

Tau's previous review object was dated 2026-11-08 and linked
[the scalar-function batch reconciliation](assessment-scalar-function-batch-20261108.md).
It selected GPT-6.1 Sol at Extra High for task/source and retained-evidence
reconciliation, with runtime settings unavailable and no fresh proof/build/run.
Named parameters' previous review object was dated 2026-11-17 and linked
[the named-arguments record](assessment-named-scalar-arguments-20261117.md).
It selected GPT-6 Astra at Extra High, recorded exhaustive subtraction-range
checking, and cited sample run `20261117T030042-d612d38a0399` and the complete
native/Lean checkpoints. Function definition has no later review object at the
preparation baseline. These records retain their original evidence scope; none
validates the changed samples in this delivery.

## Isolated delivery metadata preparation — 2026-12-02

Branch `prepare/scalar-rosetta-final-444-dec2`, based on feature commit
`46755cde99`, prepares the final Rosetta inputs for #444 / #465. It is not current
support until reviewed integration after the capability checkpoint. The
`scalar-expression-calls` supported entry in this isolated draft is the proposed
delivery state; it does not assert that complete validation has passed. Complete
native and Lean/source assurance, final regression applicability and independent
delivery review remain pending. No feature merge or support publication is
authorized by this preparation.

The prepared assessor describes ordinary Ada Integer precedence, checked
left-associated intermediates, unary signs and `abs`; typed Integer/Boolean
calls in their permitted executable positions, nested actuals and declaration
snapshots; and actual Main-local and matching package-body expression-function
definitions. Calls contribute their full declared result domains and remain
nonstatic. Closed Main-local initializers retain their existing readable frame,
package routine locals retain their bound formal/state frame, and package object
elaboration remains call-free. Result types, writable actuals, alias checks,
static constraints and the 4096-byte / 64-operand / 63-operator limits remain as
specified in [the capability record](../docs/scalar-expression-calls.md).

Only Tau function, Named parameters and Function definition task assessments
change. Tau retains every input 1 through 100 while placing its call directly
inside Image. Named parameters retains the four association/order cases and
adds the safe nested named call. Function definition receives the faithful
two-argument Multiply mapping with the actual expression body and independently
predicted positive, negative, zero and endpoint results. The first two mappings
already existed; the prepared state adds one mapping. Broad functions and
higher-order Function composition remain outside this delivery.

Preparation reuses the earlier isolated assessor/coverage draft, with the
current source and task review above, and preserves all original assessment
fields. Each revised `review` object attributes this metadata work to the
lead-selected GPT-6.1 Sol / High setting, with runtime settings and token/cost
telemetry unavailable; it does not reattribute the November 30 task/source
review. The previous Tau and Named parameters review objects are retained
verbatim in `review.previous`, alongside their linked historical records.

No source, sample or manifest bytes change. The initial input preparation ran no native or
Lean proof, build, application execution, regression test or render. The focused
November 30 application run above remains evidence for its actual inputs, not
a fresh final run. The lead must reconcile it and the complete regression/sample
coverage with final inputs under the ordinary applicability policy.

Before integration, render the prepared source records with
`python3 rosetta/refresh.py --render`, inspect the generated task/stage changes,
and run `python3 scripts/dev.py test --task '#465' -- -p test_rosetta.py` on
the integrated final metadata. Update the affected stage issue positions after
rendering under [the planning workflow](../docs/planning.md#rosetta-progression).
No generated page should be hand-edited. Record those actual results and the
final assurance/review disposition before promoting the prepared support state.

### Isolated render and fixture validation

The lead loaned CPU 4 for one managed Python worker after the control proof
worker completed. Initial render `20261202T171859-18af9f2b3f4e` passed against
the prepared metadata; source inputs stayed fixed, and comparison with the
captured input manifest confirmed that cached task/source metadata was
preserved apart from the generated Silver verdict/rank/stage fields. Its input
manifest and render log remain in the managed record. The review-method wording
was then updated to distinguish these isolated checks from the still-pending
complete capability and delivery reviews, requiring a final render of those
updated metadata bytes. Final render and fixture results are recorded below.

Final render `20261202T172040-4bfa287b9893` passed on the updated inputs in
1.402 managed seconds. The generated patch changes 272 task pages, the root
`rosetta.md` listing and `rosetta/progression.md`. Of the task pages, 269 change
only their generated position line, and the three reviewed tasks contain the
intended assessment changes. Function definition moves from stage 8 to stage 1;
no other task changes stage and all remaining construct-stage numbers stay
unchanged. The prepared first stage grows from 93 to 94 mappings. The cached
manifest, task texts and sample sources remain unchanged.

Managed fixture run `20261202T172052-bfe5555f330f` passed all 12
`test_rosetta.py` methods in 5.244 unittest seconds (12.871 managed seconds),
including real-CLI rendering of all current assessments under two hash seeds.
Both final commands used exactly one managed worker pinned to CPU 4 on Linux
x86-64, without native tool installation, bootstrap, compiler build or proof.
Source identities stayed fixed throughout each run. The managed records retain
the input identities, captured input manifest and actual logs; these isolated
Python checks establish metadata/render behavior only. Complete native and
Lean/source assurance, the final 874-test applicability reconciliation and
independent delivery review still gate promotion of this prepared support state.
The unchanged remaining stage numbers require no stage renumbering; the lead
still owns the #465 stage-status reconciliation at delivery.


## Final delivery reconciliation — 2026-12-03

The final Linux evidence covers 22,324 native checks, 2,516 Lean project
modules and 260,388 audited declarations. The independent regression review
reconciles 832 retained and 42 fresh successful identities. The original
873-test full run remains failed. The final 25 proof-dependent identities
passed in `20261203T155436-cce31f307344`.
[Capability checkpoint](../docs/scalar-expression-calls.md#delivery-assurance-and-validation)
[Regression acceptance](../docs/reviews/review-scalar-regression-closure-20261203.md)

Focused application run `20261130T194105-08623043886e` proved, built,
audited and executed these unchanged samples with independently predicted
outputs. The final renderer processed 1,782 cached tasks in
`20261203T160049-e687acc47f95`. All twelve metadata fixtures passed in
`20261203T160115-90e6b1ca9f27`. The final twelve replace the earlier results
for those same identities.

- **Function definition** (revision 415026) adds one faithful mapping. Its
  two-input `Multiply` has body `is (Left * Right)`, inputs from -1000 to
  1000 and products from -1000000 to 1000000. The sample prints 42, -42,
  42, 0 and -1000000. [Sample](../samples/rosetta_function_definition.adb)
- **Tau function** retains inputs 1 through 100 and the divisor-count line
  with direct Image calls. [Sample](../samples/rosetta_tau_function.adb)
- **Named parameters** retains the four association/order cases and the
  safe nested call. It prints 2, 2, 2, -2, and `Nested: 2`.
  [Sample](../samples/rosetta_named_parameters.adb)

Compared with main, the one new mapping takes Stage 1 from 93 to 94. The
other two mappings improve their sources and the remaining stage numbers
stay the same. The precise supported identifier is `scalar-expression-calls`.
Broader functions, packages, generics and higher-order Function composition
remain outside this delivery. Roots of a function remains optional.

The Sol High preparation and earlier task/source reviews remain in each
record's prior-review chain. The delivery lead’s final evidence reconciliation
used the harness-recorded `gpt-6.2-astra` model at `max` reasoning effort.
