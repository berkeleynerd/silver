# Scalar expression sample review — 2026-11-30

This is preparation for #444 / #465 and draft PR #466. The three candidate
samples have been compared with the cached task texts and their expected
outputs. Their focused application proof, build, audit and execution passed in
run `20261130T194105-08623043886e`; combined capability assurance and independent
final review remain pending. This record makes no new supported-task claim.
At delivery, update the task metadata, supported construct,
assessor description and generated pages together with the actual evidence.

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
