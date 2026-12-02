# Scalar-expression regression applicability — December 2, 2026

This is an interim read-only review for #444/#465, selected by the lead as
GPT-6.1 Sol at High. Runtime-confirmed model/effort is not independently
exposed. The subthread performed no build, test, proof or repository mutation.
The lead retained this summary; final validation acceptance remains pending.

## Reviewed inputs and census

Original full regression `20261202T131914-f4affa55c834` runs on Linux x86-64
in `tmp/scalar-regression-444-dec2`, with one worker on CPU 5 and a 16 MiB
stack. At 17:09:54 UTC it had completed 832 unique identities: 828 passes,
three failures and one error; 41 original identities remained. The manifest
samples and maximum dynamic-expression test had passed. The run had no
terminal event. Its failed status must remain failed when it finishes.

The original census contains 873 distinct identities, SHA-256
`fc87e61c34ee1db0309a6564290b772414906cc8369f891a5bda0070939aacbc`.
The inspected delivery census contains 874, with no removals. Its sole addition
is `test_scalar_initializer_calls.ScalarCallInitializerTests.test_admission_named_array_initializer_actual_with_singleton_cells`.
Current delivery test-source hashes matched the retained 15:14 inventory.

The four failing identities belong to `CompilerSourcePolicyTests`: certificate
regeneration parity, Compose candidate dependency closure, output-body split
reconstruction, and procedure-source joining. Subtest failures and repeated
parent headers must not be counted as additional test identities.

## Applicability judgment

At the inspected delivery state, `scripts/`, `samples/`, `catalogue/` and
`rosetta/` match the frozen regression inputs byte-for-byte. Two test files
differ: the repaired procedure-source policy method and the new nominal-array
initializer method. The only Ada difference removes the redundant nonrecursive
`Read_Counted_Bound` variant and reflows its adjacent postcondition. Its
executable expression, preconditions, runtime/static postconditions and
`No_Inline` remain intact. This supports retaining successful executable tests
after final native/build review; it does not preserve source-parity results.

The 109 changed Lean files affect the production proof assembly. The complete
16-method source-policy class must run again after final assembly, because it
scans production sources and transitive imports. Earlier repair success
`20261202T140635-b75e53a5003e` predates the variant/certificate update. Other
Lean test families use independent fixtures; their actual generator, Lake,
toolchain declaration, audit and certificate-witness/helper dependencies match.
Those successful results remain applicable under these inspected inputs.

## Remaining evidence

Finish the original run and reconcile all 874 final identities. With the final
compiler, rerun the complete `test_lean_source.py` class and the new nominal-array
initializer control, and compare generated catalogue bytes. A focused
`test_counted_bound_review.py` run provides a small final-binary corroboration.
All failed or affected identities require applicable fresh success. Any later
source, tooling, sample or metadata changes require a renewed applicability
check for their affected tests.

The three Rosetta candidate sources match delivery exactly; the full manifest
pass therefore covers them on the reviewed executable inputs. Repeating the
maximum-expression or full sample suite is not justified by the current
annotation-only delta. Final Rosetta support metadata and rendering remain
unfinished; changed renderer inputs require their affected test coverage.
Complete native and Lean/source assurance and final independent delivery
review remain separate requirements.
