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

## Terminal census and prepared Rosetta follow-up — 17:23 UTC

The same independent subthread reconciled the terminal log with every original
identity: 873 ran, with 869 passes, three failed identities and one errored
identity. No late failure appeared. The raw unittest count of 13 failures is
three certificate subcases plus their parent, eight Compose dependency subcases
and one output-split case. The procedure-source case is the error. Managed
outcome is failure, return code 1, at 17:16:00 UTC; unittest elapsed was
14,191.676 seconds and managed elapsed 14,199.186 seconds.

The isolated Rosetta preparation at `4bedb5537e` passed render
`20261202T172040-4bfa287b9893` and all 12 fixture tests in
`20261202T172052-bfe5555f330f` (5.244 test seconds; 12.871 managed seconds).
It has not yet been integrated or published as supported. On those prepared
metadata bytes and the reviewed compiler delta, the complete final matrix is:

| Result basis | Identities |
| --- | ---: |
| Applicable retained original successes | 845 |
| Fresh Rosetta successes | 12 |
| Pending source-policy class | 16 |
| Pending new nominal-array initializer control | 1 |
| Total final inventory | 874 |

Use `-p test_lean_source.py -k CompilerSourcePolicyTests` to select precisely
the 16 policy methods. The file also has one independent NativeCertificateTests
method; its unchanged fixture dependencies support retaining its original pass.
Running the whole file would instead yield 17 fresh results and 844 retained
results; the inventory must not double-count that method. Final acceptance is
still conditional on current inputs, final native/build assurance, every
failed/affected identity's fresh success and final independent delivery review.
