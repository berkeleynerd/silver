# Independent regression applicability review — 2026-12-03

Verdict: the composed Linux regression requirement is satisfied on inspected
delivery `d8e5161c27e04cc511fd4ca6ff4af3ec802f2cc4`, with governed code unchanged
from `216f6dc8a41a052baf64275c3037b15b9498fd17`: 833 retained successes plus
41 fresh successes cover all 874 final identities. The final acceptance
addendum records successful closure of the formerly pending 24 identities.
No additional affected identity was found. The failed full run remains failed.

This bounded read-only review concerns owner-authorized #444/#470 and draft
PR #466. Selected role: GPT-6.1 Sol, High; runtime model/effort are not exposed
independently. The host reports Linux x86_64. No build, test, proof, GitHub
operation, commit or production edit was performed. This report is the only
owned output. No worker reservation was needed; analysis subprocesses inherit
the host's eight-CPU ceiling.

## Scope and inventory

The initially inspected delivery HEAD is `fbdd30683f7129dee84f32566001db53ea6ba51a`.
The donor is `../scalar-regression-444-dec2`, whose HEAD is
`c83b6e99b49d7e1be168fb7cc1b7d69a809ac92f`.
I read AGENTS.md, the development.md regression-reuse requirement and the prior
December 2 applicability review. This review applies that requirement without
changing the Oracle, test domains or the separate assurance obligations.

An independent AST traversal resolved declared, inherited and imported test
classes, and matched the complete identity set against census.csv. Independent
terminal-log parsing confirmed:

| Evidence category | Unique final identities |
| --- | ---: |
| Retained original successes with applicable dependencies | 833 |
| Fresh successes | 17 |
| Pending final proof snapshot | 24 |
| Complete final inventory | 874 |

There are no removed original identities. The sole addition is
`test_scalar_initializer_calls.ScalarCallInitializerTests.test_admission_named_array_initializer_actual_with_singleton_cells`.
Every final test-source SHA-256 currently matches summary.json. That file's
recorded HEAD (`5b5041a0b2c22cf84c11f69b1a3e573cc3ba2878`) predates the inspected
HEAD; it is an inventory record, not proof that final-byte applicability has
already been checked. At this review, summary.json SHA-256 is
`9a67684d8db8b622082968abab60685169a755b4ddc97a2705e7c21a5daaeae9`
and census.csv SHA-256 is
`8201bfda40e663c2b44ed7e22334653158894a791d6ba53213f8a9de05a1a3e0`.

Full regression `20261202T131914-f4affa55c834` terminated with managed failure,
return code 1: 873 unique identities, 869 ok, three FAIL and one ERROR.
The raw unittest footer reports 13 failures because subcases are counted there;
they must not be counted as additional inventory identities. The failed/error
identities are certificate regeneration parity, Compose candidate dependency
closure, output-body split reconstruction and procedure-source joining, all in
`CompilerSourcePolicyTests`. Every one remains within the pending fresh class.

I inspected successful terminal events and logs for the 12 Rosetta identities
(`20261202T172052-bfe5555f330f`), the new initializer identity
(`20261203T003033-ab0362873591`) and the four counted-bound identities
(`20261203T003049-7272da2061bc`). These are 17 disjoint identities, all present
in the final census. Build `20261203T003010-bdaecea7864d` also terminated
successfully. These are fresh successes; the other 833 are retained evidence.

## Input and dependency applicability

The donor and inspected delivery directories have identical bytes throughout
scripts/ (10 files), samples/ (103 files) and catalogue/ (one file), excluding
Python bytecode caches. Exactly two test files differ: the repaired
procedure-source policy method and the single added initializer method.
The other existing methods in the initializer class and their fixtures are
unchanged. The complete policy class is pending, rather than retaining its
earlier partial repair results.

Among all 141 Ada source files, only silver_output_profile.adb differs. Its
delta removes Read_Counted_Bound's redundant nonrecursive Subprogram_Variant
and reflows the adjacent Valid_Result_Reads postcondition. The executable
expression, preconditions, logical postcondition and No_Inline remain intact.
This supports retaining executable/sample behavior tests on the unchanged
language implementation. The fresh counted-bound tests corroborate the final
compiler's affected route; annotation/source-sensitive tests require fresh
evidence. The maximum-expression test and complete manifest sample test both
have successful original results and unchanged sample/tool dependencies.

The final native terminal record reports complete run
`20261202T150232-bff294c5404c` with 22,324 checks. As an applicability check,
I rehashed all 154 repository inputs and all 12 recorded selected tool binaries
from native-terminal-20261203/input-comparison.json.gz against current delivery
bytes: all match. The native record's checkout-local generated configuration
differences are documented path substitutions, and do not imply identical
compiler binary hashes across worktrees. Complete native/audit acceptance is
separate from this regression review.

I also compared the original full-run prepared input hashes against current
delivery inputs, preserving absolute host inputs such as Python: 2,605 match,
92 differ and one recorded proof module is absent. The differences comprise
the compiler/configuration paths, proof sources and certificates, Rosetta
coverage/renderer, the two changed tests and the annotation-only Ada delta.
The absent ProcedurePrefix module was superseded by the current proof assembly.
This is why an unchanged test file alone is insufficient to retain its result.

The changed production Lean assembly invalidates the source-policy class and
the platform workers that copy all current .lean sources and generate current
certificates. The remaining Lean regression families construct independent
fixture projects. I checked their actual production dependencies: generator,
lakefile, toolchain declaration, Lexical, Admission, Cursor, SourceLexer,
CertificateWitness, CertificateJoinWitness, AxiomAudit, Audit and
OutputProfileBodySource all match the donor byte-for-byte. The remaining
source-binding providers used by the Lake invalidation fixture also match.
Lean, Lake and leanchecker binary bytes match the donor. Thus changed
production theorem modules do not affect these independent fixtures.
The non-worker platform methods test mocked/native command routing, rejection
or unchanged runtime-source configuration; they do not generate certificates
or import changed proof modules. Their original successes remain applicable.

The 21 advisory auditor evidence files and 74 bounded-library report-policy
fixture files read by test_library_reports.py also match the donor. This closes
a dependency outside src/, tests/, scripts/ and proof/ that could otherwise
have been overlooked.

All current Rosetta files match the fresh Rosetta worktree, excluding bytecode
caches. The 12 fresh tests cover the changed refresh.py and current
manifest/coverage rendering inputs, including render determinism across hash
seeds. Changed rendered documentation does not invalidate compiler sample
results, whose actual sample sources are unchanged.

## Required pending evidence and limits

The 24 pending identities are exactly the 16 methods in
`test_lean_source.CompilerSourcePolicyTests`, plus these seven methods in
`test_platforms.PlatformIsolationTests`:

- test_each_host_setup_preserves_other_hosts_and_shared_inputs
- test_concurrent_different_host_setups_do_not_collide
- test_failed_proof_invalidates_only_its_host_evidence
- test_lean_full_and_clean_modes_record_their_actual_checks
- test_cached_build_log_cannot_replace_fresh_lean_audit
- test_lean_auto_and_explicit_resources_are_recorded_and_isolated
- test_legacy_archives_are_read_only_inputs

The eighth platform identity is
`test_platforms.InstallationEnvironmentTests.test_symlinked_tmpdir_preserves_platform_setup_and_routing`.
It runs the platform class under a symlinked TMPDIR, including all the current
certificate-generating worker paths. census.csv and summary.json enumerate
each identity explicitly. Repeated nested class execution does not add new
final inventory identities.

Run these against the final assembled proof inputs and applicable tools/settings;
require success for every identity, including all four previously failed/error
identities. After the notified PackageCompletion/Specification/PackedApplication
proof-only changes, recheck HEAD, all test hashes and dependency bytes before
using this partition. Any further executable, tooling, fixture or metadata delta
requires its own applicability assessment and affected reruns. No concern found
here requires repeating the retained maximum-expression or complete sample run.

This is Linux test-result composition, not universal assurance or native macOS
validation. Complete Lean/source-correspondence audit and independent delivery
review remain separate. No feature merge or Worca work is authorized by this
review, and no delivery-complete claim is made.

## Final code snapshot addendum

The lead notified final integration at
`216f6dc8a41a052baf64275c3037b15b9498fd17`; I independently rechecked that HEAD.
Since the initial snapshot, the complete code/input delta comprises exactly
four Lean files: ScalarWorkerPackageCompletion, ScalarWorkerPackageGlobalObjects,
ScalarWorkerPackageSpecification and ScalarWorkerPackedApplication. There is
no intervening change to Ada, tests, scripts, samples, catalogue or Rosetta.
These production proof modules affect the already-pending policy/platform
identities and add no dependency to the retained independent fixture tests.

All final test-source hashes still match the 874-identity census. All 154 native
repository inputs and 12 recorded native tool hashes still match. I also read
the successful terminal event for focused public pass
`20261203T013628-bd5d68d1ce02` and independently rehashed every one of its 2,639
captured source inputs against delivery: zero mismatches. This establishes
the byte relationship; it is not a semantic proof review or a complete Lean
checkpoint claim.

The partition remains 833 retained + 17 fresh + 24 pending. The 24 pending
identities must pass on these final proof inputs before the regression
requirement is discharged. Documentation/evidence retention may continue;
changes to proof/source inputs after this snapshot require refreshed review.
This addendum completes the final code-byte applicability check and supersedes
the earlier future-tense request to recheck the notified integration.

## Final regression acceptance addendum

Managed run `20261203T014039-9a58221d761b` finished successfully at
2026-12-03 01:45:14 UTC. Its native-tool phase returned 0; the terminal event
has no failure identities or failure keys. The unittest footer reports
24 tests in 261.102 seconds, OK (managed duration 269.067 seconds).
The recorded command selected exactly 24 distinct fully qualified identities.
I independently parsed the terminal log and compared both the selected command
identities and logged identities with the exact pending set in summary.json:
all three sets agree, with no omissions, extras, duplicates, skipped tests,
failures or errors. All 16 source-policy methods and all eight platform methods
passed, including the four identities that failed/errored in the original run.

I independently rehashed all 2,869 captured prepared inputs of this run against
current delivery: zero differing bytes and zero missing inputs. All 65
discovered test-module file hashes also still match the complete census.
Current HEAD is `d8e5161c27e04cc511fd4ca6ff4af3ec802f2cc4`; a scoped diff from
the governed final code snapshot confirms no change in proof/, src/, scripts/,
tests/, samples/, catalogue/ or rosetta/. The run records automatic allocation
of eight workers and affinity to CPUs 0–7. This review launched no validation.

The native.log SHA-256 is
`50ad266b29d3a4210216b4cd04782708301b353e15ec62ea1716a238bdbcf69e`;
the events.jsonl SHA-256 is
`5c0fd1d612955d98c0dfa6e5816806759d10e5657325cb7c15e0577f7b358d00`.

The accepted current partition is:

| Result basis | Unique final identities |
| --- | ---: |
| Applicable original successes retained | 833 |
| Fresh Rosetta successes | 12 |
| Fresh new initializer success | 1 |
| Fresh counted-bound successes | 4 |
| Fresh final source-policy/platform successes | 24 |
| Total | 874 |

Thus all formerly pending tests are covered and the regression/sample-test
composition requirement is discharged on the reviewed inputs. This addendum
supersedes the earlier pending conditions; the original full-suite managed run
still has outcome failure and is not relabeled as a fresh complete-suite pass.

The lead reports further Rosetta wording/metadata changes are planned. Those
changes will invalidate the current 12 Rosetta successes and require an
applicable fresh 12-test rerun, replacing those same 12 identities rather than
adding to the 874-identity census. Recheck their dependencies and current bytes
when that change lands. Complete Lean/source proof and audit, and independent
delivery review, remain separate and are not accepted by this test review.
