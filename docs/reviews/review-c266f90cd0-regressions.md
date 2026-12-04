# PR #466 Gemini regression response — independent review

**Final verdict — December 4, 2026: accepted.** All **879 final regression identities** have applicable successful evidence on implementation commit `b8d8e0472768dcfe0b90f76d183532f07136c3e7`: **864 retained prior successes plus 15 fresh successes** from `20261204T000918-522eb80993d1`. The exact source, selector, terminal, input, stack and allocation checks are closed. The complete Lean/source audit and native applicability readbacks are recorded separately below; the critical F1 proof verdict and any feature merge remain outside this bounded regression verdict.

The original full-suite run, the input-drift five-test development run and the /tmp-space final15 attempt retain their failed outcomes. The following provisional sections are dated historical evidence, superseded by the successful final acceptance at the end.

## Provisional source review — December 3, 2026

**Historical preliminary verdict:** no actionable defect found in the five added tests. Final regression acceptance remains **pending** the stable repaired proof snapshot, successful managed reruns and final input/settings verification. The earlier original full run remains failed, and the new five-test development run also remains failed at its wrapper.

Bounded owner-authorized read-only review of test commit `1648bb500a68c55e83d276f9495add04d83927c3`, subsequently inspected through `3fe37308f2`, in `tmp/named-array-parameters-410`. Read AGENTS.md and development.md's focused validation, complete checkpoint and result-reuse requirements, plus the proof-iteration invalidation matrix. Selected role is GPT-6.1 Sol / Extra High, as supplied by the lead; runtime model/effort and token/cost telemetry are unavailable. Linux x86_64; analysis affinity 0–7. This reviewer launched no tests, builds, proofs, managed runs or worker reservations, made no tracked changes or external posts, and did not use Worca. Only the authorized scratch report, adjacent JSON and requested selector JSON were written. CLI memory was not updated.

## Source review

The additions are exactly five new test identities, with three full Silver compile/report-audit/build/run fixtures and two admission-control methods:

- `test_expression_functions.PackageExpressionFunctionTests.test_native_package_operator_chains_and_unused_expression_body`
- `test_ordinary_integer_expressions.OrdinaryIntegerExpressionTests.test_admission_direct_minimum_must_complete_its_first_term`
- `test_scalar_expression_calls.ScalarExpressionCallTests.test_boolean_components_in_nested_actuals_keep_subscript_and_bound_modes`
- `test_scalar_expression_calls.ScalarExpressionCallTests.test_native_named_array_actuals_in_subscripts_and_bounds_keep_unused_body`
- `test_scalar_expression_calls.ScalarExpressionCallTests.test_native_wide_slice_comparisons_preserve_concatenation_bounds`

- Direct signed minimum: the two raw-numeral first-term continuations reject, additive continuation admits, and grouped division admits. The grouped multiply control remains in the unchanged neighboring test. These distinguish the parser boundary without weakening its negatives.
- Package operators and unused expression completion: three original units contain a static unparenthesized specification chain, an ordinary nonstatic body chain and an expression-bodied nonstatic chain. The expected output is correctly ` 6 4 4\n`. The complete package metadata names all three functions and their plain `X` input formals, with no procedures, state or writes. Main has no local callables and uses the static policy; the package is correctly unassigned. The existing helper preserves all three source files, audits all six units with exact package scope and runs the produced executable.
- Package warning/unused-body assertions: reassociation diagnostics must occur at `p.adb:3` and `p.adb:4`; any `.ads` warning fails both the exact-location set and the unchanged complete auditor policy. The assertion intentionally does not constrain duplicates, consistent with the existing advisory multiset policy. Existing `NativeOperatorReportTests.test_package_advisory_binds_its_owned_implementation` and `PackageOperatorEvidenceTests.test_package_advisory_identity_and_placement_are_exact` retain explicit `.ads` rejection controls. `P.Dormant` must remain fully in SPARK and have its own termination record at `p.ads:6:10`, plus the only exact unused-formal record at `p.ads:6:18`, entity bound to `P.Dormant`, message `unused variable "X"`.
- Bare named-array actuals: `A(First(A))` and the bound `First(Const_A)` use the exact nominal `Pair` type. Runtime values are correctly ` 1\n 1\n 2\n`. The Main callable/formal inventory names both `First` and unused `Dormant`; the latter's termination/unused formal are bound to `main.adb:5:10` and `main.adb:5:18`. The assigned policy matches Main's assignments. The complete audit remains mandatory before execution.
- Restricted Boolean component actuals: literal Boolean controls admit for both subscript and bound; `IA(Choose(BA(1)))` and the constant Boolean-component bound reject; the mutable Boolean-component bound admits. These isolate the recursive restricted-mode distinction without changing the existing Integer-component and nominal-array negatives.
- Wide slice/String comparisons: the initializer uses an outer nonempty `S` prefix; the nonnull assignment and Integer'Last null slice occur outside conditional regions. The expected three output lines correctly observe false, false and true results. `Id` has explicit Main function/formal metadata and the assigned policy is appropriate. The existing wide direct-concatenation initializer rejection and conditional-slice negatives remain unchanged.

All existing class methods in all 65 Python test sources have identical ASTs to `c266f90cd0`; no method was removed. Only the three expected test-source file hashes differ from prior final acceptance. The added standard-library `json` import has no shared helper or fixture change. No native, script, sample, catalogue, library-policy fixture or Rosetta test input changed because of these additions. No source-membership, warning-policy or test expectation broadening was found.

## Inventory and retained applicability

An independent AST traversal resolves imported module aliases, declared classes and inherited methods to **65 test files, 89 classes and 879 distinct identities**. There are no duplicates, removals or other additions relative to the prior accepted 874-identity census. The adjacent JSON preserves the complete inventory, per-source hashes and method AST hashes.

Compared all 10,617 entries of the earlier final-applicability input snapshot: none is missing. Only the three new-test source files differ beyond the two proof/comment and six Rosetta changes already reviewed by the prior final acceptance. The prior acceptance's 874 results are an applicable baseline, subject to the present proof integration delta. No source or script bytes changed. The lead's native applicability record independently reports matching 154 repository inputs and 12 tools; I read that record, but do not claim to have independently rehashed those tool binaries in this turn. Native assurance and F1 semantic acceptance remain separate from this regression review.

The new documentation does not introduce a test dependency. Actual test document reads remain limited to `rosetta/README.md` and the advisory/bounded-library policy fixture directories. All are unchanged. Capacity-document references are comments. The new Gemini evidence packet, public language/assurance/status wording, roadmap and proof-iteration-efficiency additions are neither test fixtures nor script/generator inputs. They require no extra regression refresh.

## Provisional smallest old-test refresh

The two source-policy scans read every production Lean file. Seven platform fixtures copy the complete proof tree and invoke real preparation/auditing code with mocked external tools; their changed inventories are actual inputs. The symlinked-TMPDIR wrapper reruns that class. These are the provisional **10 affected old identities**:

- `test_lean_source.CompilerSourcePolicyTests.test_include_str_is_confined_to_the_source_bindings`
- `test_lean_source.CompilerSourcePolicyTests.test_only_audit_roots_use_legacy_full_imports`
- `test_platforms.InstallationEnvironmentTests.test_symlinked_tmpdir_preserves_platform_setup_and_routing`
- `test_platforms.PlatformIsolationTests.test_cached_build_log_cannot_replace_fresh_lean_audit`
- `test_platforms.PlatformIsolationTests.test_concurrent_different_host_setups_do_not_collide`
- `test_platforms.PlatformIsolationTests.test_each_host_setup_preserves_other_hosts_and_shared_inputs`
- `test_platforms.PlatformIsolationTests.test_failed_proof_invalidates_only_its_host_evidence`
- `test_platforms.PlatformIsolationTests.test_lean_auto_and_explicit_resources_are_recorded_and_isolated`
- `test_platforms.PlatformIsolationTests.test_lean_full_and_clean_modes_record_their_actual_checks`
- `test_platforms.PlatformIsolationTests.test_legacy_archives_are_read_only_inputs`

Together with the five new identities, they are saved as a plain JSON array in `tmp/466-final-test-selectors.json` for the lead's stable managed run. Existing generator-only source-policy methods, certificate/binding fixtures and independent native Lean fixtures read unchanged concrete inputs, so the prior blanket 25-selector refresh is unnecessary on the presently expected delta.

The import closures of `ComposeSourceCandidate` (884 modules), `ComposeSourceChecks` (918), `OutputSourceBridge` (48) and `ProcedureNameSourceChecks` (562) currently have no changed member relative to `d5ad252c38`. The new F1 modules were still untracked and not integrated during this check. **Repeat the closure and concrete fixture-dependency comparison after final integration**, including `Silver.lean`, Audit/AxiomAudit and generator/Lake/toolchain changes. Any new affected identity must join the selection. In particular, an Audit change would affect the independent private-axiom fixture. This minimum is conditional, not a final assurance judgment.

If the expected delta holds, the final disjoint regression composition will be **864 retained prior successes + 10 refreshed old identities + 5 new identities = 879**. The 864 retain 832 original-run successes and 32 prior repair successes; the new ten replace ten results within the prior 25-test repair group. Do not claim this composition accepted before the stable successful run and final verification.

## Failed development run retained

Independently read managed run `20261203T221650-6c42c5a91313`. Its exact five selectors and five logged identities agree; every unittest case reports `ok`, with `Ran 5 tests in 27.426s`, `OK`. The managed terminal event records **failure**, duration 35.146880733 seconds, error `RuntimeError: declared run inputs changed during execution`. This is useful development evidence and is excluded from accepted coverage. Its settings record one requested/actual worker, eight automatic available workers and CPU affinity `[0]`. The lead's documented direct parent observation is 16,777,216-byte soft stack; I attempted `/proc/1116089/limits` after exit and therefore make no direct live stack observation. The retained packet accurately distinguishes these facts.

Closing work: freeze repaired proof/test/tooling inputs; review the final graph and any additional affected fixtures; run the final exact selectors successfully at the documented 16-MiB stack; verify terminal outcome, logged identity set, no skips/failures/errors, captured relevant input hashes and actual allocation/settings; then recheck unchanged retained dependencies against final delivery. The complete Lean/source/module/axiom checkpoint and separate critical F1 review remain mandatory and outside this bounded source/test-composition verdict.


## Integrated-proof and planned-endpoint precheck — December 3, 2026

Resumed the read-only review at the final validation owner's request. Inspected actual integrated commit `fa5734803e` and the exact planned endpoint preview `tmp/472-delivery/candidate-preview/proof/Silver/ScalarExpressionCurrentSourceEndpoints.lean`, SHA-256 `73b5aef3bf766af201e5ea412b1789398946312a12bb87f51151e5e48e29a9c4`. The preview adds the closed SourceBridge and Integer NativeSourceChecks conjuncts and witnesses to SingleSourceChecks and changes its documentation; it changes no import.

**No additional selectors are required for this exact delta.** The existing 15-selector file was not modified. The integrated changes are confined to ten production Lean paths: ScalarCallLocalProcedure; ScalarControlPackageOutputAssignments, RoutineSource, Start and StartLocality; ScalarExpressionCurrentSourceEndpoints; and ScalarOutputPrefixAssignments, ClosedAssignments, ReadScope and ReadSource. Their exact hashes and all planned final proof-source hashes are retained in the adjacent JSON.

Recomputed all four concrete source-policy closures with the preview substituted: ComposeSourceCandidate has 884 modules, ComposeSourceChecks 918, OutputSourceBridge 48 and ProcedureNameSourceChecks 562. None contains any changed/new module. Their concrete byte hashes are retained in the JSON, so their prior successful test results remain applicable. Audit/AxiomAudit, Silver.lean, generator, Lake configuration, Lean toolchain, source-binding providers and the named independent native Lean fixture chain remain unchanged relative to the accepted native/proof snapshot. The production module additions are consumed only by the already-selected whole-tree policy/platform fixtures among older regression methods; no new test reads these module names directly. The planned endpoint is similarly outside the unchanged independent fixture paths.

Independently repeated the alias/inheritance census: 65 files, 89 classes and 879 distinct test identities. Its identity set and all 65 test-source hashes exactly equal the preliminary reviewed snapshot. Git comparison confirms no source, script, sample, catalogue, audit, generator or toolchain/configuration edit; the only test-source changes from d5ad252c38 are the three already-reviewed additions. The present three modified public assurance/review documents add no concrete test input. No test/proof/build run was launched in this resumed precheck.

The ten-old-plus-five-new selection is now established for the integrated-plus-preview source delta. Final acceptance still requires checking that the actual amended endpoint equals this preview, verifying the final successful exact-selector managed run and complete proof terminal, and comparing captured relevant inputs and actual settings to the final delivery. Tool identity and runtime artifact applicability remain part of that final evidence check; this precheck is not a terminal acceptance or an independent F1 proof verdict.


## Failed-run checkpoint — December 4, 2026 (historical; superseded below)

**At this checkpoint, regression acceptance remained pending.** Actual commit `b8d8e0472768dcfe0b90f76d183532f07136c3e7` exactly matches all prechecked planned proof-source hashes, including the endpoint amendment. The final 879-identity inventory still has a disjoint expected composition of 864 retained successes and 15 fresh identities, with no additional affected selector found.

Complete Lean run `20261204T000127-b21bb6ba0e1c` terminated successfully at 00:02:50.133943 UTC, managed duration 76.460607464 seconds. Its manifest records complete incremental scope, eight workers/eight threads, all 2,521 modules, and a passed audit of 260,567 declarations. Independently rehashed all 2,631 recorded source inputs, 2,523 workspace inputs and two tool binaries: no mismatches or missing inputs. The manifest log hash matches the retained log. This is terminal/input readback; the separate critical review assesses F1's proof argument.

Independently rehashed the final native comparison's 154 repository inputs and 12 selected tool binaries: all agree. The comparison retains the original successful native run and its already-reviewed checkout-local generated/settings differences; no new native proof run is claimed.

Stable final15 attempt `20261204T000259-3fbf5580551a` terminated **failed** at 00:06:51.709716 UTC, managed duration 226.795451180 seconds. Its exact 15 command selectors equal the requested selection and its log covers exactly those 15 root identities. Twelve identities pass, including all five additions. Three distinct identities fail: the symlinked-TMPDIR wrapper, concurrent-host setup, and each-host setup; the latter has three host subtest failures, yielding the unittest footer's five failure records. The footer reports 15 tests in 219.830 seconds, FAILED. Platform mock setup raises Errno 28, no space left on device, under /tmp. A read-only filesystem observation after cleanup showed only 212,033,536 bytes available there, versus 526,660,612,096 bytes on the worktree filesystem.

All 2,861 prepared test inputs still match current delivery, with none missing. The retained /proc observer records managed parent PID 1132914 and unittest child 1132927 at a 16,777,216-byte soft stack, unlimited hard stack and CPUs 0–7, plus native/compiler descendants and platform workers. The initial 8-MiB launcher sample occurs before its explicit stack adjustment and exec; it is not the dev.py/unittest setting. Compiler subprocesses sometimes increase their own stack to 64 MiB and CVC5 records unlimited; no uniform descendant-stack claim is made. The observations contain 427 process/state records over 400 distinct PIDs, sampled at 0.5 seconds; very short-lived children can escape sampling. The reviewer read these preserved observations after execution and did not directly sample live processes.

The failed attempt remains failed and is excluded from the final accepted composition. The validation owner is replacing the same 15 selectors at 16 MiB with TMPDIR on the roomy host-backed filesystem, with no source/test/script/Lean change. Final acceptance awaits that replacement's terminal success and final input/settings reconciliation.


## Successful final acceptance — December 4, 2026

Replacement managed run `20261204T000918-522eb80993d1` terminated **successfully** at `2026-12-04T00:16:27.011111+00:00`, managed duration **423.106936378 seconds**. Its unittest footer reports **15 tests in 415.563 seconds, OK**. Independently compared the requested selector JSON, all 15 command selectors and all 15 logged root identities: they agree exactly, with every case `ok`, no duplicate/extra/missing identity and no skip, failure or error. Failure metadata is empty. All five new identities pass, including the three full compile/report-audit/build/run fixtures; their source review and exact diagnostic/runtime expectations remain as recorded above.

All **2,861 captured test inputs** match the final delivery byte for byte, with none missing. Every current proof-source hash equals the prechecked integrated-plus-endpoint plan, and all 65 test-source hashes equal the reviewed 879-identity snapshot. The only tracked working-tree changes during this readback are public assurance/review documentation, which no concrete test or generator reads. The 10,617-entry prior applicability snapshot has no missing input and only the already-classified 16 changed paths: two previously accepted proof/comment deltas, five modified F1 proof paths, six previously accepted Rosetta paths and three reviewed test files. The five added F1 modules are included in the fresh whole-tree policy/platform tests. No retained concrete fixture, native source, script, sample, catalogue or relevant tool input gained an unreviewed change.

The run used **eight automatic/actual workers** and CPU affinity **0–7**. At `2026-12-04T00:11:03.639707+00:00`, this reviewer directly read `/proc` for managed parent PID **1135282** and unittest child **1135289**: both had a **16,777,216-byte soft stack**, unlimited hard stack and affinity 0–7. Both processes' actual environments set `TMPDIR`, `TEMP` and `TMP` to `/home/canto/src/github.com/berkeleynerd/silver/tmp/466-test-gxhhowky`. The independently retained direct sample is in the adjacent JSON. The validation owner's 0.5-second observer corroborates those settings through the run, with 857 samples; its process record distinguishes the launcher's initial stack from the adjusted dev.py/unittest stack and preserves descendant variations. The successful outer observer return code is zero. This is direct live evidence for the named parent/child and retained sampling evidence for other observed descendants; it does not claim that every short-lived process was sampled.

Moving temporary fixtures from the exhausted /tmp overlay to the roomy host-backed directory changes ordinary per-run temporary paths without changing governed source, proof, fixture, compiler or prover configuration. The location-sensitive platform and symlink fixtures are among the refreshed identities. The successful replacement therefore closes the filesystem failure without invalidating unrelated retained results. The earlier failed15 is excluded from the accepted composition despite its 12 passing identities.

The accepted composition is complete and disjoint:

| Successful evidence basis | Run | Accepted final identities |
| --- | --- | ---: |
| Retained original successes | `20261202T131914-f4affa55c834` (full command remains failed) | 832 |
| Retained initializer repair | `20261203T003033-ab0362873591` | 1 |
| Retained counted-bound controls | `20261203T003049-7272da2061bc` | 4 |
| Applicable retained source/audit results | `20261203T155436-cce31f307344` (15 of its 25 identities retained) | 15 |
| Retained final Rosetta results | `20261203T160115-90e6b1ca9f27` | 12 |
| Fresh final whole-tree/platform and new regression results | `20261204T000918-522eb80993d1` | 15 |
| **Total** | **864 retained + 15 fresh** | **879** |

The adjacent JSON enumerates the full inventory and each retained/fresh partition. The 10 affected old identities are replaced, not counted twice; the five new identities extend the original accepted 874 to 879. No required identity remains uncovered or failing and no additional affected identity was found. This closes the regression/sample result-composition requirement under development.md on the inspected Linux x86_64 inputs. It is neither a newly successful full-suite command nor a native macOS claim. The complete final Lean/source/module/axiom result and retained native proof remain separate assurance evidence; this test verdict alone does not establish F1's semantic proof argument or authorize a merge.

Final accepted native.log SHA-256: `446543b7cddb09bd447b8bde3db3472590022a5d05303428169545ea2e534006`.

Final accepted events.jsonl SHA-256: `b60b5c1aa122c609b370adaa7cca990896f3098705d3daf78844fc435003979b`.
