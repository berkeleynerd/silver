# Silver #420 Linux regression applicability review

Reviewed on 2026-12-17 for draft PR #593. The complete managed run `20261217T013357-fbe9e75abf58` started from `06744235e439f6bb3cb456a89de900937b92a49f`. The repairs in the published draft are pinned at `b2dcdda59d0093219633ef5b65d05cb4cc09adf4`. The proof and documentation review covers `b480d99d1cd1b22412b75281999c23faaa9199a0` through `83dd73d4c2c796979713ede2c07409022ba52fe7` and `e29c5d2de1b771ab5671bfe09534f360dcd67260`. The inventory identifies 1,115 unittest methods at the full-run pin and 1,116 at every subsequent reviewed pin. The single addition exercises three unexpected worker-owned ALI row forms in both the SPARK and Python auditors.

The Oracle requires independent assurance for every admitted program and exact source correspondence. `development.md` at both regression pins permits the reuse of completed test results after review of the entire inventory and all changed inputs. Both pins require a 64 MiB Linux stack, which the launch logs record. Complete native proof and Lean source-correspondence evidence remain separate requirements.

## Native and Python rerun

The following selectors cover 56 methods. The inventory file records exactly which methods each selector group matches.

```text
-k test_periodic_audit.
-k test_static_task_audit.
-k test_static_task_evidence.
-k test_static_task_execution.
-k test_samples.SupportedSampleTests.test_manifest_protected_samples
```

- `static_task_ali` now removes just the designated worker's periodic direct-call row from the general graph census and rejects a worker-owned `EK_GLOBALS` row in Main. The accepted and altered ALI replays cover both phases and include direct calls into the Python checker. `test_periodic_audit` also audits complete recorded report directories, including the accepted original applications and negative controls.
- `why_check` now requires canonical decimal IDs. The checker uses this function for worker postconditions, worker body checks, protected actions and the singleton, with or without periodic timing. The whole static-task audit module exercises older worker and entry reports and the corresponding altered fixture controls. The execution module compiles and audits genuine indexed reports for periodic, ordinary and entry workers, including the multiline and deep Why work orders. The execution and ALI file selectors also cover some adjacent native-only controls so the operational selection is straightforward to reproduce.
- `SupportedSampleTests.test_manifest_protected_samples` calls the shared `check_static_task_execution` helper for persistent applications and thus reaches changed code for the periodic, untimed and entry samples. Finite protected samples in the same method retain their independent protected-package audit. The separate finite sample method calls `audit_reports` without `static_task_sources`. Its sample sources, catalogue, manifest, compiler route and evidence branch are unchanged. It checks that each reference file exists and has a fragment, so documentation content edits do not alter that check.
- The checker functions are reached from `audit_reports` only when supplied `static_task_sources`. General proof, image, finite protected application and selected-runtime callers use other policy paths. The development runner imports `PROOF_OPTIONS` and `audit_sources`, and provenance imports common errors, tokenization and options. Those definitions and code paths are unchanged. `test_dev_runs` and `test_proof_provenance` construct their own checker-file fixtures when exercising the input hash. The test runner still captures the actual new checker hash when running each selected portion.
- `tests/periodic_fixtures.py` replays `records.json` and identified compressed blobs, whose paths and contents are unchanged. The new packet files include `cases.json`, documentation and an independent timing-observation tool. The regression does not use these additions as replay input. `test_static_task_inventory` and `test_static_task_reports` use unchanged raw periodic fixtures with SPARK probes and do not invoke the changed Python policy. `test_static_task_driver` imports unchanged constants and constructors from the two fixture-bearing test modules and runs its own Ada driver against original untimed/entry reports. The new test method does not modify any imported object or setup used by that driver.
- The production SPARK sources, project definitions, generated runtime payload sources, samples and sample manifest, catalogue and Rosetta inputs are identical between the three reviewed commits. Ordinary admission, build, proof, execution and catalogue tests therefore retain the same routes. The review confirmed that the two native build receipts select identical tool executable hashes and version output after resolving the relocated GNATprove solver path strings. The cross-worktree binary hashes differ alongside `silver_build.ads` and `silver_image_config.ads`, whose contents match after worktree path normalization. The Alire settings file also records the relocated directories and a different index update timestamp. The remaining settings and toolchain locks agree. The full regression's two-CPU affinity and the selected native rerun's one-CPU affinity are recorded separately. Both are within the same managed eight-CPU host allocation and use the same 64 MiB stack and pinned native proof configuration.

## Lean and platform rerun

The first two selectors cover 33 methods that include production proof tree consumers. The other two cover seven native tool tests. The eighth native Lean retry is covered by `test_lean_source.`.

```text
-k test_lean_source.
-k test_platforms.
-k test_lean_modules.
-k test_lean_evidence.LeanNative
```

- `CompilerSourcePolicyTests.test_include_str_is_confined_to_the_source_bindings` and `test_only_audit_roots_use_legacy_full_imports` scan the working proof tree. At `b480d99d1c`, `proof/Silver.lean` also changes, and the newly imported periodic proof files enter that tree. `PlatformIsolationTests` copies every checked-in Lean source and runs development and Lean setup on the copied project. `InstallationEnvironmentTests.test_symlinked_tmpdir_preserves_platform_setup_and_routing` invokes the same fixture class in a subprocess, so the full `test_platforms.` selector covers this transitive use. The `test_lean_source.` selector includes nearby source-policy controls that only examine unchanged generators, underlying Ada source bindings or their fixtures.
- The unchanged Lean module/cache fixture tests use controlled copies or synthetic leaf modules and pinned executables. The full run recorded four `test_lean_evidence.LeanNative` skips, three `test_lean_modules.` skips and one `test_lean_source.NativeCertificateTests` skip because its validation worktree lacks a pinned Lean tool installation. All eight passed in the pinned-tool follow-up. Any additional non-pass in the full suite requires an exact successful repair selection.
- The post-draft changes reviewed at `b480d99d1c` are `proof/Silver.lean`, `PeriodicDelivery.lean`, `PeriodicReferences.lean`, `StaticTaskDelivery.lean`, `StaticTaskProjection.lean`, `docs/assurance.md`, and `docs/periodic-workers.md`. They do not change the native or Python rerun inputs. The Lean tree methods still require fresh passes at the final revision. The reconciliation command accepts a later Lean and proof-doc extension only when explicitly requested after review, and checks that no other paths changed. Source or fixture changes beyond the reviewed scope require another dependency review before using composition.
- `83dd73d4c2` changes `ReviewedOutputShape.lean`, `StaticTaskInspectChecks.lean`, `StaticTaskInspectSource.lean` and `StaticTaskPhysical.lean`. These changes connect physical task inspection to the periodic source contract. `e29c5d2de1` adds `PeriodicWitness.lean`, updates `PeriodicDelivery.lean` and `StaticTaskProjection.lean`, and documents the witness scans and scope in `docs/assurance.md` and `docs/periodic-workers.md`. Both documentation paths are outside the test fixtures and are absent from the test and sample dependencies. The two proof changes leave the production Ada, tests, Python checker, catalogue, samples, native settings and Rosetta inputs identical to `b2dcdda59d`.
- The 33 methods in `test_lean_source.` and `test_platforms.` are selected again at `e29c5d2de1` because their groups scan the production proof tree, trace import closure or copy the project into fixture workspaces. This also refreshes the previously skipped native certificate method. The seven methods in `test_lean_modules.` and `test_lean_evidence.LeanNative` can retain their successes from `83dd73d4c2`. Their proofs are synthesized or read from unchanged audit roots, code generators, source bindings, Lake configuration and toolchain pin. The seven do not load the changed production modules, even when their fixtures exercise transitive imports or the native Lake build. The 56 native/Python passes at `b2dcdda59d` remain applicable after both proof changes.

## Terminal evidence

The individual receipts remain the records of what each invocation actually ran. The independent follow-up was assigned at Sol Extra High and used read-only inspection of Git objects and managed journals on Linux x86_64. The receipt checks ran under CPU 7 without launching validation. The baseline log was still active, with the eight documented native Lean skips and no recorded failure or error. The `b2dcdda59d` rerun `20261217T015500-e9bc2607b0c5` passed all 56 methods on CPU 6 with one worker. The pinned Lean rerun `20261217T020618-092b2ccdd80c` passed all 40 methods at `83dd73d4c2` on CPUs 6–7 with two workers. Both records show a 64 MiB stack. The Lean 4.34.1 receipt also records the compiler and Lake hashes before and after the run. The final join still requires the terminal baseline and final 33-method witness receipts.

`regression-reconcile.py` compares the terminal managed journals and wrapper logs, checks method identities against the source-derived inventory, and requires fresh passes for every affected or non-passing method. It verifies the current files and the original Git blobs for reviewed proof changes made after an earlier receipt, the managed input fingerprints, the before/after executable hashes, the related native builds and tool identities, fixture bytes and CPU reservations. The original result retains its actual outcome and skips. The joined output reports fresh methods and successful reused methods separately. It fails if a run is incomplete, its inventory differs, its settings are outside review, or any required method remains uncovered.

After those receipts finish, run the read-only reconciliation from the checkout. The script prints a JSON result for the existing validation record.

```sh
python3 -B tmp/clock-coordination-420/regression-reconcile.py \
  --reviewed-lean-extension \
  --final-tree tmp/clock-stage-420 \
  --build-log tmp/clock-coordination-420/affected-build.log \
  --rerun tmp/clock-coordination-420/affected-tests.log tmp/clock-coordination-420/affected-tests.exit \
  --rerun tmp/clock-coordination-420/affected-lean.log tmp/clock-coordination-420/affected-lean.exit \
  --rerun tmp/clock-coordination-420/witness-regression.log tmp/clock-coordination-420/witness-regression.exit
```

## Terminal disposition, 2026-12-17 05:25 UTC

The independent Sol Extra High review verified the Linux x86_64 regression and sample checkpoint at `e29c5d2de1b771ab5671bfe09534f360dcd67260`. The read-only terminal audit ran on CPU 4. Reconciliation reproduced `regression-final.json` exactly using the original absolute receipt paths. The saved JSON SHA-256 is `cb99ef334ebc083260820a8fbd3bb7d5cb04adbc05b7f6d8923eab7c0326b1e6`. An independent census of the four managed logs agreed with the final method lists, exit status and terminal journal outcomes.

| Managed test run | Source revision | Workers and CPU affinity | Terminal method results |
| --- | --- | --- | --- |
| `20261217T013357-fbe9e75abf58` | `06744235e4` | 2 on CPUs 2–3 | 1,107 passed and 8 skipped out of 1,115 |
| `20261217T015500-e9bc2607b0c5` | `b2dcdda59d` | 1 on CPU 6 | All 56 passed, including the new ALI control |
| `20261217T020618-092b2ccdd80c` | `83dd73d4c2` | 2 on CPUs 6–7 | All 40 passed, including seven pinned Lean fixture results retained for delivery |
| `20261217T022658-e5749e29a32b` | `e29c5d2de1` | 1 on CPU 7 | All 33 Lean source and platform methods passed |

All four runs used the required 64 MiB stack. The two native builds selected the same twelve tool executable identities after worktree relocation. The selected runs preserved the same 649 checked fixture files. Both Lean reruns used the same pinned Lean and Lake executables. The final source delta and current file hashes match the dependency review above. The full run finished at 05:23:20 UTC with exactly the eight documented native Lean skips. Four `test_lean_evidence.LeanNative` methods and three `test_lean_modules.` methods have successful `83dd73d4c2` receipts. The remaining skip, `test_generated_certificates_and_witnesses_remain_kernel_checked`, has a successful final-revision receipt. The sole method absent from the baseline, `test_periodic_unexpected_worker_rows`, passed in the 56-method repair. The added and changed checks, the protected samples, and all affected Lean source and platform methods have the required receipts.

The final 1,116-method inventory has 1,020 applicable baseline passes and 96 fresh passes. The three selected runs contribute 56 at the checker repair, seven applicable pinned-tool fixture passes at the source-proof revision, and 33 at the final proof revision. Every required method is covered by a pass. This disposition records the composed regression and sample result under `development.md`. The complete native proof and Lean/source-correspondence checkpoints have their own evidence.
