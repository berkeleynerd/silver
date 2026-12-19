# Independent regression applicability review for #615 and #620

**Open coverage gap.** The two running suites alone miss changed Lean inputs. Rerun these selections together through the managed test runner on the final proof tree, including the final audit imports, with the pinned Lean tools installed.

```text
-- -k test_platforms -k test_include_str_is_confined_to_the_source_bindings -k test_only_audit_roots_use_legacy_full_imports -k test_legacy_audits_reject_private_axiom_behind_module_import
```

This selects 19 methods, including three inexpensive unaffected installation tests. With that selection, **979 retained + 138 repair + 19 final = 1,136** distinct final methods, conditional on complete successful results for each credited method and stable applicable inputs. The two existing logs were still partial when reviewed. No builds or tests were run by the reviewer. The lead is reconciling the terminal journals, complete test IDs and outcomes, manifests, installed inputs and fixture digests. Rerun any other failed, skipped or uncovered required method, including affected dependents. Preserve failed runs as failed. If the applicability or coverage question cannot be resolved, follow the full rerun provision in `development.md`. Complete proof and correspondence checks remain separate.

## Inputs and method inventory

| Label | Fixed Git object | Managed run or scope |
| --- | --- | --- |
| R | `611deced9914e29709e95632e06ab0d2d6abc8d9` | `20261219T003553-4f38b8587964`, unfiltered discovery, Linux x86_64, stack 65536 KiB, 2 workers on CPUs 3 and 7 |
| C | `13099d3d17317f407888353a2a054878990db9a2` | `20261219T004802-8a2e9a4b62e4`, filtered discovery, same platform and stack, 1 worker on CPU 6 |
| S | `58a89bc225d93a954f4306ed22d1230a72455ef3` | Staged input comparison only |

I enumerated the fixed Git sources by Python AST without importing the suites. All three have 79 discovery files and 106 test classes. R has 1,091 directly defined methods and 43 inherited invocations. C and S have 1,093 directly defined methods and the same 43 inherited invocations. The five subclasses add 2 and 3 inherited methods in each of `test_image_reports` and `test_operator_reports`, plus 33 in `test_protected_reports.NativeProtectedReports`. No discovery hook, other imported test class or dynamic addition alters this inventory. SHA-256 of sorted module.class.method IDs with one trailing LF per ID is `a8eb578ff0837abdee9eff94c3c02961aef8283f272407cf7e2a2dbbfd1917ac` for R and `abf3c32bd9ea298e11445b13037cc802fc191c02bf5d49c1051da9b91c142dd6` for C/S. Count each method once, including methods with multiple subtests. Verbose unittest sometimes puts the docstring or test output between the ID and result.

The recorded C command applies six ORed substring filters to full IDs, selecting the 138 methods detailed below. The recorded patterns are `test_scalar_worker`, `test_static_task`, `test_periodic`, `test_rosetta`, `test_catalogue` and `test_manifest_protected_samples`. Its selected sorted-ID digest is `985457d9d736ae5429066915e9d2e35b6db50b6d34bafbcdfd23f31690be92bf`.

| Selected classes or modules | C count |
| --- | ---: |
| Static-task audit, driver, evidence, execution, inventory, reader, reports | 19 + 1 + 22 + 16 + 22 + 15 + 13 = 108 |
| Periodic audit, scalar-worker audit, Rosetta | 7 + 6 + 12 = 25 |
| One each in boolean objects, dev runs, protected objects, samples and Silver integration | 5 |

The 138 C methods replace 136 R results and add `test_input_advisories_require_original_name_site_and_rule` and `test_scalar_worker_unused_initial_values`. Both changed bodies, `ScalarWorkerAudit.test_producer` and `StaticTaskExecutionTests.test_scalar_worker_guarded_function`, are selected. No methods disappeared.

## Dependencies and applicability

* R to S has no Ada, project, runtime, bootstrap, catalogue or sample changes. The two installation roots have different compiler and adapter digests. The three generated Ada configuration files, Alire manifest and lockfile match across the two installations after replacing each absolute checkout prefix. The bootstrap embeds those paths. This supports source and configuration applicability across the two local builds, without claiming byte-identical executables. Worker allocation changes the CPU reservation for serial unittest discovery. The selected native executions still must meet their original behavior checks and deadlines.
* The Python auditor changes are confined to Why short-name escaping for static workers, scalar input advisory matching, the return annotation and static report witness counts. The static audit route requires `static_task_sources`. C selects both scalar and ordinary/periodic callers and the protected sample manifest that delegates persistent samples to `check_static_task_execution`. The nonprotected manifest cannot take that branch. Finite protected, ordinary application and compiler audit paths bypass the changed logic. The new JSON import does not change shared sample helpers. The three #619 fixture summaries change only initialization and termination counts. All direct consumers of that packet are selected. The #616 index reference update after C is outside test inputs. Provenance and runner tests using synthetic script files do not rely on the changed implementation bytes.
* C selects all actual Rosetta refresh and render tests using `refresh.py`, `manifest.json` and `coverage.json`. The unselected developer command test writes its own synthetic Rosetta fixtures. The assessment JavaScript and checked-in generated pages need the separate planning/render review. The tests compare independent temporary renders. Sample specification links check file existence and nonempty fragments, which the prose updates preserve. C also selects `test_catalogue_is_json`. The unrelated named-array catalogue contract still sees unchanged catalogue and compiler sources.
* All 12 `PlatformIsolationTests` share a setUp that copies the production Lean tree. The symlinked TMPDIR wrapper runs that class again. The two source-policy scans read every Lean source. The legacy audit test reads the actual `Silver/Audit.lean` and creates a fixture for each import. Those 16 are affected by S or the announced final imports. Other Lean fixtures use synthetic modules or unchanged files. I traced the four import closures used by `test_lean_source` at R and S. The 925, 965, 48 and 585 modules reached respectively from ComposeSourceCandidate, ComposeSourceChecks, OutputSourceBridge and ProcedureNameSourceChecks intersect neither the 30 changed Lean paths nor the Silver or Silver.Audit roots.
* This assessment extends conditionally to the announced additions under `proof/Silver/ScalarWorker*.lean` and imports in `proof/Silver.lean` and `proof/Silver/Audit.lean`. Verify the actual final delta. Reassess additional changes, including any fixture, generator, compiler, runtime, toolchain or test edits, before crediting retained passes.

Reviewer selection was GPT-6.3 Astra, Extra High, communicated by the lead. Runtime model and effort, token usage and cost were unavailable to this subthread. Read-only inspection ran under confirmed CPU 2 affinity on Linux x86_64.
Review elapsed about 3½ minutes on 2026-12-19 UTC. Native validation time for this reviewer was zero.
