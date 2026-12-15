# Independent regression scope review for #417 and draft #513

**Keep the running suite and compose only after completion.** This is a pre-review of `aff6ab568e6cc65bea8f697f4c53b7df8ec2d25f` through `14c5b2dbe718801a611c48fb751d9750d18e9bd6` and fixture repair `245c444ac1324d1faa774382168f13f96cad4ee9`. Final acceptance remains open.

I found a shared fixture regression at `14c5b2dbe7`. Two classes borrow `LibraryPackageTests.compile` without inheriting its new `self.audit_package` method. Three native tests reach that call. The lead reproduced the missing attribute in `20261213T013633-632e84665e17` and moved the audit into a module function at `245c444ac1`, preserving the six-unit assertion and both corruption controls. The reproducer passed in the ongoing repair batch. Keep the failed record.

## Proposed inventory

Static enumeration of 70 modules, including inherited methods, yields 983 base and 984 delivery IDs. The only addition is the protected reader advisory test. The following rows are disjoint after assigning the 33 library tests to their latest repair run.

| IDs | Linux x86-64 record or remaining selector | Scope |
| ---: | --- | --- |
| 785 | `20261213T010956-99a115cc9db2`, active | Remaining successful base IDs, subject to final reconciliation. The counted-procedure case passed with the 64 MiB stack. |
| 147 | `20261213T013232-3a09a7872581`, all 180 passed | 82 evidence, 9 operator, 16 procedure runtime report, 38 protected report, package-state and tutorial methods. |
| 38 | `20261213T013835-a2ad5be8e9e0`, active | `-k test_library_packages -k PackageExpressionFunctionTests -k PackageInitializerCallTests` |
| 2 | `-p test_samples.py -k test_manifest_samples -k test_manifest_protected_samples` | Rerun both complete methods. The 97 ordinary samples include three packages. Three protected samples also exercise package witnesses. |
| 12 | `20261213T012915-ed8b612df76f`, all passed | `-p test_rosetta.py` on the staged assessment. Refresh after #515 promotion. |

## Applicability

* All 3,279 tracked inputs in each prepared test record matched Git blobs at the base, `14c5b2dbe7` and Rosetta `2154f72da6` respectively. The two compiler-backed records differ in `scripts/check_evidence.py`, `tests/test_evidence.py`, `tests/test_library_packages.py`, `rosetta/coverage.json`, two generated specs and the executable. Only the package fixture changed again for the 38-test run.
* Builds `20261213T010922-0cd706001bb2` and `20261213T013008-8834923e5080` have the same 12 tool hashes and root-normalized versions. The Alire community index differs by 30 entries and update settings. The project lock, source, project configuration and generated library bytes agree. Generated build/image specs agree after substituting the checkout root. The path-bound binaries differ (`2d639cdd…` and `5447b63a…`). Build `20261213T013807-65ac74719b94` retained the latter with the final auditor. The full and repair jobs used one worker each on CPUs 6 and 5 respectively, with 65,536 KiB soft stacks. Preserve the logs, including the full run’s private temporary-directory and Git registry checks.
* The compiler advisory expansion is unit-specific. For non-package applications the required runtime witnesses still use string owners, exact singleton logical locations, URI, integer coordinates, classification and multiplicity. The new lookup is equivalent on those JSON records. The 64-leaf maximum-expression test takes this route. Reuse its success if obtained. The changed package fixture in `test_evidence.py` is shared with the covered operator tests. Other fixture users borrow unchanged helpers. The native compiler does not invoke the Python auditor.
* Ordinary documentation edits require consistency checks. The runner omits `docs/tutorial.md` despite one test extracting two lessons. Recheck that method if the markers or extracted bytes change. All 100 manifest references require `language.md` to exist. For #515, update coverage, assessor description and rendered pages, check stage positions and repeat the 12 Rosetta tests. Only `test_rosetta.py` consumes real coverage. The runner controls in `test_dev_runs.py` use synthetic fixtures. A Rosetta-only promotion leaves native and Lean proof inputs unchanged.

Before acceptance, reconcile final discovery against every recorded ID and subtest failure, skip, error and completion status. Rerun every failed or newly affected test. Repeat the full suite if completion or applicability cannot be established. The Python auditor changes require complete current native and Lean audits independently.

2026-12-13 UTC. The lead selected GPT-6.3 Astra Extra High. The runtime identifies the GPT-6 family only. Exact live variant, effort, token and cost data were unavailable. Observed review time was at least 297 seconds from 01:35:17 to 01:40:14. I ran no tests, builds or proofs.
