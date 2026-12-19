# Independent regression applicability review of the #619 Local_Slot repair for #615 and #620

**High priority, open coverage gap.** The [earlier scope](review-regression-scope.md) and [driver correction](review-regression-driver.md) require **133 additional methods** after this repair. Include every class using a changed fixture, including methods inherited from a Python base class or sharing a multi-main build. The installed compiler's observed binary differences do not require a full regression restart. Reuse is conditional on a completed full run, stable applicable inputs and settings, and successful outcomes for every credited method under the rule in `development.md` lines 350–363.

## Selection and credit

Run these ORed filters with the managed test runner on the rebuilt, stable Linux x86_64 inputs, stack 65,536 KiB, pinned tools and temporary directories outside Git discovery. The filters select exactly S, with no extra methods.

```text
-- -k test_current_report_body_uses_reviewed_source_policy -k test_library_reports -k NativeImageReportTests -k NativeArrayReportTests -k NativeOperatorReportTests -k ProcedureRuntimeNativeReportTests -k NativeProtectedReports -k test_report_projection -k test_static_task_reports -k test_output_integrity -k test_static_task_driver -k test_tool_failures_and_source_changes_do_not_report_success
```

Keep the planned L selection on the final proof tree. These options can be appended to the S invocation, after its existing separator.

```text
-k test_platforms -k test_legacy_audits_reject_private_axiom_behind_module_import -k test_include_str_is_confined_to_the_source_bindings -k test_only_audit_roots_use_legacy_full_imports
```

| Run | Reviewed inputs or managed run | Selected | Credit if complete |
| --- | --- | ---: | ---: |
| R | `611deced9914e29709e95632e06ab0d2d6abc8d9`, `20261219T003553-4f38b8587964`, in progress | 1,134 | 858 |
| C | `13099d3d17317f407888353a2a054878990db9a2`, `20261219T004802-8a2e9a4b62e4`, passed | 138 | 124 |
| D | `3194186198707cff23dd0164846803f8be42f21e`, `20261219T011114-739c83532469`, passed | 21 | 2 |
| S | `ca2928d74ecdef38e07fa70d57238d3f7bbb7e51`, slot repair, tests pending | 133 | 133 |
| L | Final Lean, audit and platform inputs, tests pending | 19 | 19 |
| Total distinct methods | Subject to the above conditions | | **1,136** |

S supersedes 19 D methods and 14 C methods, with the static-task driver common to all three. L is disjoint. C covers both added methods since R. All 858 remaining R methods are in test files identical to the final files. The 19-method L selection includes three cheap installation tests. For a strictly minimal L, replace `-k test_platforms` with `-k test_platforms.PlatformIsolationTests -k test_symlinked_tmpdir_preserves_platform_setup_and_routing`. That yields 16 L, 149 combined and 861 R. The table uses the planned 19.

I parsed the 79 test files independently without importing them. The 106 test classes have 1,093 defined methods and 43 inherited invocations. Sorted full IDs with a final LF after each give these SHA-256 values.

| Inventory | SHA-256 |
| --- | --- |
| All 1,136 | `abf3c32bd9ea298e11445b13037cc802fc191c02bf5d49c1051da9b91c142dd6` |
| S 133 | `f79815944d6d2a6bc9e3a70c08d180db067caad0de4ecd498d34a2393d8d8dda` |
| S and planned L 152 | `da3ef21705ea6967a38fb8a8d23ca81a6c359ce36361279f16972ef88ed33a20` |
| R credit 858 | `59dd68e118f36a809942b595dae7d917a1459134efebef660da501e6f19b5a1b` |

The method map with definitions and descriptions matches both prior receipts at `e77e3241642737d626077ea8370f5628f3d36cfc5fc36d4f6075bcf5f3e76c24`. I checked the selected C and D IDs against their receipts, referenced regression evidence digests, managed journal outcomes and unqualified OK summaries. C took 677.546 s and D 78.817 s. R showed 852 unique headers at inspection and lacked a terminal result. R uses CPUs 3 and 7, C and D CPU 6. Their stacks were 65,536 KiB.

## Why these inputs matter

* One direct source-policy method reads the actual Ada body at `tests/test_evidence.py:1172`. Other compiler advisory tests use synthetic producer locations or temporary source files. The capacity test reads the unchanged specification.
* The native library probe covers 43 library, 2 image, 3 array, 4 operator and 5 procedure-runtime methods. All eight projection tests share a build that also builds the library probe. The protected probe covers 35 native methods, including 33 inherited ones. The static-task report probe covers 13. I traced Ada context dependencies. The image-model, protected call-graph, static-task evidence, inventory and reader probes do not depend on the changed unit. The argument probe uses an explicit runtime file list. The separate Python-only evidence classes do not use these probe builds.
* The main is rebuilt with fixture-specific paths by 17 output-integrity methods, the static-task driver and the tool-failure integration method. All 19 need fresh credit. The two remaining D methods read the unchanged binding list and Lake declarations or the unchanged `EMBEDDED` byte-policy sources. The report body is an extra binding. The certificate generator's input list is unchanged.
* Lean fixture setup copies the production proof tree for 12 platform methods and the symlinked TMPDIR wrapper. Two policy scans read all Lean sources. The previously required legacy-audit import case remains in L. The four other production import closures contain 925, 965, 48 and 585 modules respectively. None reaches `StaticTaskPolicySource`, `ApplicationPolicyBodySource` or `DriverSource`. The research plan and guidance changes do not alter test inputs. The 899 replay files in stage and check agree with the C/D canonical digest `5be7054f1298c956acb4c310030ce2e385b78aa3240e6d4356cd9dd79802972d`.
* I compared the complete D-to-S delta. The only Ada changes are lines 2168–2169, joining the return type to the parameter line and adding a Static postcondition. The body still returns only Checks or the two constants defining the endpoints of Local_Witness. There is no new input restriction, replaced program source, changed report decision or suppressed obligation. I reconstructed `localCode` from the two versions of `StaticTaskPolicySource.lean` and the unchanged Duty fields and labels. The strings match the corresponding original Ada ranges exactly, from offset 119167 to 120806 before and to 120900 after, exclusive. All 30 paired `policy_text%` and `policy_chars%` ranges match one another. The 18 following ranges move by 94 and preserve every byte, as do the other rendered regions. The complete new body is 452,285 ASCII bytes. This is a review of regression dependencies and source changes. Full correspondence and native obligation discharge remain separate.
* The repair build `20261219T014302-9d45cb16eed3` passed on CPUs 2 and 6 with two workers, recompiling the report unit and relinking Silver. Of 2,770 common build input entries, only the report body changed from D. The 12 recorded tool digests match across all four builds. Generated configuration, manifest, lock and settings agree between R and S after root normalization. Lean and Lake executable bytes and the distribution marker also agree.
* I independently parsed both original ELF64 files from `before-slot` and the check installation, checked the recorded old/new hashes and compared the load segments. Silver changed at file offset 0x28 in the ELF section-table pointer and at 0x1706bc–0x1706bf, the four-byte `silver_library_reportsB` symbol. The generated GNAT binder declares that exported Version_32 at `b__silver.ads:413–414`. Its value moved from 0x66cc959e to 0x59aca775. I found no instruction reference or dynamic relocation to that word. The debug-stripped files differ at those four symbol bytes. The executable code SHA-256 is identical at `b7308420772f08175401902143125764f58df976e961bcafc556278905893e59`. The adapter is byte-identical. Installed CLI tests do not inspect this binder version or debug data. The distinct R installation remains subject to the earlier review's path and configuration comparison.

**Evidence action.** The inspected `verify-suites.py` assumes the earlier driver build, CPU 6 and an old filter set for the final run. Bind S and L reconciliation to the actual repair build and test revisions, matching commands, worker counts, masks, hashes, final filters and terminal receipts separately. Preserve any failed run as failed. Rerun every failed, skipped, uncovered or newly affected required method, including shared dependencies. Reassess later input changes. If the full inventory or applicability cannot be established, run the full suite on stable inputs. The complete native and Lean audits, original-source checks and bounded observations in both orders remain required separately. No unfinished run is credited here.

Reviewer selected by the lead as GPT-6.3 Astra, Extra High. Runtime model and effort were not separately exposed. Token and cost metering unavailable. Read-only inspection on Linux x86_64 under confirmed CPU 1 affinity, 2026-12-19 UTC. Reviewer native validation time was zero.
Review elapsed from 01:41:58 to 01:46:40 UTC.
