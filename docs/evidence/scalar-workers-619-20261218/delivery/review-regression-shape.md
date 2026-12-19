# Independent regression applicability review for the #617 and #620 output shape repair

**High priority, open coverage gap of 17 methods.** The parent `ca2928d74ecdef38e07fa70d57238d3f7bbb7e51` has a completed 152-method repair run. On `225b10334be832597c8603ca6a8d547a2bd0c88c`, rerun the following exact selection through the managed test runner with the final proof files, the applicable Linux x86_64 installation and settings, 65,536 KiB stack and isolated temporary directories.

```text
-- -k test_platforms.PlatformIsolationTests -k test_symlinked_tmpdir_preserves_platform_setup_and_routing -k test_include_str_is_confined_to_the_source_bindings -k test_only_audit_roots_use_legacy_full_imports -k test_compose_candidate_has_no_authoritative_source_dependencies -k test_compose_source_checks_retain_authoritative_dependencies
```

The sorted full IDs with a trailing LF per ID have SHA-256 `ec32b8adb43339a515135d5caee7b81e34ae2c88198239c38dcd994634bf3675`. The following partition extends the [slot review](review-regression-slot.md) and its linked prior reviews. Credit is conditional on full coverage and successful outcomes as required by `development.md` lines 350–363.

| Scope | Managed test run | Selected | Credit if complete |
| --- | --- | ---: | ---: |
| R at `611deced9914` | `20261219T003553-4f38b8587964`, still active | 1,134 | 856 |
| C at `13099d3d1731` | `20261219T004802-8a2e9a4b62e4`, passed | 138 | 124 |
| D at `319418619870` | `20261219T011114-739c83532469`, passed | 21 | 2 |
| F at `ca2928d74ecd` | `20261219T022614-175bb598ef17`, passed | 152 | 137 |
| Q at `225b10334be8` | New shape selection, pending | 17 | 17 |
| Distinct final IDs | | | **1,136** |

I parsed the 79 discovery files on Q without importing them. The 1,093 directly defined methods and 43 inherited invocations reproduce the earlier 1,136 IDs and canonical map digest `e77e3241642737d626077ea8370f5628f3d36cfc5fc36d4f6075bcf5f3e76c24`. I checked C, D and F filters against actual passed IDs and verified their referenced regression evidence hashes. F's unqualified OK covers 152 tests in 447.436 s, two workers on CPUs 2 and 6. F and the slot build receipts agree on tools, build, native inputs, binaries and revision. Q supersedes 15 F methods and two R methods. The remaining F and R sorted-ID digests are respectively `bf8202850d3ad915fc5f678055378ae1ad935e5ac88567493254326268d63c33` and `34588ec9eda57ce9de1ed22f0e721c1a778bc44b9a269d3ae72e002677a34a6d`.

## Input comparison and dependencies

The entire parent-to-Q delta is in `proof/Silver/ReviewedOutputShape.lean`, SHA-256 from `8d445228c442f157d55ec1951874e2df8e92aa1adb45b0f922ecb78bdc32662f` to `8d937d0853434b97403fdd4ccb0f4cfccbd09292aede6175ba143b9a2e900224`. I checked both hunks in `outputImplementationPart12`. They insert 1,319 tokens for Scalar_Signatures, Scalar_Actions and Inspect_Scalar_Tasks and 20 tokens dispatching to Inspect_Scalar_Tasks for a count of three. Surrounding tokens are unchanged. Neither the imports nor the original Ada bytes change. R and F both captured the former Lean digest.

* Twelve PlatformIsolationTests copy the production Lean tree in shared setup. The symlinked TMPDIR test runs that class in a subprocess. Count this as one further discovered method. The other three installation tests use isolated installation inputs and are unaffected.
* Two whole-tree policy scans read the changed file. Using the complete file contents and the import syntax of `tests/test_lean_source.py:167–182`, I traced all four production closures on Q. ComposeSourceCandidate (925) reaches ReviewedOutputShape via ComposeExpressionSourceCandidate and scans module text. ComposeSourceChecks (965) reaches it via ComposeArrayTypeSourceCandidate and also checks the OutputSourceBridge closure (48), which imports it directly. Both methods read the edited file. The third method's ProcedureNameSourceChecks closure (585) omits it.
* The legacy private-axiom test reads the unchanged Audit and AxiomAudit files and supplies synthetic import leaves. The native certificate, generated output chunks and Lean evidence tests use their own fixture modules or unchanged bindings, sources and generator. No other shared fixture, Ada unit, test, tool, sample or replay input changes here.

**Provenance and next steps.** The successful parent build `20261219T014302-9d45cb16eed3` recorded 2,770 inputs with no Lean modules. It remains applicable if the unchanged native inputs, tools and binaries match. Keep F at the parent. Bind Q's test receipt to the actual new revision, changed file digest, command, worker reservation and affinity. The new `shape-tests.py` pins the 17-ID selection and `shape-reconcile.py` uses the partition above. In `shape-verify-native.py` the build stays at the parent and the planned full proof is bound to Q. Check the actual commands, revisions, exact native inputs and retained reports when available.

Finish R and reconcile all terminal receipts against the inventory. Rerun any failed, skipped, uncovered or newly affected method and its affected dependents. Preserve failures and reassess any further delta. If applicability or coverage cannot be established, rerun the complete suite. This Lean change alone gives no reason to restart R. The failure at `OutputSourceBridge.lean:130` in `source-1.log` remains a separate correspondence issue requiring successful Lean verification. Test reuse supplies no evidence of its discharge. The complete native audit, full-domain proofs, original-source correspondence and bounded observations remain separate requirements.

Reviewer selected by the lead as GPT-6.3 Astra, Extra High. Runtime model and effort were not separately exposed. Token and cost metering unavailable. Inspection only on Linux x86_64, CPU 2 affinity and nice 19. Reviewer native validation time was zero.
Review elapsed from 03:31:03 to 03:33:33 UTC on 2026-12-19.
