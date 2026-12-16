# #419 / #574 independent Linux regression applicability review

**Conditional result for PR #576, December 16, 2026.** At 03:11:59 UTC the full
regression was still running. I saw 518 distinct completed methods, all OK,
with no failure or skip in the log. This is an input and coverage review.
A completed full run, successful affected reruns, final comparison and the
separate assurance checkpoints remain outstanding.

## Inputs and prior outcomes

All paths below are relative to the primary Silver checkout. Managed receipts
are under `$GIT_COMMON_DIR/silver-runs/linux-x86_64/78cde64c3e47f2cb/runs/<id>/`
in `events.jsonl` and `native.log`. The lead's `regression.sh`, `regression.log`,
`regression-check.py`, `expected-methods.json`, `stage-tests.sh` and
`stage-repairs.log` are in `tmp/entry-coordination-419/`.

| Purpose | Exact commit and worktree | Managed result |
| --- | --- | --- |
| Regression baseline | `9fbbaa34d8a6bb5d298130b3ed8519960a0c58b6` in `tmp/entry-docs-419` | Build `20261216T023200-c06f9ad37681` passed. Unfiltered tests `20261216T023516-be866205d0d6` began on two workers, CPUs 4–5, 65,536 KiB stack, Linux x86-64, uid 1000, with verified private /tmp and isolated Git fixture registry. |
| Auditor repairs | `989b319997314d9fd11ac990819381159204813a` in `tmp/entry-stage-419` | Build `20261216T025334-3a43d25d5e21` and tests `20261216T025403-0676041e2f7a` passed. Two workers on CPUs 6–7. Launcher set 65,536 KiB, without a separate stack readback in the repair log. The managed test phase returned zero, 133 distinct named successes in 21.675 s, no skips. |
| Reviewed candidate | `25de3694f3b41c39061e9434d4565e6326bbc835` in `tmp/entry-stage-419` | Since the repair, only documentation, runtime evidence metadata and a clarification in a Lean census comment changed. The pending joint theorem in `ali-join-assessed.lean` (SHA-256 `1bb8449c5b0a71eb910a8f511c651809c98ce6dd52745b238a2e733266a801fd`) is outside this commit. Recheck the actual final diff. |

The earlier catalogue tests failed at `ca21c82e9d64088fe4ad194f97d12f8c020db29e`
(run `20261216T022706-4ee653ecc561`, CLI JSON disagreed with the catalogue)
and `72caabc08b3993d40d28e000ce2ca3578bbec39b` (run
`20261216T023055-648224016cd6`, missing `entry` and `when`). Both remain failed.
The same `test_silver.SilverIntegrationTests.test_catalogue_is_json` succeeded at
the baseline in `20261216T023224-6012049dd245`. Check its unfiltered result as well.
Run `20261216T022747-9afccb0c97eb` passed two live tests on the earlier auditor.
Those tests need fresh coverage below. The pre-repair footer, advisory and
non-ASCII counterexamples are covered by the #579–581 fixes and four new methods.

## Verification of inputs and inventory

I extracted all test classes and methods from the Git objects at all three pins
without importing the suites. The 77 discovery modules and 104 classes include
43 inherited method IDs across five array, operator and protected-report
classes. The baseline set matches `expected-methods.json` exactly, 1,098.
The candidate and repair have the same 1,102 IDs. SHA-256 of sorted two-space
indented JSON with a final LF is
`85583fbae48342e7c0226a5135c5d405a24c90cd1558516dc73b8d6bcf10aacb`.
There are no removals. The four additions are

- `test_static_task_audit.StaticTaskAuditTests.test_entry_selected_identifiers_must_be_ascii`
- `test_static_task_audit.StaticTaskAuditTests.test_entry_advisory_names_match_native_policy`
- `test_static_task_audit.StaticTaskAuditTests.test_spec_advisory_uses_original_spelling`
- `test_static_task_evidence.StaticTaskEvidenceTests.test_entry_first_end_marker_must_be_the_footer`

I verified the 3,411 baseline and 3,414 repair input hashes against the
respective worktrees and tracked blobs, using the repair Git object for the
subsequently clarified `StaticTaskAliCensus.lean`. The managed input fingerprints
are `70baac645f5680bb6b35adff52274983f3d64d67ca29a78e2f17bf58830b7bad`
and `7d78e76b570a6b8d0639512785de39b167f912d670a11a621d88d6d72b8f475e`.
The two build receipts each contained 2,734 rehashed inputs and the same
12 recorded tool SHA-256 values. The build differences are the isolated
auditor file, the installation roots in `silver_build.ads` and
`silver_image_config.ads`, and the cache/toolchain paths and index timestamp
in Alire settings. The generated runtime library binding, all `src` bytes,
project, sample, catalogue and captured Rosetta inputs agree.

Baseline SHA-256 values from the launcher and my readback are
`c03511e76dffa85a675ea1158d77416619a94fbbcc694f74035a9d7c56d16cdb` for
`silver` and `1161be2df766269a4fdb2d8e5c2478b81d388553967224b344e0512668416ec8`
for `silver_image_adapter`. The stage binaries differ. The test receipt
hashes `silver` and omits the adapter. Preserve the final launcher readback.
Use the original regression installation for the delivery build and live tests
after archiving and verifying the finished run if possible. That allows direct
comparison of both binaries and generated inputs. A different worktree's
binaries cannot be called byte-identical. Investigate and bound any new
differences before crediting compiler-dependent results.

The test runner also omits `docs/` from its input map. I compared 626 tracked
fixture/support files between both worktrees and all three pins, including
`docs/tutorial.md`, the #391 accepted-reports pair, #416 report-policy, #445
producer, #511 cases and payloads, #547 cases and #570 index and payloads.
The #511 and #570 compressed blobs each decompress to their named SHA-256.
The #570 directory `docs/evidence/protected-entries-570-20261216/` retains
`records.json` (SHA-256 `7543f245a7497edecf7e1e2371824cbe24361b64640bf07c22b112de236c5022`)
and the same 131 blobs (Git tree `3e01cdc66fb2df6b11daa6580264e4fed5ab2320`).
All 129 distinct indexed input/report digests for the 13 cases resolve.
`tests/entry_fixtures.py` reads the index and blobs only. The edited
`runtime.json`, README and reviews do not feed these fixtures.

## Which results transfer

The 23-file baseline-to-candidate diff contains eight documentation/evidence
files, 12 Lean files, `scripts/check_evidence.py` and two Python test files.
The Python changes affect the original action spelling and identifier checks,
paired ALI end marker, Why theory and acquisition names, entity owners and
advisories. `audit_reports` enters this path only with `static_task_sources`.
`why_definition` is used only by `static_task_work`. Generic audit, native proof
options and CLI paths are unchanged. Provenance and managed-run tests use
synthetic checker files. The production compiler does not execute this Python
audit. The edits still change native and Lean provenance.

- Credit **37 methods** from the successful repair run. All 19 audit and
  17 evidence methods pass, including the four additions. The one driver test
  imports unchanged row constants and `change` from the edited evidence module
  and compiles its fixture driver in its own installation. These methods use
  unchanged probe, source, fixture and tool bytes. They do not depend on the
  staged Silver executable matching the baseline one. The run also passed
  68 protected reports, 17 inventory, 10 static task reports and one execution
  rejection. Do not double count those 96 overlaps.
- Six live execution methods use `check_static_task_execution` to audit
  newly generated proofs. The two pure rejection methods stop before it.
  The protected manifest test uses the same helper for three of six samples,
  `static_task_counter`, `static_task_mailbox` and
  `rosetta_checkpoint_synchronization`. Rerun the whole six-sample method.
  The other manifest method runs 97 nonprotected samples. Its unchanged
  inputs and the ordinary CLI tests can transfer on successful baseline
  completion and matching installation evidence. Preserve the actual
  original/snapshot byte comparisons and runtime outcomes.
- The changed Lean unit suffixes are `Ali`, `AliBytes`, `AliCensus`,
  `AliEntries`, `AliNative`, `AliProgram`, `AliRows`, `AliTail`, `Graph`,
  `GraphSource`, `Projection` and `Widths`, all with the `StaticTask`
  prefix under `proof/Silver`. The two recursive source scans read all modules.
  `PlatformIsolationTests.setUp` copies every Lean source for all 12 methods.
  The symlinked temporary directory test invokes the whole class again.
  I traced `ComposeSourceCandidate`, `ComposeSourceChecks`, `OutputSourceBridge`
  and `ProcedureNameSourceChecks` using the test's import walk on both pins.
  Their closures contain 925, 965, 48 and 585 modules respectively, with zero
  changed units. Other Lean tests use synthetic modules, unchanged bindings,
  generator, Lake, audit or toolchain inputs. Repeat the two scans and all
  13 platform consumers after the joint theorem lands.

## Remaining checks

Use managed tests on stable final inputs with the 64 MiB Linux stack,
bounded affinity/worker grant, verified temporary storage, pinned tools
and captured binaries. The following arguments to `scripts/dev.py test`
after `--` select exactly **22** further methods at the reviewed pin.

```sh
-k test_lean_source.CompilerSourcePolicyTests.test_include_str_is_confined_to_the_source_bindings \
-k test_lean_source.CompilerSourcePolicyTests.test_only_audit_roots_use_legacy_full_imports \
-k test_platforms.PlatformIsolationTests. \
-k test_platforms.InstallationEnvironmentTests.test_symlinked_tmpdir_preserves_platform_setup_and_routing \
-k test_samples.SupportedSampleTests.test_manifest_protected_samples \
-k test_static_task_execution.StaticTaskExecutionTests.test_deep_boolean_work_order \
-k test_static_task_execution.StaticTaskExecutionTests.test_entry_workers_and_barriers \
-k test_static_task_execution.StaticTaskExecutionTests.test_long_logical_package_uses_physical_alias \
-k test_static_task_execution.StaticTaskExecutionTests.test_multiline_check_location \
-k test_static_task_execution.StaticTaskExecutionTests.test_single_worker_and_shared_target \
-k test_static_task_execution.StaticTaskExecutionTests.test_why_keyword_as_action_name
```

If all conditions hold, assign **1,043** successful baseline IDs, **37**
repair IDs and **22** fresh IDs, with no duplicated credit, to reach **1,102**.
The simpler module filters `-k test_lean_source. -k test_platforms. -k test_static_task_execution. -k test_samples.SupportedSampleTests.test_manifest_protected_samples`
select 42 methods. Adding `-k test_static_task_audit. -k test_static_task_evidence. -k test_static_task_driver.`
gives 79 if repair applicability needs a same-installation recheck, leaving
1,023 baseline IDs. Choose one accounting and verify exact IDs.

Before claiming completion, verify the terminal managed event, return codes,
final hashes, test names, count, individual outcomes, stack and settings.
`regression-check.py` currently checks the baseline and its non-full argument
branch lists only Lean source and platforms. A two-module repair would miss
the live auditor callers. Recheck final inventory against the actual tip
and add every failed, skipped, missing or newly affected method. Preserve any
failed run as failed. Reassess any source, sampling, runtime, toolchain,
generated file, shared fixture, scripting, proof-import or test change.
If applicability or complete coverage cannot be established, run the full
suite on the final inputs. Documentation-only changes still need the
usual link, consistency and whitespace checks. Successful current build,
complete GNATprove audit and integrated Lean source correspondence and
axiom/coverage audits remain independently required under `development.md`,
`docs/proof-iteration.md` and the Oracle.

Independent reviewer `entry_regression_review`, GPT-6.3 Astra Extra High
selected by the lead. Elapsed review time was about 7 min 53 s from
03:04:06 to 03:11:59 UTC on December 16. Runtime backend and effort, token count and cost were
unavailable for independent confirmation. I used read-only probes on guest
CPUs 6–7 for the scripted checks. I ran no tests, builds or proofs. Review
scratch `rd-inventory.py` and `rd-inspection.log` are in the coordination
directory. The log captures a live partial test, which subsequently passed.
