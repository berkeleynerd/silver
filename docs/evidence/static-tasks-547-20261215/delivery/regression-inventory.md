# #418 regression qualification inventory

Read-only review of `647cfc3719b4cccc6932daecc9ff5356975a8277` in `tmp/static-task-prefix-418`, against `origin/main` at `c5536ea9c6`. The checkout was clean at inspection. The owner authorized delivery through reviewed PR #553 without merging. This inventory covers the regression portion of #551 and the executable and generated-artifact portion of #554. Complete native and Lean assurance and final independent review have their own evidence.

## Remaining checkpoint

Run a complete managed regression and sample suite on the stable delivery snapshot. `development.md:321–361` requires the full inventory and permits a completed full-suite run plus an independently reviewed accounting and successful affected/failed reruns. The registry had no full-suite run for #418. The earlier #532 run `20261214T153915-26ec0cdaab6e` covered 1,015 methods at `397e1cf5ee`. Its native compiler, shared report auditor, generated catalogue, sample manifest and test inventory differ from #418. Using it to account for the new candidate would require a broad dependency reconstruction. A fresh full run is the simplest qualification. The candidate has 76 test modules and 1,041 direct `test_*` definitions by static AST count. Discovery includes inherited cases, so use the actual per-method and per-subtest results in the managed log. The sample manifest has 102 entries, comprising 97 ordinary, three finite protected and two persistent applications.

The most recent qualified full run used one worker and took 9,906.657 seconds on Linux x86-64. The current command is serial `unittest discover`, even with a larger `--jobs` reservation. The compiler's per-application GNATprove and GPRbuild commands use `-j1`. Allow hours and check actual progress. An extra worker reservation alone does not parallelize discovery. Preserve failed or interrupted runs and keep their failures and skips distinct from passes.

## Dependencies and affected groups

| Scope | Prerequisite and exposure |
| --- | --- |
| `test_static_task_reader`, `test_static_task_inventory`, `test_static_task_evidence`, `test_static_task_reports` | Native Alire context, pinned GPRbuild and generated setup. `setUpClass` builds the Ada probes directly. The last two exercise the paired ALI reader and raw/string package report policy respectively. They generate or copy their own report data. |
| `test_static_task_audit`, `test_evidence` | Python and the original checkout fixtures. They test worker/target provenance, malformed and reordered ALI rows, Why proofs and SARIF, direct claims and warnings, and shared compiler and finite-report audit behavior. These are Python fixtures with no prior build dependency. |
| `test_static_task_execution`, `test_samples`, `test_silver`, `test_protected_objects`, `test_protected_object_readers`, `test_library_packages` and the broader application integration modules | The normal `silver` binary built in the test checkout, plus native tools for tests that prove and build applications. The application jobs generate their current reports. `test_silver.test_catalogue_is_json` compares `silver catalogue` with the entire checked-in JSON and asserts the exact task context and token schema. The persistent tests cover one worker, shared target, distinct targets, checkpoint, Why identifier escaping, multiline locations and deep Boolean work. |
| `test_library_reports`, `test_protected_reports`, `test_report_projection`, `test_procedure_runtime_reports`, `test_operator_reports`, `test_image_reports`, `test_image_model`, `test_output_integrity`, `test_argument_bounds`, `test_static_proof` | Bootstrapped native tools and setup. These suites either build Ada probes in temporary/fixture projects and use retained tracked reports, or generate their own test reports. `test_output_integrity` rebuilds a fixture-bound compiler, injects tool results and checks that incomplete evidence or changed source stops build/publication. Its existing adversarial tests exercise finite paths. `test_image_adapter` needs the built normal image adapter. |
| `test_lean_source`, `test_lean_evidence`, `test_lean_modules`, `test_lean_run_history` | Pinned Lean tools for the native fixture cases, plus checkout Lean, Ada and generator sources. Native fixtures compile their own small project or certificate chain. They do not require the candidate's canonical `.olean` files, complete Lean receipt or previous complete native audit. Keep pinned binaries available to avoid tool-availability skips. |
| `test_rosetta`, `test_dev_runs` and runner/provenance fixtures | `test_rosetta` uses Python, the coverage/manifest files and synthetic cache or render directories. `test_dev_runs` also tests mutation of a Rosetta render input. The render-determinism test compares two fresh renders. A separate scratch render comparison verifies the checked-in pages. |

`dev.py test` does not build a compiler. I found no suite that requires a preexisting canonical compiler GNATprove report or complete Lean proof receipt. At inspection the candidate had pinned Lean, but no candidate Alire executable, native `toolchain/alire.toml`, `silver`, or canonical native reports. Bootstrap and build in the actual regression checkout. A binary from `static-ali-418` uses that checkout's embedded installation paths, so use the candidate's own build even when tracked Ada sources match. Compile controls exercise real finite package proof and publication alongside the newly added task branch, including package offset/alias handling, private domain checks, broad report projection and the existing singleton getter/wrapper expected outputs.

## Retained focused evidence

| Run | Scope and applicability |
| --- | --- |
| `20261215T030922-4b51b1a4d0e2` (`why3.log`) | 177 passed in 178.383 s on `static-ali-418`. Static task execution, native task report probe, independent task audit, general Python evidence and native/Python finite protected report policy. Covers real deep/multiline/Why-keyword producer cases. |
| `20261215T031339-7a85f95ed389` (`headers4.log`) | 28 passed in 1.716 s on `static-ali-418`, including both ALI consumers for malformed headers and early graph rows. |
| `20261215T024432-3d1dbc48c73e` (`task-samples1.log`) | 17 of 18 passed on `static-ali-418`, including both persistent manifest samples, the three finite protected manifest samples, bounded one/shared tasks and Rosetta controls. Catalogue expectation failed. Retain the failure. `20261215T024955-7bf090bba745` (`catalogue-2.log`) passed the repaired catalogue expectation. |
| `20261215T024200-39c464645b5a` (`execution1.log`) | The single/shared two-subtest execution method passed. The test observes one Linux environment thread plus each worker, checks streams and reaps each process after external stop. |
| `20261215T032105-662b4d9c8f29` (`lean-source23.log`) | 17 source/certificate fixture tests passed in 79.098 s in the candidate worktree. Verify journal input hashes for any exact-input credit. This is source regression evidence. |

The tracked delta from `e61be07abe` to this candidate has no change under `src`, `scripts`, `samples`, `catalogue`, `docs`, `rosetta`, `alire.toml` or `silver.gpr`; of the tests it changes the five extra bindings in `test_lean_source.py`. Lean sources/configuration do change. The focused runs above have distinct captured scopes, source or fixture revisions, earlier binaries or installation paths. The full-suite record remains outstanding regardless of which focused results remain useful.

## Suggested execution

At readout this host is Linux x86-64 with CPUs 0–7 allowed. The shared run summary showed 2 workers reserved on `#550` native report proof, and 2 on `#548` Lean. Recheck active reservations, actual masks and memory when launching. `dev.py test` leases the entire host-local `.silver` directory. It conflicts with Lean, native proof and native build in the same worktree even on disjoint CPUs. Run after build with no conflicting same-worktree phase, or use a distinct exact-commit bootstrapped regression checkout so the long test suite can overlap work on the proof checkout. Place scratch test storage on the host mount and expose it through a private `/tmp` bind or an equivalent host-backed mount outside any worktree. At review `/tmp` was an overlay with about 2.1 GiB free and the repository mount had about 67 GiB free. If using a private bind, keep the suite at the normal non-root UID and confirm Git discovery from both empty and initialized temporary fixtures. Root would skip the unreadable-work-order test.

Run the following in the regression checkout after choosing the available guest mask. In the example `4-5` is a two-CPU share only when both are free. It accommodates the serial proof/build calls and the multiple application threads observed briefly by persistent tests. Select a new share if the live ledger has changed.

```sh
export PYTHONDONTWRITEBYTECODE=1
ulimit -S -s 65536
ulimit -S -s
python3 scripts/dev.py paths
python3 scripts/dev.py runs status
regression_cpus=4-5
regression_jobs=2
taskset -c "$regression_cpus" python3 scripts/bootstrap.py       # if native setup is absent
taskset -c "$regression_cpus" python3 scripts/bootstrap_lean.py  # if pinned Lean is absent
taskset -c "$regression_cpus" python3 -u scripts/dev.py build --task '#551' --jobs "$regression_jobs"
test -x "$(python3 scripts/dev.py paths --field executable)"
test -x "$(python3 scripts/dev.py paths --field image_adapter)"
taskset -c "$regression_cpus" python3 -u scripts/dev.py test --task '#551' --jobs "$regression_jobs"
```

Run the last command under the approved temporary storage mapping. In that namespace, verify Git discovery after dropping privileges and before launching the managed run.

```sh
(
    set -eu
    fixture=$(mktemp -d)
    trap 'rm -rf -- "$fixture"' EXIT
    if git -C "$fixture" rev-parse --show-toplevel >/dev/null 2>&1; then
        exit 1
    fi
    git init -q "$fixture"
    test "$(git -C "$fixture" rev-parse --show-toplevel)" = "$(realpath "$fixture")"
)
```

The complete proof commands remain `dev.py prove --full` and `scripts/check_lean.py` on their qualified inputs after the focused entry criteria. Coordinate their effective workers and Lean process threads with the same eight-CPU ceiling and the managed reservation. The long regression can overlap either only in a different checkout. Native full proof and Lean can use independent workspaces where headroom allows.

If needed for fast triage after a build, the following managed selection hits all new regression groups, the finite report consumers, catalogue and Rosetta. It is an iteration shortcut, separate from full-suite qualification.

```sh
taskset -c "$regression_cpus" python3 -u scripts/dev.py test --task '#551' --jobs "$regression_jobs" -- \
    -k test_static_task -k test_manifest_protected_samples -k test_catalogue_is_json \
    -k test_protected_objects -k test_protected_object_readers -k test_protected_reports \
    -k test_library_reports -k test_report_projection -k test_procedure_runtime_reports \
    -k test_output_integrity -k test_evidence -k test_lean_source -k test_rosetta
```

Capture the terminal unittest counts and skips, every failed or skipped subtest, the exact commit/tool/binary inputs, the observed Linux stack and inherited CPU affinity, and the managed run ID. Freeze tracked `docs/evidence` fixtures too. `scripts/dev.py` hashes tracked tests and the `scripts`, `src`, `proof`, `samples`, `catalogue` and selected Rosetta inputs, but report fixtures in `docs/evidence` and the installed image adapter are also read by tests. Tie those bytes to the frozen snapshot/build record. The ledger's status read can take tens of seconds on this host's 6,500-plus records.

## Remaining test and render gaps

- Positive CLI coverage is strong, and inventory probes check excluded wrappers, extra task statements, malformed contexts, incomplete declarations, and the finite/task routing distinction. There is no task-specific negative CLI check that both `check` and `compile` reject a representative invalid mixed finite/task package with status 2 and create no `program-*` workspace. The existing general exclusion case in `test_silver.py` covers a standalone path. A focused mixed-package control would check the new `silver.adb` fallback before any tool invocation.
- The Ada and Python probes reject corrupted paired ALIs and worker proof/claim records. Current end-to-end task cases use valid producer evidence. A driver canary could inject a missing/mismatched paired ALI or a missing worker witness into a task compile fixture after the fake producer reports success, then verify that GPRbuild is never called and `Executable:` is absent. The existing `test_output_integrity` mechanism and native task probes are adjacent evidence. This is a coverage gap, without a demonstrated driver defect.
- `tests/test_static_task_execution.py` checks original snapshot bytes and Ravenscar plus Sequential configuration. The test extracts the logical package from `static_task_inventory`, which independently derives the alias when names exceed 64 bytes. The helper in `check_application`, however, assumes original names `protected_example.ads/.adb` and identical destination names. Long worker names are covered in native/Python evidence fixtures; finite integration covers the `pkg_unit` alias. A real persistent application probe with a long logical package and paired physical `pkg_unit` snapshots would exercise that integration boundary. An end-to-end null action or real ineffective operation advisory is likewise additional to the current audit fixtures and the existing reviewed producer outputs.
- The Checkpoint candidate is rank 96 in Stage 1, scoped to `static-protected-task-loops` in `rosetta/coverage.json`. `tests/test_rosetta.py` checks deterministic regeneration, not equality to all checked-in output. For final #554 reconciliation, generate into a scratch tree with the candidate `rosetta/manifest.json` and `coverage.json`, the same relative `rosetta/` path, and directories from the manifest. Run `python3 rosetta/refresh.py --render --output "$render_root/rosetta" --list "$render_root/rosetta.md"`, then compare `rosetta.md`, `rosetta/progression.md`, and every generated `silver.md` against the candidate. Check the supported identifier, assessor text, current assessment review links and GitHub Stage fields after the render. The earlier `rosetta-render.log` recorded 1,782 tasks and is useful prior render evidence.
- Persistent execution uses a bounded process-group observer, which verifies process persistence and Linux worker count with exact streams. The checkpoint transition/prefix review carries the safety argument. Keep scheduling progress conditional on both workers continuing to acquire the object. Avoid invoking plain `silver run` later for a persistent sample without a process-group cleanup deadline.

I read the sources, prior reports and managed journal summaries without launching builds, tests, proofs or renders.
