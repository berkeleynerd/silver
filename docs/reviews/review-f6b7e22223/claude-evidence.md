# PR #424 proof review — native/Lean completeness, report policies, trusted boundary

## 1. Scoped verdict

**Target:** `f6b7e22223154cb4b2c99a4d12f02b1862a630d8` (base `c13e1cd302`). Selected reviewer: Claude Fable 5.2 / Max, per the owner's explicit choice over the repo default.

**Verdict:** I found no hard proof gap in this dimension. The retained final native and Lean packets support the advertised claims within the documented trusted boundary. I have one unexecuted cross-scope candidate (admitted package names), one low test-coverage finding, and three documentation qualifications.

**Strongest claims I re-derived by reading:**
- **Native totals.** Raw `gnatprove.out` has 81 unit rows and `Total 21878 = 2060 flow + 19818 provers`, with nothing justified or unproved. The outer log ends with `Success: all checks proved (21878 checks)`, then the auditor line, and the outer exit is 0.
- **No unproved or suppressed checks.** Across all 81 retained `.spark` reports there are zero `error/high/medium/low` severities and zero justification, suppression, skip or assume entries. The 6,675 non-info rows equal exactly 388 limitation + 6,243 vendor-math + 7 array-init + 37 reassociation notes.
- **81 units / 83 reports.** The frozen tree's 141 `src` files form 63 pairs + 15 singles = 78 units, plus 3 generated. The manifest binds 81 `.spark` + `.out` + `.sarif`.
- **154 native inputs.** 141 `src` + 10 `scripts/*.py` + 3 project files; both directories in the frozen tree have exactly those counts. The command equals `PROOF_OPTIONS` (`--timeout=60`) with `-j 8`, the file cache, `-f` and the subdirectory.
- **Frozen tree matches what was proved, structurally.** Declaration line numbers for all 15 `silver.adb` entities and all 22 `silver_application_report_metadata.ads` entities in the retained summary match the frozen files. Three advisory locations match new code at `src/silver_library_reports.adb:1145,1527,1528`.
- **Lean.** The fresh audit phase lists 1,669 `SILVER_MODULE` lines and `219642 declarations; foundations: [propext, Classical.choice, Quot.sound]`. The frozen tree has 1,670 `.lean` files (1,669 modules + lakefile). 1,779 inputs = 1,625 non-candidate modules + 3 + 141 + 10; there are 44 candidates and 1,671 workspace inputs.
- **Capacity arithmetic.** I recomputed every ledger term and the 254,557,666 total by hand, including neighbours of the (P=17, K=223, C=1002) maximum. `tests/test_capacity.py` enumerates the same expressions.
- **Native package policy.** The package report must contain exactly the package root plus every source-derived routine, each with `all` coverage. It also requires a termination witness per function, an initialization witness per `out` formal, an empty `warn_error`, no runtime callees and no `CLAIM_POST` on package entities. Main may omit imported routines only. The Python mirror agrees.
- **Driver.** `Package_Evidence_Complete` is a runtime precondition of `Build` and `Publish`. All three snapshots are reread after proof and after build.
- **Fixture repair.** Exactly two literals change. The negative control still expects `(kernel) declaration type mismatch`, so it would fail if the `rfl` path were taken. The generator is unchanged, so Lean inputs are unaffected.
- **#421.** The language and catalogue claim no tasking support.

**Joins I did not examine:**
- Byte hashes and Git diffs (candidate → `95d0e354a3` → target); I relied on recorded comparisons plus the spot-checks above.
- The per-ID regression map (817 / 808 / 788+17+12); cited, not recounted.
- That `Analyze` records every specification routine and state (other scopes). The exact entity-set equality in the policy does cross-check this against the producer.
- Lean 4.34.1 internals: private-declaration loading by the legacy audit and `collectAxioms` behaviour.
- The pinned producer source paths cited by the capacity ledger.

## 2. Claim → evidence map

| Claim | Kernel/prover-checked | Derived by me | Trusted or assumed |
| --- | --- | --- | --- |
| 21,878 checks / 81 units / 83 reports | GNATprove reports; `check_evidence.py` audit | Totals, severities, unit count, manifest shape | Solver soundness; Why3 session and cache matching; hand-seeded cache state (disclosed) |
| Package and Main reports both audited | `Complete_Application_Proof = Application_Report_Policy` and projection correspondence (accepted from the all-info retained report) | Policy structure; driver ordering | Genuine producer format; complete obligation generation |
| 1,669 modules / 219,642 declarations, foundations only | Fresh `#silver_audit`; closure check at `scripts/check_lean.py:309` | Module and input counts; log phase | Lake object cache (only the audit object rebuilt); pinned toolchain |
| Applies to the target | — | Counts, line numbers, repaired bytes | Recorded hash comparisons; "docs-only" merge statement |
| Regression reuse | — | Repair semantics | Recorded independent coverage review |
| Capacity 254,557,666 ≤ 268,435,456 | Arithmetic test | Hand recomputation | Source-charge and producer-shape premises |

There is no formal link between Lean's `ToolContract` and the native report policy. That join is the documented producer premise, not a new gap.

## 3. Candidate findings

### C1 — Medium if reproduced (unexecuted): package names that map to pinned-runtime unit files are admitted
- **Where:** `Package_Name_Allowed`, `src/silver_output_profile.adb:7932`; `language.md:743`; lowercase file mapping at `src/silver.adb:141,176`.
- **Claim at risk:** Oracle lines 1, 10 and 14 (a valid program is never rejected; membership does not depend on a prover run). `language.md:756` excludes `GNAT` for exactly this reason.
- **Derivation:**
  - The retained `GNAT` probe (`docs/evidence/bounded-library-packages-416-20261122/native-contract-controls/README.md:22`) shows the mechanism. The package report was complete, but Main's `warn_error` carried `assumed-global-null` and `assumed-always-terminates`, so the driver exited 3.
  - The pinned runtime also owns `calendar.ads`, `text_io.ads`, `directio.ads`, `ioexcept.ads`, `machcode.ads`, `sequenio.ads`, `unchconv.ads`, `unchdeal.ads` and `interfac.ads` (`references/gnat/16.1/gcc/ada/Makefile.rtl:3224`).
  - Only `Ada`, `Interfaces`, `System` and `GNAT` are excluded.
  - My belief that GNAT classifies a user file with those stems as an internal unit comes from memory of `fname.adb`, which is not vendored here.
- **Expected impact:** `silver check` accepts `with Calendar;` (or `Text_IO`) with a called routine, then `silver compile` fails verification. It fails closed, so no unsound publication.
- **Smallest repair:** rerun `special-name-probe.py` for the nine stems. If reproduced, add them to the native rule, language, catalogue, tests and the Lean name pin.
- This is outside my owned dimension; I surfaced it while tracing report mapping.

### C2 — Low: no regression test exercises rejection by the package report policy
- **Where:** the `package-main` / `package-body` modes at `tests/library_reports_probe.adb:54` are never invoked. `accepts()` at `tests/test_library_reports.py:296` cannot pass three sources. The Python mirror's package path is only exercised positively (`tests/test_library_packages.py:84`, `tests/test_samples.py:294`).
- **What exists instead:** an 11-case smoke run from 22 November on an early auditor commit with hand-built metadata, outside the suite, plus the `GNAT` control.
- **Why it matters:** `docs/trusted-boundary.md:1301` says the executable/ghost refinement cannot show the classifier is narrow enough, and relies on mutation tests for that.
- **Impact:** narrowness of the package rules rests on code reading; mine found no over-acceptance. This is not a demonstrated defect.
- **Smallest repair:** wire the existing probe modes into the suite with the eight retained mutations, and add mirror cases in `tests/test_evidence.py`.

### Documentation-only qualifications
- **D1.** `docs/trusted-boundary.md:1244-1290` and `docs/assurance.md:1432-1455` still describe `main.adb`-only origins, Main/local entities and a "bare target identifier". They omit the second report, `.ads` origins, the imported-routine allowlist, and the hidden-state advisory with a lowercase qualified `pkg.state` target.
- **D2.** The native audit ran in a different worktree from the build and tests. In the delivery checkout the 154 tracked inputs and tools match, but `silver_build.ads` and `silver_image_config.ads` match only after prefix normalization, and 32 Alire index or settings files differ. This is disclosed in `primary-applicability-integrated.json` and follows earlier practice; the PR and capability record mention only "154 tracked inputs".
- **D3.** `native-driver-repair/README.md:77` says "37 existing" reassociation advisories. At least three are from code this PR adds (`silver_library_reports.adb:1145,1527,1528`), admitted by the file-level allowlist.

**Optional:** parenthesize those three sites, as the PR did for the new units.

## 4. Prior repairs and questions for the lead

- **Auditor failure → parentheses repair:** confirmed. The final reports have no reassociation rows for `silver_package_bindings.adb`, the frozen file carries both pairs (`:69`, `:85`), and the failed run stays failed.
- **#426–#431:** the relevant modules are all in the fresh audit list. Substance belongs to the other scopes; #427's exclusion list may be incomplete (C1).
- **Fixture repair:** sound as a test-only change.

**Questions:**
1. **Endpoint scope:** `ToolContract.build` and `compilationPreserves` (`proof/Silver/ApplicationPackageOriginalToolAssurance.lean:253,276`) are indexed by a `Program` witness. The inhabitant uses a `Sigma (Program context)` artifact, and the file states no uniqueness is assumed. Is execution independent of the witness, so the contract is satisfiable by a source-only builder? The older `Current.lean` proves `meaning_unique`; I did not resolve this.
2. Is the hand-seeding acceptable as "standard reuse"? It covers 2,239 copied Z3 cache entries and 746 copied Why3 sessions. The solver identity is not in the cache key and was checked out of band.
3. Please confirm the target differs from the accepted candidate only in Markdown, using Git.

## 5. Limitations

- No kernel, prover, build, test, hash or Git operation was run; this was Read/Glob/Grep only.
- **Examined directly:** the final native `gnatprove.out`, all 81 `.spark` reports by pattern, the manifest, launch and preservation records, the Lean evidence, log and terminal review, the applicability JSON, the auditor scripts, the driver, the metadata unit, the report-policy diff, the capacity ledger and tests, and the package probes.
- **Cited only:**
  - SARIF agreement.
  - The per-ID regression coverage.
  - The independent reviews.
  - The timeout diagnosis explaining "proved in max 162 seconds" under `--timeout=60`.
- Runtime, token and cost figures are supplied by the launcher, not by me.
