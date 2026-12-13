# PR #513 focused native scope, Linux x86-64, 2026-12-13

**Hold full native validation.** Both whole-unit receipts were pending at 01:22 UTC. I found no additional focused native selector required for the reviewed changes if both finish with complete coverage and discharged obligations. There is a separate, concrete conflict with the full compiler auditor. Resolve it before integration.

I compared `2880e51fcc93c959a0bbbb8c33816ff864322198` with clean `aff6ab568e6cc65bea8f697f4c53b7df8ec2d25f`. The only tracked native input changes are three Ada bodies and `scripts/check_evidence.py`. No public Ada spec, project, solver option or focused runner changed. The receipt inventory (local record `lead-511-receipts.json`) records 156 tracked inputs and 12 matching normalized tool identities. The retained commands use the final 60-second all-checks policy and focused workspace `97769bfda44bef44`. I inspected the managed events and selected diagnostics without recomputing hashes.

## Full-audit incompatibility

`20261213T010019-4806ad2c0a3d` contains four warning-severity notes in both `focused-evidence/0/silver_protected_report_evidence.spark` and `gnatprove.sarif`. The complete compiler audit includes this unit. At the reviewed head, `scripts/check_evidence.py` lines 83–89 and 1137–1177 exclude this exact compiler origin from both advisory classes. The focused runner checks flow and proof separately. Its success leaves this conflict open. The earlier unit `20261212T223206-35e35dd8227a` also emitted the same three plus one advisories.

| Origin in `silver_protected_report_evidence.adb` | Finding |
| --- | --- |
| `Ceiling_Goal` at 494:30, 495:35 and 499:35 | `operator-reassociation` on bounded additions followed by subtraction. Six flow and twelve proof rows discharged in this helper. |
| `Reaches_Singleton` at 19:10 | `array-initialization` on `May_Lock (R)`. The array is already initialized to all False on line 15. Two flow and twelve proof rows discharged, including invariant initialization, preservation and the postcondition. |

These match the documented producer warning classes in `docs/trusted-boundary.md` lines 1158–1187. A targeted compiler-origin update can retain the exact JSON and SARIF metadata, multiset comparison and all flow and proof requirements. Review the origin, documentation and controls in `tests/test_evidence.py` together. Auditor changes require fresh complete provenance on the final bytes. Preserve active proof inputs. Any Ada repair requires a fresh applicability check.

## Applicable focused successes

| Complete selection | Run | Flow / proof |
| --- | --- | --- |
| `Static_Boolean_Atom_After` at 9963 | `20261213T005622-14de3660133a` | 2 / 3 |
| `Static_Boolean_Primary` at 9981 | `20261213T005815-1a0bec659096` | 3 / 21 |
| `Static_Boolean_Factor` at 10016 | `20261213T010212-c8a595d60cf2` | 2 / 9 |
| `Static_Boolean_Relation` at 10032 | `20261213T010341-a242d53beffc` | 6 / 14 |
| `Static_Boolean_At` at 9972 | `20261213T010658-b3a0a66b2b8b` | 5 / 17 |
| `Silver_Protected_Report_Evidence`, all 28 entities | `20261213T010019-4806ad2c0a3d` | 56 / 186 |
| `Mixed_Assumption_Sets` at 5692 | `20261213T010709-1f56838d67fb` | 1 / 27 |
| `Assumption_Sets_OK` at 2589 | `20261213T011041-f0657a3ddc2d` | 2 / 20 |

The Boolean wrapper has its own single-entity selection. It moves context creation out of recursive frames. The preconditions of `Boolean_Atom_After` and `Context_Of` are unchanged. The four recursive readers retain their declared domains, progress postconditions and variants. The outside caller `Package_Object_At` in `20261211T101119-08a592b5e920` still matches the full body at `fd2af03d49` and uses the unchanged `Static_Boolean_At` declaration.

The protected unit covers canonical `16.1.N` parsing in `Consume_Word`, the new `Release` output of `Read_Unit` and comparison of both versions in `Assess`. Python additionally checks agreement with SARIF. The output and protected units have current source and specs. Their differing tracked inputs are the unrelated library report body and Python auditor. The two new library selectors match all tracked candidate inputs. Their 21 and 12 warnings under rule `error` are the reviewed Big Integer `Is_Valid` vendor notes at `a-nbnbin.ads` 36:32, 54:17 and 60:17. No selected flow or proof row was unresolved, justified or suppressed.

## Required terminal receipts

* **Library** `20261213T011242-390fb0063a6c`, candidate, CPUs 2–3. Verify the 306 owned names from `20261211T180450-acbe26bd95ba` with their multiplicities, plus `Initialization_Site`, `Outside_Protected_Sites` and the nine additions below. Source inspection predicts 317 entities, including two `Audit_Of` and three `Source_Name_Valid` overloads. Confirm actual owned declarations, all-coverage, summary, SARIF command, diagnostics and no skips or assumptions. Counts alone are insufficient.
* **Driver** `20261213T001404-8274ce81ab18`, repair checkout, CPU 5. Expect the same 15 names as `20261211T090805-636ef3ab6a7c`, now with the correct `Main_Own_Direct_Uses` and `Assess` contract. Check `Silver.Compile`, including the new call, and its nested `Same_Package_Sources`, `Write_Package_Sources`, `Read_Package_Proof`, `Read_Proof`, `Prove`, `Build` and `Publish`. Driver bytes and imported specs match. The three different Ada bodies are behind unchanged public interfaces. `Silver_Build` and `Silver_Image_Config` match after worktree path substitution. The generated root is 88 characters in the repair checkout and 91 in the candidate. Retain the driver's modular contract coverage with this qualification. Only the candidate full proof can establish its own path-sensitive assertions and provenance.

All names below have prefix `Silver_Library_Reports.` and use declaration lines at the reviewed head.

| Group | Expected selected entities |
| --- | --- |
| New shared predicates and transition | `Has_Runtime_Postcondition` 1174, `Protected_Assumptions` 2531, `Token_Kind` 2544, `Add_Assumption` 2547, `Complete_Assumptions` 2551 |
| New bounded, executable, raw and correspondence helpers | `Assumption_Sets_From` 2558, `Assumption_Sets_OK` 2589, `Raw_Assumption_Sets_From` 3825, `Mixed_Assumption_Sets` 5692 |
| Changed existing bodies or policy equations | `Permitted_Reference` 1177, `List_Spec` 2675, `List_OK` 2692, `Raw_List_Spec` 3882, `Mixed_List_Congruence` 5778 |

The policy rejects protected-route root targets and duplicate predicates per resolved target. A retained target requires Effects and, for an AoRTE claim, AoRTE plus Post exactly for Put, Put_Line and First_Or_Default. Empty sets remain allowed. Check the listed callers (local record `pairs-handoff-513.md`) through reference, record, dependency, object and report refinements and both projection endpoints. The new unit covers those internal consumers. External `Silver_Report_Projection_Audit`, `Silver_Libraries` and driver clients rely on unchanged public policy equalities. The older list receipts (local record `native-preflight-417.md`) and successful `Mixed_Record_Congruence` run `20261212T233051-48ca21e6ec3d` cover the earlier policy only. The prior focused inventory (local record `native-coverage-417.md`) remains applicable outside these changes. `lead-final-native-eligibility.py` is pinned to the older head.

## Review record

Independent read-only review under guest affinity 0–7. Launcher selected GPT-6.3 Astra Max. Runtime showed the GPT-6 family only. Exact live model and effort, tokens and cost were unavailable. Observed elapsed time was at least 290 seconds from 01:17:30 to 01:22:20 UTC. No prover, test, build, managed worker, external action or Git change. No CLI memory update. The child harness had no live goal. This is a focused native scope assessment. Full native, Lean and source correspondence evidence remain separate.
