# PR #513 native pre-integration review for #417 and #511

**Hold for the library report unit.** I found no additional required native selector if `20261213T011242-390fb0063a6c` succeeds with the complete reviewed inventory and discharged checks. The retained partial selections cannot stand in for that result. I assessed readiness for `prove --full` only. The complete Linux native and Lean audits, actual-source correspondence, regression reconciliation and delivery review remain separate.

## Inputs and criteria

I compared `cccc4f73593ec6b45319c75716618d24f3fe9fd8` through the frozen native candidate `245c444ac1324d1faa774382168f13f96cad4ee9` in `tmp/native-containing-unit-444-dec2`, including the changes since `02921c309e` and the report checkout `aff6ab568e6cc65bea8f697f4c53b7df8ec2d25f`. All 156 tracked native input names are represented. Only `scripts/check_evidence.py` changes among them from the report checkout to the candidate. The published branch through `ba51de52d3` adds documentation. During review `b7707964a9` added a Lean-only change to `ComposeHelperSourceCandidate.lean`. It leaves the native inventory unchanged and needs its own applicable Lean evidence.

I used the Oracle requirements for every admitted input, complete chains and all Bronze and Silver obligations, [development.md](../../../../development.md#proof-loop-and-validation) and [proof iteration](../../../proof-iteration.md#managed-interface). I inspected the earlier inventory (local file `native-coverage-417.md`), its records (local file `native-coverage-417.json`) and reader (local file `native-coverage-417.py`), earlier eligibility (local file `warm-native-417/eligibility.json`), updated receipts (local file `lead-511-receipts.json`), receipt checks (local file `lead-511-receipts.py`) and integration checks (local file `lead-511-preintegrate.py`). I did not execute the coordinating scripts.

## Independent checks

I reread the managed events and retained selected SPARK, SARIF invocation and text summaries for 67 successful selections. Each used the current eight logical options, including all checks and 60 seconds per prover, with `-U` replaced by `-u` for units. All used `-f`, focused workspace `97769bfda44bef44`, matching 12 tool identities after path normalization and no conflicting overrides. Each subprogram matched one owned declaration. Unit coverage matched all owned entities. No selected flow or proof row was unresolved, justified or suppressed. No skip or pragma assumption was present. The following counts apply only to those selections.

| Selection | Evidence | Flow | Proof |
| --- | --- | ---: | ---: |
| Package bindings | `20261211T050317-a6551a0c572d` | 36 | 144 |
| Scalar expressions | `20261211T050447-7d6245af72f9` | 43 | 189 |
| Application report metadata | `20261211T063420-74322abaa299` | 52 | 107 |
| 60 output-profile subprograms | 55 retained plus five Boolean selections | 219 | 1,403 |
| Protected report evidence | `20261213T010019-4806ad2c0a3d` | 56 | 186 |
| Driver | `20261213T001404-8274ce81ab18` | 44 | 230 |
| Two interim library selectors | `20261213T010709-1f56838d67fb` and `20261213T011041-f0657a3ddc2d` | 3 | 47 |

**Output profile.** The declaration/body comparison found all 43 changed top-level subprograms, including eight additions, and 17 further caller, callee and lemma selections. The 55 retained selections match their complete helper text and other tracked Ada imports. I excluded the older `Component_Literal` and `Protected_Spec_At` results in favor of `20261212T223831-08643940f68f` and `20261212T224018-1c5af93bdb65`. The new Boolean wrapper and four recursive readers match the candidate. The wrapper preserves the old call to `Boolean_Atom_After` and `Context_Of` under unchanged preconditions. `Package_Object_At` retains the same outer Boolean interface. The selected equality predicates, lemmas, array models, readers, package construction and public analysis cover the changed direct-callee and Main-location facts. Unchanged condition consumers still use logical equality, with no new obligation to derive a particular callee set at those sites. The catalogue delta adds literal output only.

**Driver.** All 15 declared entities are covered, including `Silver.Compile` and its seven nested procedures. The call at `silver.adb` lines 623–627 passes `Main_Own_Uses` to the revised `Assess`, with a discharged range check at 624:46. The three different Ada bodies are the output profile, library reports and protected reader. Their public specs and the driver body match. The driver checks caller duties and the uses of exported facts. The separate 28-entity reader receipt covers release parsing, both `Read_Unit` outputs and their comparison in `Assess`. The pending library unit must cover its own private changes.

All six generated and toolchain inputs from the driver match the frozen candidate after substituting checkout paths. The generated root length changes from 88 to 103. The new workspace is 118 characters, the configuration path 132 and the longest package report path 205 for a 64-character stem. The proof and build command lengths are at most 918 and 638. These are within the 4,096 path and 16,384 command bounds. The two nested snapshot helpers require valid paths and use the same read/write contracts. These comparisons support retaining the modular driver result. The full audit must establish the candidate's own generated-path checks, including lines 545–551, and provenance.

**Library unit.** The seven older queue receipts are successful with the recorded policy. The older list and congruence receipts predate the assumption changes. I independently compared current declaration names against the 306 owned entities in `20261211T180450-acbe26bd95ba`. The only additions are `Initialization_Site`, `Outside_Protected_Sites`, `Has_Runtime_Postcondition`, `Protected_Assumptions`, `Token_Kind`, `Add_Assumption`, `Complete_Assumptions`, `Assumption_Sets_From`, `Assumption_Sets_OK`, `Raw_Assumption_Sets_From` and `Mixed_Assumption_Sets`. Expect 317 entities with two `Audit_Of` and three `Source_Name_Valid` overloads. The scope includes the affected reference, record, list, dependency, object, report and projection refinements. External users see unchanged public policy contracts. The running unit's command, policy and tracked Ada inputs match. I did not credit a terminal result for it.

## Auditor and remaining checks

The four previously incompatible protected-reader advisories are restricted to the reviewed compiler body and the exact warning metadata. The retained fixture comparison (local file `lead-audit-notes-check/live-fixture.json`) records one array and three reassociation notes separately from proof. The follow-up ordinary-package change requires full Ada owners, original physical filenames and matching SARIF multiplicities for required witnesses. It preserves the existing compiler obligation rules. I checked successful event outcomes and applicability for the four managed build/test receipts in the pre-integration script. `20261213T012843-acc138a13dac` uses the earlier auditor. `20261213T013232-3a09a7872581` covers the final auditor and evidence tests. `20261213T013807-65ac74719b94` and `20261213T013835-a2ad5be8e9e0` cover the final build and affected package fixtures.

The pre-integration assertions enforce the two name multisets and selected obligations. They check only existence of the older eligibility file and summarize warning names. Review the pending unit's actual diagnostics and current applicability alongside those assertions, especially any unexpected non-info record. Preserve the policy and the frozen input comparison. Refresh managed status, allocation and headroom before launch, and apply the separate Lean and source readiness checks. A failure or incomplete helper result keeps the checkpoint on hold.

## Review record

The launcher selected GPT-6.3 Astra Max for independent critical review. Runtime identified the GPT-6 family. Exact runtime model and effort, token counts and cost were unavailable. Linux x86-64 inspection used guest CPU 5 and a 65,536 KiB soft stack. No native or Lean job, test, build, managed runner, external action, Git write or CLI memory update. I wrote only this coordination note.

The observed UTC review interval on 2026-12-13 began at 02:40:39 and ran through 02:47:06.
