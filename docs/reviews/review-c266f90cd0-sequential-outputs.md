# Independent F1 repair review — PR #466 / #472

Current status (2026-12-04): **accepted at actual commit `b8d8e0472768dcfe0b90f76d183532f07136c3e7` for F1 semantics/public consumption, the completed endpoint gates, and the reconciled complete incremental Lean/source/module/axiom checkpoint.** No consequential defect remains in this review scope. The actual endpoint has the independently reviewed SHA-256 `73b5aef3bf766af201e5ea412b1789398946312a12bb87f51151e5e48e29a9c4`. The complete retained run is `20261204T000127-b21bb6ba0e1c`. Earlier provisional, split-run and prospective verdicts below are dated history, superseded for current status by the closing reconciliation at the end. Native/compiler evidence reuse, regressions, documentation/publication and merge authorization remain separate from this proof-review verdict.

Review requested by the lead for the owner-authorized Gemini F1 repair. Selected setting: GPT-6 Astra / Max. Independent runtime model/effort and token/cost telemetry is unavailable. Host inspected: Linux x86_64. This reviewer performs static reads only: no tests, proof/build runs, tracked edits, external posts, or Worca activity.

## Required argument

The actual ordered source assignments must evaluate each RHS with its own original nested-call table in the runtime left by preceding immediate writes. For every fitting invocation, the resulting complete runtime must equal the existing frozen-evaluation/batch-installation entry runtime. Both Main-local and package routes must derive this from accepted source/layout facts and consume it in the public selected/single/packed source assurance. Required scope includes empty prefixes, interleaved modes, both scalar kinds, all admitted call nesting, Main-local array forwarding/component reads, captured/private package state, and unused routines. No caller-supplied independence premise, arbitrary output vector, native-domain restriction, or new trusted assumption closes the gap.

## Provisional snapshot, 2026-12-03 22:18 UTC

Worktree: `/home/canto/src/github.com/berkeleynerd/silver/tmp/named-array-parameters-410`; base commit `1648bb500a68c55e83d276f9495add04d83927c3`. Three untracked work-in-progress proof files inspected:

| File | SHA-256 at snapshot |
| --- | --- |
| `ScalarOutputPrefixAssignments.lean` | `908f004a4fd91be3557d099b05837decdad2023508b5296055947867ba05269a` |
| `ScalarControlPackageOutputAssignments.lean` | `7e2525cc19c30d532630dc511e585e514a59c4ef05f9453eb5c02be353be8e52` |
| `ScalarOutputPrefixReadScope.lean` | `7e36b50ebb26329bd147aa2b11f7838c946e0d9d74eadf3cae2d1e0245daabcf` |

No semantic defect identified in these provisional designs:

- `OutputPrefix.execute` evaluates `row.input.value.term` with `row.input.value.nested`, writes the supplied source-derived target immediately, and recursively evaluates the tail in that updated runtime. `execute_eq_evaluate` yields equality of complete optional runtimes, including failure behavior, by a per-row write/read commutation law. That law must still be discharged by source adapters; it is not acceptable as a public caller premise.
- The package adapter recovers each output target from `OutputsAt.formals`. A live read slot is global or denotes a source defining position distinct from the output formal; an inactive slot is `bound + 1 + slot`, strictly beyond the bounded header output. Cross-kind addresses remain distinct. Consequently a local output write preserves the entire pre-output read `State`, while all other runtime fields and captured globals remain unchanged. This is stronger than an insufficient full-locals agreement premise and covers arbitrary nested bodies with the same arguments/captured globals. Installation is related to `bindOutputs` by the original ordered formal map.
- The closed-frame draft retains equality of visible scalar/Boolean slots, immutable runtime fields, and every descriptor-store cell above scalar capacity. It handles Integer/Boolean operand structures, component/subscript reads and whole-array capture. Its finite evaluator induction follows the original written actuals and uses earlier-body `CallerIndependent`; it does not infer output-write independence from generic body soundness.

The source grammar derivation, Main-local target/separation and installation adapter, and final public consumption are still being implemented. Their temporary absence is not reported as a final defect. Implementer reports the generic executor has built; this review has not independently read final managed validation evidence and makes no kernel-check claim.

## Remaining final review

1. Trace successful source reads to every nested actual's read scope; inspect full-domain descriptor and scalar bounds rather than a narrowed caller domain.
2. Verify source-derived output target order, count/capacity, disjointness and exact installation equality for both kinds and interleaved/empty formals.
3. Trace sequential equality into the actual Main-local and package body-entry executions, including unused declarations, then through public selected/single/packed source-assurance records.
4. Verify the single endpoint exposes the already-proved source gates without dropping existing execution, worker or scope claims.
5. Record the final reviewed hashes/commit and scrutinize the lead/implementer's focused and complete-audit evidence at its actual scope. Static review does not substitute for those checks.

## Integrated F1 source review, 2026-12-03

Reviewed commit: `fa5734803e01a08767f2b8f422cd1f5786afcc4e` in the primary worktree. It contains the closed/generic slice `56e3fb2069406de60ac865d307a2fec7ce4d21e0` and the package slice cherry-picked from `02bfd3bc155544ef3aa98d8ca46daf82d537fdc6`. The tracked tree was clean at review. All ten reviewed proof files independently hash-match both their author commit and the integrated commit. Other documentation/evidence changes in the branch are outside this proof review.

**F1 verdict: accepted on source semantics and public consumption; no consequential defect identified.** The actual runtime definitions now execute each parsed assignment immediately, and the proofs consumed by the existing assurance chain derive the frozen normal form from source. There is no added ToolContract, Oracle, native-domain, or author-supplied independence premise. The changed proof sources contain no unfinished proof, project axiom, unsafe implementation, or external implementation attribute.

### Sequential operation and Main-local derivation

`OutputPrefix.execute` evaluates the parsed term with that row's own original `nested` occurrence table, writes the source adapter's scalar target, and passes the updated complete runtime to the tail. The general commutation lemma equates this operation to evaluation in the initial read state followed by installation. It is not exported as a new program-author assumption.

`Scope.readInput_in` proves the needed scope by induction over the actual `reachedDepth` grammar, then specializes the depth to the existing `file.prefixBytes.length + 2` reader. It covers the parsed term and every original written actual in the complete nested table. It uses lookup bounds for scalar/Boolean names, the descriptor representation for component storage and whole-array forwarding, and the actual source constructors for calls, indexed operands, signed minimum, unary/binary operators, scalar comparisons and Boolean composition. The source-derived pure frame rules out the String/Character comparison branches; no newly restricted source domain is introduced.

`Scope.row_agrees` follows the actual resolved occurrence, formal-order permutation and written arguments by induction on evaluator fuel. It proves equal actual values from the read scope before using the earlier closed body's `CallerIndependent`. That property is obtained from the existing `prior.Valid.localIndependent`, not postulated by the caller or inferred from result-range soundness. Array capture and component/subscript reads preserve every descriptor cell above scalar capacity, including when forwarded through nested calls.

`SourceAt.slots` derives each immediate write address from the matched row's preappend table and accepted `appendProcedureParameter` step. For each scalar kind it increments exactly its own store; output addresses are above the original visible table and at or below the existing capacity. Descriptor cells are strictly above that capacity, preventing collisions. The `skip` and `done` cases retain interleaved non-output formals and empty prefixes. `Slots.install_eq` proves complete runtime equality with `bindArguments`, using the actual evaluated values and their established types.

`ProcedureAt.outputAssignments` derives successful frozen evaluation, fitting values, source-scoped sequential equivalence and the same fitting body-entry runtime. `LocalProcedure.run` now calls `execute` directly, and `ProcedureAt.invocation` explicitly rewrites it with `outputAssignments` before running the body. Return values still come from the written formal cells of the resulting body frame. No arbitrary initialized-output vector has replaced the source RHSs.

### Package derivation

`OutputsAt.sequential_eq` recovers output targets from the exact source row/formal map. Live pre-output slots map either to globals or to source defining positions excluded by `LocalFrame.scalarApart/flagApart`. Inactive slots use `bound + 1 + slot`; source `outputBefore` and the cursor bound put each output formal below that range. Integer and Boolean stores stay distinct. Therefore each output write preserves the entire fixed-layout read `State`, while local-only writes preserve globals, text/input fields and effects.

The equality is for arbitrary bodies and runtimes, so arbitrary admitted call nesting and transitive private-state reads need no additional locality premise: each call receives identical arguments and the same unchanged captured globals. `package_install` uses `OutputsAt.formals` to identify the complete immediate-write result with `bindOutputs`, including empty and interleaved formal lists.

`Initialization.Original.visible` and `.bounded` are newly retained source facts, constructed in `invocation_start` from `invocation_local_scope`, source repositioning and `output_entry.valid`. `Original.enter_eq_frozen` then covers every globals/argument pair, with no fitting or read-agreement premise on the equality itself. `Initialization.enter` directly executes the ordered source assignments. `invocation_start` consumes the equality to prove successful fitting entry for every declared state/formal input; `Initialization.agrees` consumes it on both executions to preserve the existing effect-footprint proof. `ordinary_code` supplies the original prelude to that proof. `Initialization.globals` is independently proved by induction over the sequential execution.

### Public and unused-routine consumption

| Route | Consumed chain |
| --- | --- |
| Main-local, single or packed | `LocalProcedure.run` → `ProcedureAt.outputAssignments`/`invocation` → `append_valid` → `MainWalk.Step.checked` → selected declaration walk and Main execution |
| Package ordinary routine | `Initialization.enter` → source-derived `Original.enter_eq_frozen` → `invocation_start` and `Initialization.agrees` → `RoutineCode.Source.start/sameStart` → `RoutineCode.body`, `Source.sound/writes/localOn` → `physical_ordinary_library` and the installed routine chain |
| Public selected/single | `CurrentSource` → `SourceEndpoints` → `WorkerScanner` → `SelectedCompilation.SourceAssurance`; the retained source reading, declaration walk, closed-callee inventory, execution and outcomes use the repaired installed semantics |
| Public packed | `CurrentSource.packed` → `SourceEndpoints.packed` → `SourceLibraries.execution` → `CurrentTools.CheckedExecution`; installed package library, Main-local declarations, callee inventories, physical reads and execution all refer to the repaired semantics |

For Main-local procedures, `append_valid` is proved at the declaration step for all fitting inputs, before any call is selected. The original declaration walk and `HeaderRoutines` retain even unused declarations. For package routines, `physical_ordinary_library` proves total agreement for every fitting captured state and formal vector before installation; `Installation.Original.prelude` and `RoutineRow.source` retain the physical rows, also for unused routines. The public endpoints do not merely mention a disconnected equivalence lemma.

### Separate endpoint-interface correction pending

The candidate correctly adds the existing `Single.Checked`, `Single.SpecChecked` and `Single.MetadataChecked` gates to both `CurrentSource.selected` and `.single`, preserving their prior correspondence, source-assurance, worker, pipeline, outcome and domain conclusions. The packed theorem retains its prior conjunctions.

However, the accepted low-priority interface item is not fully exposed at this snapshot. `Single.SourceTools.actual_single_file_tools` also returns `Silver.SourceBridge.CheckedSource`, and `Silver.Integer.NativeSourceChecks.checked_source` establishes the separate arithmetic-source aggregate. Neither is a field/projection of `CurrentSource.Correspondence`: the inherited predicate/helper path ends at the different `Output.SourceBridge.CheckedSource`, and the scalar-expression aggregate covers parser helpers rather than `Integer.NativeSourceChecks.CheckedSource`. The two closed theorems are available through imports, but the current public result does not retain them.

The lead accepted the narrow correction: add both aggregates to `SingleSourceChecks` with their existing closed witnesses after the active captured run completes, then check the changed endpoint. This is an interface-completeness issue, not a defect in the repaired F1 equivalence. Final small-diff confirmation remains pending.

### Evidence reviewed and its limits

The reviewer read the retained `lean-focused-evidence.json` and logs directly for these four runs. Each log hash matches its manifest; build and fresh axiom-audit phases exit 0. All use pinned Lean 4.34.1 on Linux x86_64, four Lake workers/four Lean threads, `clean_build=false`, and no separate kernel replay. The logs report only `[propext, Classical.choice, Quot.sound]`.

| Run | Actual focused targets | Modules / audited declarations |
| --- | --- | --- |
| `20261203T222847-901264fe0c0c` | `ScalarOutputPrefixClosedAssignments`, `ScalarCallLocalProcedure` | 822 / 64,844 |
| `20261203T222946-7695ca5f2e33` | `ScalarClosedRoutineNativeFrame`, `ScalarInitializerMainRoutineSteps`, `ScalarInitializerMainWalk` | 1,028 / 86,632 |
| `20261203T222819-c2d3b4effdd2` | `ScalarControlPackageOutputAssignments`, `ScalarControlPackageStartLocality`, `ScalarControlPackageRoutineSource` | 1,264 / 96,512 |
| `20261203T222944-823c0a780a69` | `ScalarControlPackageInstallationAgreement`, `ScalarInitializerPackedObjectWalk` | 1,771 / 203,684 |

Retained registry root: `/home/canto/src/github.com/berkeleynerd/silver/.git/silver-runs/linux-x86_64/78cde64c3e47f2cb/runs/`, with each run's `lean-focused-evidence.json`, `lean-focused.log` and `events.jsonl`.

Both package run manifests independently match all 2,628 captured inputs in the isolated package tree. The four package committed files and generic dependency match those records. Both closed-slice records hash-match all six authored files at `56e3fb2069`; their whole-tree manifests differ from the integrated tree only in the four subsequently integrated package files. `CurrentSourceEndpoints` is captured but is not in those split focused audit closures. These split successes therefore do not establish the combined endpoint or complete source/module inventory. The lead's integrated endpoint check, subsequent small gate amendment/check and complete Lean/source/module/axiom checkpoint remain outstanding at this source-review verdict. Native-input reconciliation and application regressions are also lead-owned, outside this review's proof-run scope.

One minor evidence-reporting correction was sent to the package author: the final caller manifest records 84.744 seconds total, rather than the provisional handoff's 79.020; its 44.161-second build and 7.067-second audit agree. This has no proof impact.

### Final reviewed proof hashes at `fa5734803e`

| File under `proof/Silver/` | SHA-256 |
| --- | --- |
| `ScalarOutputPrefixAssignments.lean` | `908f004a4fd91be3557d099b05837decdad2023508b5296055947867ba05269a` |
| `ScalarOutputPrefixReadScope.lean` | `973802acf15936a269d47037edce1a81d5c5aae9666ef0f0ca3bf55ce9bf0648` |
| `ScalarOutputPrefixReadSource.lean` | `e5e1614c2ed8819e23ad5ce2d4e467831ef44006bd81403cfdf251020caff92c` |
| `ScalarOutputPrefixClosedAssignments.lean` | `5b8073abc14b0412c1f99a1badeea429d6d677dee3bce6634ca7c13bc1609308` |
| `ScalarCallLocalProcedure.lean` | `0d7a170f0d9241801a282a7cdf513af2809a1981585bde91ec56c2830739ae39` |
| `ScalarExpressionCurrentSourceEndpoints.lean` | `a3bf8addc403de51990e635fe016af9867758c63e96c4edfd4dbc7d2b57d00f6` |
| `ScalarControlPackageOutputAssignments.lean` | `76522a5993cc894dead73e8bda11372c308a1c3144df2f91c04a61e640dade02` |
| `ScalarControlPackageStart.lean` | `d954ed900acfa6b650b0347f25bab7be2475eb147ba08e363a41380781d24aa1` |
| `ScalarControlPackageStartLocality.lean` | `a3da50953dac50212d5bb632a955c943baf38d40fc5bc9e99251ecfe3c3a2eb2` |
| `ScalarControlPackageRoutineSource.lean` | `f044c0d2bde5c7599bb3463cde32d57332b85604db28747bde2ed6cfe6c50d47` |

No reviewer tests, proofs or builds were run. No tracked source, issue, publication or CLI memory was changed. The live subthread harness goal was absent; model/effort remain selected Astra Max with independent runtime telemetry unavailable. The earlier provisional section is retained as history.

## Prospective endpoint amendment review, 2026-12-03

**Verdict: accepted for the exact prospective blob; no defect found.** This is a static review of an uninstalled candidate, not confirmation of the eventual commit or managed check.

Candidate: primary worktree `tmp/472-delivery/candidate-preview/proof/Silver/ScalarExpressionCurrentSourceEndpoints.lean`.

- Independently computed candidate SHA-256: `73b5aef3bf766af201e5ea412b1789398946312a12bb87f51151e5e48e29a9c4`.
- Comparison baseline: the endpoint blob at `fa5734803e01a08767f2b8f422cd1f5786afcc4e`, SHA-256 `a3bf8addc403de51990e635fe016af9867758c63e96c4edfd4dbc7d2b57d00f6`.
- The exact diff changes only the `SingleSourceChecks` comment, appends the two missing conjunctions, and appends their closed witnesses to `single_source_checks`.

All five conjuncts are supplied by the matching existing closed theorem:

| Exposed check | Closed witness |
| --- | --- |
| `Single.Checked Silver.Source.outputBodyTokens` | `Single.actual_checked` |
| `Single.SpecChecked Silver.Source.outputSpecTokens` | `Single.actual_spec_checked` |
| `Single.MetadataChecked Silver.Source.outputSpecTokens Silver.Source.outputBodyTokens` | `Single.actual_metadata_checked` |
| `Silver.SourceBridge.CheckedSource` | `Silver.SourceBridge.checked_source` |
| `Silver.Integer.NativeSourceChecks.CheckedSource` | `Silver.Integer.NativeSourceChecks.checked_source` |

The first three retain the same physical Output_Profile body/specification and metadata-selector checks. The fourth contains the original profile specification/implementation, whole-source shape, lexical/member translations and contracts. The fifth contains the actual native scalar specification, full reviewed shape, expression translations, headers and declarations. The records are distinct, and the new conjunctions expose exactly the previously missing aggregates. The witnesses are closed and assembled before the worker/execution/contract variables, so the change introduces no new premise or input-domain restriction.

The `selected`, `single` and `packed` theorem statements and proofs are byte-identical to their baseline blocks. Through the strengthened `SingleSourceChecks`, selected/single gain the two conclusions and retain the existing correspondence, same-source reading, worker, pipeline, execution/outcome and quantifier scope. The packed result and all of its existing source/correspondence/execution conclusions remain intact. No F1 execution, locality or installation proof changes are present.

Installing this exact candidate will resolve the recorded endpoint-interface omission. Closing reconciliation must still establish that the installed/committed endpoint has this SHA-256 and that the applicable focused/complete managed records cover those actual inputs. This reviewer ran no validation command and made no primary-worktree edit, commit or publication; only the existing root review record was updated. Selected setting remains Astra Max; independent runtime metadata is unavailable.

## Actual-commit and complete-evidence reconciliation, 2026-12-04

**Closing verdict: accepted.** The prior F1 reasoning remains applicable, the two-gate omission is resolved in the actual committed source, and the current complete incremental checkpoint covers the repaired proof and actual source bindings. No remaining proof or evidence defect was found in this assigned scope.

The current HEAD was `b8d8e0472768dcfe0b90f76d183532f07136c3e7`. Its only Git delta from `fa5734803e01a08767f2b8f422cd1f5786afcc4e` is the already-reviewed `ScalarExpressionCurrentSourceEndpoints.lean` amendment. Both the committed blob and working file independently hash to `73b5aef3bf766af201e5ea412b1789398946312a12bb87f51151e5e48e29a9c4`, exactly matching the prospective review. No other F1 proof hash changed. There were no working changes under `proof/`, `src/` or `scripts/`; documentation and evidence work was ongoing and is not asserted to be a clean whole-worktree checkpoint.

The reviewer directly read the three retained manifests, corresponding logs and terminal managed events:

| Run | Actual source scope | Result and fresh audit |
| --- | --- | --- |
| `20261203T223356-045d87319f25` | Joined F1 implementation at the three-gate endpoint (`fa5734803e`); target `Silver.ScalarExpressionCurrentSourceEndpoints` | Success; 2,205 imported modules / 229,695 declarations |
| `20261204T000027-330d94d524af` | Exact five-gate endpoint at `b8d8e04727`; same focused target | Success; 2,205 imported modules / 229,695 declarations |
| `20261204T000127-b21bb6ba0e1c` | Exact `b8d8e04727` proof/source inputs; complete target `Silver.Audit` | Success; all 2,521 project modules / 260,567 declarations |

All three build/audit phases exited 0, and all three final managed events report `outcome: success` with no failure keys. The retained log hashes match their manifests. All report pinned Lean 4.34.1, Linux x86_64, warm incremental cache reuse (`clean_build=false`) and no separate kernel replay (`kernel_recheck=null`). The final complete check is an actual complete-project build and fresh assumption/import audit, not a clean rebuild or `leanchecker --fresh` replay.

The joined run used two Lake workers/two Lean threads, a 24,576 MiB process ceiling and affinity CPUs 0–1; its managed resource reason explicitly limits concurrent dense source reductions on the 64 GB host. The amended endpoint and complete run returned to automatic eight workers/eight threads on CPUs 0–7 with no process memory cap or resource reduction. These settings are read from the actual run records, not inferred from defaults.

### Independent inventory and source-binding checks

- Recomputed the source-input digest from each actual manifest. The joined input digest is `4e09cea22fce138915be0dc8cac43513ce023c5746f49af574ac70b81b1caa65`; the only joined-manifest difference from the current tree is the subsequently amended endpoint file. The amended endpoint and complete run share digest `5ca27fdd0474eb39f6279fe0d5ee4b45b82c8bef6a5b59d977e4a5e950f7db14`.
- Independently enumerated the runner's full shared input classes and compared the set with the complete manifest: exactly 2,631 inputs, with no missing or unexpected paths. Every recorded hash matches current bytes, including all 141 native `.ads`/`.adb` source inputs. The 44 permitted generated-certificate candidates are separately captured in the workspace inventory.
- Independently enumerated the project Lean modules, parsed `SILVER_MODULE` lines from the fresh complete audit log, and compared both sets to the manifest: all three sets are exactly the same 2,521 modules. There are no missing, unexpected or merely text-listed/unimported project modules. This includes the new F1 modules, public endpoint, all five source gates, `AuthoritativeSource`, `SourceCertificates`, and the complete audit driver. The focused endpoint closures have 316 fewer modules and are not misreported as complete checks.
- All 2,523 captured complete-workspace input hashes match the actual workspace; Lean/Lake tool hashes also match. The workspace sibling `src` link resolves to the primary worktree's authoritative `src`, not a copied source tree. The inspected handwritten source bindings use `include_str "../../src/..."` for the actual output-profile, profile and scalar specification files. Their source/certificate modules are included in the complete imported inventory, and the runner protects handwritten bindings while separately checking generated candidates.
- The complete fresh audit reports only `[propext, Classical.choice, Quot.sound]` for 260,567 project declarations. The inspected audit implementation checks actual declaration origin, includes private/generated declarations and rejects any other transitive axiom; it also requires kernel type checking enabled. This is the documented standard-foundation claim, without enlarging the external tool/cache trust boundary.

Retained complete evidence is under the registry root recorded above, at `20261204T000127-b21bb6ba0e1c/lean-evidence.json`, `lean-proof.log` and `events.jsonl`. The independently computed SHA-256 of that complete manifest is `02e921672a8c85054f672f6d5daced8524079797d6e7937e228b9a7331773a26`.

No proof, test or build was run by this reviewer, and no tracked source or external post was changed. Only this root review record was updated. The task's source/evidence closing confirmation is complete; native/application-regression reconciliation, documentation/publication and any merge decision are separate lead/delivery responsibilities. Selected reviewer setting remains Astra Max; independent runtime model/effort and token/cost telemetry is unavailable.
