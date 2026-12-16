# Focused Linux checks for protected entries

## Native contracts

Each selection below used the managed compiler policy on Linux x86-64
with two workers, 60 seconds and 4,000 MiB per solver. The counts
come from the selected SPARK reports and their terminal journals.
The catalogue was checked at [`9fbbaa34d8`](https://github.com/berkeleynerd/silver/tree/9fbbaa34d8a6bb5d298130b3ed8519960a0c58b6).
All other selections were checked at [`2e4b08785c`](https://github.com/berkeleynerd/silver/tree/2e4b08785cd5c85ef609aa7eb7770a6aebd43083).
The selected source file and its companion public declarations, where
present, matched the [full native input](https://github.com/berkeleynerd/silver/tree/25de3694f3b41c39061e9434d4565e6326bbc835).
The workspaces and the independent Python auditor changed between
checks. The native application evidence policy stayed fixed.

| Whole unit or complete subprogram | Managed run | Entities | Flow | Proof |
| --- | --- | ---: | ---: | ---: |
| [`silver_static_task_evidence.adb`](../../../../src/silver_static_task_evidence.adb) | `20261216T020915-35b61b01230b` | 17 | 46 | 84 |
| [`silver_catalogue.adb`](../../../../src/silver_catalogue.adb) | `20261216T023301-1832cb4500e6` | 8 | 6 | 27 |
| [`Inspect_Tasks`](../../../../src/silver_output_profile.ads#L168) | `20261216T033258-23198435f923` | 1 | 6 | 34 |
| [`Procedure_Or_Entry`](../../../../src/silver_output_profile.adb#L10357) | `20261216T021030-9db43764d0ab` | 1 | 2 | 5 |
| [`Entry_At`](../../../../src/silver_output_profile.adb#L10369) | `20261216T021125-343ee7ca6005` | 1 | 2 | 2 |
| [`Barrier_Name`](../../../../src/silver_output_profile.adb#L10374) | `20261216T021227-2d869ead769f` | 1 | 2 | 6 |
| [`After_Barrier`](../../../../src/silver_output_profile.adb#L10389) | `20261216T021325-a3dfda94c0e4` | 1 | 2 | 5 |
| [`Entry_Free`](../../../../src/silver_output_profile.adb#L11621) | `20261216T021427-3938e186b043` | 1 | 2 | 4 |
| [`Valid_Task_Entries`](../../../../src/silver_output_profile.adb#L11786) | `20261216T021522-277527c909b3` | 1 | 3 | 7 |
| [`Package_Signature_At`](../../../../src/silver_output_profile.adb#L10401) | `20261216T021650-fa9692fdc35d` | 1 | 14 | 68 |
| [`Analyze_Application`](../../../../src/silver_output_profile.adb#L11628) | `20261216T023453-9e4f30fd4211` | 1 | 5 | 29 |
| [`Protected_Spec_At`](../../../../src/silver_output_profile.adb#L10618) | `20261216T024524-e0dcf5a25236` | 1 | 7 | 35 |
| [`Package_Spec_At`](../../../../src/silver_output_profile.adb#L10686) | `20261216T025426-df559de2f7bd` | 1 | 9 | 38 |
| [`Package_Completion_At`](../../../../src/silver_output_profile.adb#L11157) | `20261216T030524-58940715015d` | 1 | 15 | 46 |
| [`Protected_Body_At`](../../../../src/silver_output_profile.adb#L11344) | `20261216T032134-d394c37367f3` | 1 | 6 | 27 |
| [`Package_Body_At`](../../../../src/silver_output_profile.adb#L11401) | `20261216T032729-42036111a732` | 1 | 7 | 31 |

The entry introducer, barrier and cursor helpers feed the signature,
protected spec, package spec, completion and body readers. `Entry_Free`
guards finite package acceptance. `Valid_Task_Entries` checks the two
original introducers, the private Boolean cell and the selected targets
on the task route. The complete ALI unit includes the entry discriminator,
field scanning, row matching, graph census, paired reads and assessment.
The catalogue unit includes rule, token and composition output.
The 16 selections contain 134 flow and 448 proof checks. They are
scoped results and overlap the integrated verification.

The first `Inspect_Tasks` attempt, `20261216T023807-986d28c63d92`,
selected the body at line 11807. GNATprove reported 40 successes, but the
runner found no fully analyzed entity there. The selection failed.
Selecting its public declaration at line 168 gave the verified result above.

## Lean development checks

These three runs exercised separate branches. Each built on Linux
with Lean 4.34.1 and two workers, then freshly audited imported declarations.
The only permitted foundations were `propext`, `Classical.choice` and
`Quot.sound`. Each row describes its own dependencies.

| Selected work | Managed run | MiB per process | Modules | Declarations |
| --- | --- | ---: | ---: | ---: |
| Admission, entry headers and signature model, 13 targets | `20261216T022003-b3e269fb0919` | 12,288 | 474 | 59,103 |
| Queue histories, mailbox and tool pipeline | `20261216T022428-3a7c66bd0314` | 16,384 | 2,109 | 220,761 |
| ALI graph source and report projection | `20261216T024712-198cdc7ac455` | 24,576 | 2,270 | 238,527 |

Reader iteration corrected the cursor-bound split, declaration scopes,
normalization and renderer equations. Queue iteration corrected tactic
and list arguments, schedule reductions and a linter error. ALI iteration
corrected width arguments, byte dispatch and the decision procedure.
The first graph source check began rebuilding stale #418 dependencies.
It was interrupted and those dependencies were replaced by matching
copies between jobs.

The exact ALI body equality hit the 12,288 MiB Lean threshold in
`20261216T023709-231f13ccc28f`. The 24,576 MiB retry
`20261216T024034-d9087fae35f8` was stopped when byte comparison found
a missing 143-byte Ada comment. Restoring it and grouping the 121
ordered fragments with `List.flatten` retained the kernel equality
for all 23,645 bytes. The successful graph source build took 13 seconds.
Neither unsuccessful attempt supplies assurance.

The [admission review](../admission-review.md) checks the regenerated
output-profile leaves, joins and tokens. The [ALI proof review](../ali-proof-review.md)
separates agreement with the supplied worker list from the caller
uniqueness obtained at admission. See also the [policy findings](../policy-review.md)
and [repair review](../policy-recheck.md).

## Integrated Lean checks

The reader run `20261216T022210-8fbe5f18d892` built all eight
output-profile line modules, their joint certificate and the new
admission helpers. A separate package-object equality at
[`ApplicationPackageDeclarationsObjectSourceCandidate.lean`](../../../../proof/Silver/ApplicationPackageDeclarationsObjectSourceCandidate.lean#L131)
exceeded 12,288 MiB. All 939 tokens and 6,226 bytes matched.
The same sources passed at 24,576 MiB in
`20261216T042340-9e950ad584b9`. Three modules rebuilt. The fresh
audit covered 2,143 modules and 224,151 declarations.

[The combined theorem](../../../../proof/Silver/StaticTaskProjection.lean#L155)
links the census and the unique caller on the actual admitted program.
Linux `20261216T043630-89555076fb8c` passed on the first attempt with a
fresh audit of 2,277 modules and 239,441 declarations.

At `6318cbf5af` [integrated focused validation](lean-focused-verified.json)
used 12 targets whose imports include all 62 changed Lean sources.
Run `20261216T044141-7cf965b98129` built with two Lake workers and
two threads per process on guest CPUs 2–3, at 24,576 MiB per process.
The build took 15,639.743 seconds. A fresh 13.857-second audit covered
2,718 distinct modules and 267,320 declarations. The same three
foundations were permitted throughout. The first local comparison
expected a scope label where the journal records the sorted target list.
Checking the exact list, recorded command order and receipt scope
resolved the discrepancy. The managed build and audit both passed.

[Private dependency copies](lean-seed.json) included 1,332 module
families from the #418 complete run, 1,175 additional reader families
and 53 additional projection families. Every eligible family in the queue
checkout was already present. The lead checked the source and dependency
bytes, tool identities and copied files before use. Lake rehashed the
working copy. The receipt comparison covered all 3,144 shared inputs,
3,030 workspace inputs and 17,240 compiled artifacts. The complete
project checkpoint is recorded [separately](README.md).
