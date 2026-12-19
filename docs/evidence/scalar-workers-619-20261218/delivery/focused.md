# Focused scalar worker verification on Linux x86-64

[Delivery](README.md) · [Native results and contracts](focused-verified.json) ·
[Entity inventory](focused-entities.json) · [Input differences](focus-delta.json)

The nine managed checks used all-mode analysis at level 2 with CVC5, Z3
and Alt-Ergo, 60 seconds and 4,000 MiB per prover. All used the final
policy and matching tool digests. They cover 627 flow and 4,798 proof
checks. These counts overlap the complete compiler proof.

| Scope | Input | Run | Entities | Flow | Proof |
| --- | --- | --- | ---: | ---: | ---: |
| `silver_static_tasks.adb` | `ce1dc1d4d5` | `20261218T233855-d8a9df173a8c` | 21 | 58 | 241 |
| `silver_static_task_reports.adb` | `8232433256` | `20261218T234330-e33a74ee7b3c` | 13 | 24 | 29 |
| `Scalar_Signatures at silver_output_profile.adb:11809` | `8232433256` | `20261218T234525-2b65a9e779f9` | 1 | 2 | 1 |
| `Scalar_Actions at silver_output_profile.adb:11830` | `2d2ec0ce8b` | `20261218T235428-bcc2463a0d9b` | 1 | 4 | 7 |
| `Inspect_Scalar_Tasks at silver_output_profile.adb:11866` | `8dec14b363` | `20261218T235744-1e16a5dae378` | 1 | 5 | 27 |
| `Inspect_Tasks at silver_output_profile.ads:168` | `8dec14b363` | `20261219T000110-4ab3140e3211` | 1 | 6 | 35 |
| `silver_static_task_evidence.adb` | `611deced99` | `20261219T003123-debb3356387d` | 29 | 69 | 140 |
| `silver_catalogue.adb` | `bac926b406` | `20261219T000730-4799ec837058` | 8 | 6 | 27 |
| `silver_library_reports.adb` | `ca2928d74e` | `20261219T031917-83bcdf3cbcb9` | 334 | 453 | 4291 |

The [reader](../../../../src/silver_static_tasks.adb) checks the two
roles and binds the private names and actual arguments. The
[inspector](../../../../src/silver_output_profile.adb) checks signatures,
actions, task order, layout and the dispatch among existing forms. The
[graph](../../../../src/silver_static_task_reports.adb) and
[ALI reader](../../../../src/silver_static_task_evidence.adb) verify direct
targets and both original phases. The [report policy](../../../../src/silver_library_reports.adb)
covers the local slots, message selection, effects, witnesses, mixed
record comparison and normalized audit. The catalogue emits the new
construct identifier. The receipts identify each affected helper,
its containing unit or selector and the checked postconditions.

## Applicability

The reader verification preceded downstream record and evidence changes.
The signature selector covers the unchanged prefix. Four extra lines in
the following action guard were covered by the later action, inspector
and caller checks. The report and catalogue adjustments, ALI grouping,
[driver comment](comment-verified.json), independent auditor repairs
and [slot contract](slot-verified.json) are tracked separately from
generated checkout paths and Alire settings. The affected units use
the updated sources. The production compiler and final report check
share the native bytes of `ca2928d74e`. The last change in
`225b10334b` affects only the reviewed Lean body.

## Initialization repair

The first [whole-unit run](reports-failure.json) failed at 2305 and
6173. An [independent inspection](diagnosis-init.md) identified different
treatment of the same slot function in the executable and specification.
The abandoned information-hiding experiment supplies no evidence.
The Static result contract in `ca2928d74e` preserves the full input
domain and requires the result to be Checks or Local_Witness. Both
generated callers now keep the common function. The matching Lean
rendering accounts for 94 inserted bytes. The focused policy audit
`20261219T014102-93ff51c0b9fc` checked 167,203 declarations.

[Individual checks](slot-focused.json) passed 6 obligations in Local_Slot,
40 in Initialization_OK and 141 in Mixed_Record_Congruence. The matching
focused store received 1,628 solver replies and the three session pairs
from these checks. The whole-unit rerun generated fresh work orders and
reports. It proved both failed sites with the same individual contract
counts. Its 787 diagnostics matched the preceding delivery by rule,
severity, proof method, text and multiplicity. Z3 proved each of the
seven goals on which Alt-Ergo timed out. CVC5 also proved six.
Every focused solver group had a valid result.

## Output source repair

The [generated certificate](lean-cache.json) passed a fresh focused
audit of 87,442 declarations. The integration workspace retained 119
build artifacts after comparing 20 source inputs. The first combined
build nevertheless failed [the complete source equality](source-failure.json).
The [review](review-profile-shape.md) checked the two missing sequences
in the handwritten token list and the three new helpers and dispatch
against the model. The repair retained the original equality. At
`225b10334b`, the [focused bridge check](bridge-check-verified.json)
rebuilt the edited module and the bridge. It passed fresh auditing of
100,718 declarations across 49 modules. Failed runs receive no proof
credit. Lake rehashes reusable artifacts before checking their consumers.

The original combined run recorded the same mismatch in three places.
ProtectedDeclarationActual and ProtectedPackageSpecificationActual
both apply the extracted specifications of the reviewed body to the
generated token stream. Their [joint check](protected-shape-verified.json)
on the repaired input rebuilt both proofs and ProtectedSpecificationExtraction
and audited 114,836 declarations in 227 modules. A [separate check](shape-consumers-verified.json)
of 11 targets audited 96,999 declarations in 1,133 modules. The three
successful checks share a single source digest. The integration
workspace [checked 1,665 files](shape-cache.json) from the bridge and
consumer checks, copying the 118 that differed. It retained its own
checked ReviewedOutputShape artifacts. Fresh module and axiom audits
are required even when the build cache supplies earlier objects.
