# Protected object integration reviews

These Linux x86-64 reviews cover specific concerns on PR #513. Each report
identifies its original inputs and limits. The first round covers the changes
through `5360f4a3ba`. The December 13 follow-up covers repairs through
`aff6ab568e`. Complete compiler verification, the whole Lean audit, the
full regression suite and independent delivery review remain pending.

## Admission and report handling

The [native review](lead-review-native-417.md) found a hidden Boolean
literal that could pass admission. The [visibility repair](../component-literal/)
checks names at the declaration, before installing the new component.
It includes the counterexample, proof results and adjacent controls.

The same review found wrong numeric owners, displaced flow witnesses
and direct calls recorded under a protected action. The
[report recheck](lead-review-repairs-511.md) confirms the original repairs
and identifies a residual case where both the owner and the file change.
Commit `972ceb32e5` reserves the full protected specification span,
including private bounds. The [report controls](../../../../tests/test_protected_reports.py)
exercise both readers. [Runtime edges](../../../../src/silver_protected_report_evidence.adb)
retain their actual owners.

## Source and execution proofs

The [early review](lead-early-proof-review-417.md) required coverage of
the protected obligations on the same job used to build the artifact.
The [tool recheck](lead-tool-rereview.md) confirmed the inventory and
job changes and found two gaps in the receipt argument. The
[receipt review and addendum](receipt-recheck-417.md) cover the
file-derived receipt, direct and runtime masks, getter sites, name widths
and exact proof step. The [external assumptions](../../../trusted-boundary.md#library-level-protected-object-boundary-under-verification)
include the producer's identification of retained original sites.

The [ordered execution recheck](ordered-recheck-417.md) confirmed the
updated completion theorem. It identified a Boolean assignment where the
getter could disappear from the trace. Commit `a2900a427f` requires the
getter visit, and `76f434cf50` fixes the source readers throughout the
receipt traversal. The addendum rechecks the two-statement example.

## Focused integration controls

| Linux managed run | Scope and result |
| --- | --- |
| `20261213T001721-12771ba38404` | Ordered execution and report sites passed with a fresh audit of 132,718 declarations. |
| `20261213T001651-fdf109618d08` | ALI name widths and emission passed with a fresh audit of 144,144 declarations. |
| `20261213T002430-ae616d6c99ff` | All 16 source policy tests passed after updating the checked-in certificates and separating the five driver and report file bindings. |
| `20261213T002714-c5d82acc5499` | The authoritative source facade and its 47 file bindings passed the focused audit. |
| `20261213T002645-3449667828a2` | The dense protected package at 4,096 bytes passed admission, proof, build and execution with a 16 MiB stack. The extra byte failed admission. |
| `20261213T002852-32b155300e00` | Four tests passed for completion order and singleton count, writable aliases, ordinary selection and observable mailbox mutations. |
| `20261213T002934-08a6c55dd1ce` | The real driver with substitute tools and retained reports accepted the intact control. A missing configuration blocked build. Changed configuration bytes after build blocked publication. |

The last three rows use the native sources from `02921c309e` with the
individual test changes integrated in `c93288ee15` and `5360f4a3ba`.
The [assurance account](../../../assurance.md) describes what the
candidate proofs claim. Example results apply to the exercised inputs.

## December 13 follow-up

The [execution review](execution-review-513.md) at `2880e51fcc` accepted
the single-caller trace, including getter placement, wrapper expansion,
copy-back and locking. The [artifact review](artifact-review-513.md)
identified a root substitution and a hard-coded tool patch. In the protected
route both report readers now reject the package root and Main as assumption
targets. They still allow claims owned by those roots. The ALI check accepts a
common canonical FSF 16.1 patch across both units. The Python auditor checks
the SARIF release as well. The retained real producers use 16.1.0. The
16.1.12 variant is a synthetic control.

The [recheck](review-repairs-513.md) accepted both repairs at `a5c5d5561b`
and found that an individually permitted reference could duplicate a token
or leave half of a retained call's assumptions. In `20261213T010128-57cf2efd21d0`
both readers accepted all six corruptions. The [follow-up review](pairs-rereview-513.md)
accepted the per-target check in `aff6ab568e`, including the independent raw
and bounded specifications and the projection argument. The [producer account](../../../protected-objects-report-capacity.md)
describes the exact combinations. The [stack record](../stack/) covers the
separate recursive Boolean reader repair.

| Focused Linux run | Result |
| --- | --- |
| `20261213T004407-6e34943b097d` | Four failures reproduced the two root substitutions in both readers. |
| `20261213T004755-b92b3a1f70d6` | All 32 then-current report tests passed with the root guard. |
| `20261213T005045-eb678e25dd31` | The version reader and observed receipt passed a fresh focused Lean audit of 231,740 declarations. |
| `20261213T010019-4806ad2c0a3d` | GNATprove discharged all 242 checks in the protected report evidence unit. |
| `20261213T005630-d127d5115925` | The Boolean candidate, expression semantics and reviewed shape passed a fresh focused audit of 23,724 declarations. |
| `20261213T010237-39645f25df65` | All 18 Python report methods passed after the assumption-set repair. |
| `20261213T010503-20f402613ef3` | All 38 Python and native report methods passed on the combined repair, including the original reports, reordering and whole-edge elimination. |

The scoped independent reviewers and the proof designers were assigned
GPT-6.3 Astra Max. GPT-6.2 Sol High prepared the stack guidance. Exact
backend effort, token and billing telemetry were unavailable. These static
reviews and focused runs leave the joint delivery checks open.
