# Protected object integration reviews

These Linux x86-64 reviews cover specific concerns on PR #513. Each report
identifies its original inputs and limits. The changes below are integrated
at `5360f4a3ba`. Complete compiler verification, the whole Lean audit, the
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
