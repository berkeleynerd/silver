# Regression coverage on the scalar worker inputs

[Delivery](README.md) · [Method lists and receipts](regression-verified.json) ·
[Input comparison](input-comparison.json) · [Reuse policy](../../../../development.md#proof-loop-and-validation)

The unfiltered run at `611deced99` passed all 1,134 then-current
methods. After repairs the inventory at `225b10334b` has **1,136
distinct methods**, including 43 inherited invocations. Each row
passed without skips. Later rows supersede earlier results for every
overlapping method. Each method contributes once to the final count.

| Scope | Revision | Run | Test seconds | Passed | Credited |
| --- | --- | --- | ---: | ---: | ---: |
| Unfiltered | `611deced99` | `20261219T003553-4f38b8587964` | 13,751.508 | 1134 | 856 |
| Audit and sample checks | `13099d3d17` | `20261219T004802-8a2e9a4b62e4` | 677.546 | 138 | 124 |
| Driver fixtures | `3194186198` | `20261219T011114-739c83532469` | 78.817 | 21 | 2 |
| Report policy and Lean inputs | `ca2928d74e` | `20261219T022614-175bb598ef17` | 447.436 | 152 | 137 |
| Reviewed output shape | `225b10334b` | `20261219T042545-15775fc0cb3f` | 294.351 | 17 | 17 |

## Why earlier results apply

* The [first review](review-regression-scope.md) checked the complete
  inventory against the auditor change, added tests and replay inputs.
  It identified further platform, source scan and import tests through
  shared fixtures. The profile and sample controls include both worker
  orders. The initial interrupted suite receives no credit.
* The [driver review](review-regression-driver.md) traced the changed
  explanatory comment through the renderer and source checks. The
  [compiler comparison](comment-verified.json) found identical binaries
  after removing debug information from copies.
* The [slot review](review-regression-slot.md) traced the new contract
  into report, shared build and Lean fixtures. The [new compiler](slot-verified.json)
  has identical code and data sections. Four binder version bytes
  differ after removing debug data. Both [sample products](product.md)
  retained the original executable hashes for their respective orders.
* The [final review](review-regression-shape.md) traced the edited
  ReviewedOutputShape into 13 platform methods, two tree scans and two
  Compose source dependency tests. This supersedes 15 results from
  the preceding repair and two from the unfiltered run. The last
  two suites differ only in that Lean input. Both use the verified
  production build at `ca2928d74e`.

The Linux runs used a 65,536 KiB soft stack. Reconciliation checked
the selected method IDs, original tool and binary digests, exact
invocations, worker reservations, journal outcomes and terminal test
logs. The last suite captured 3,526 inputs including 3,518 tracked
files. The independent fixture inventory covers 899 files. The sample
manifest contains 106 samples, nine protected and six persistent.
The complete proof and axiom audits have separate evidence.

During packaging the journal inventory initially counted an earlier
two-test run in the regression checkout as a second complete success.
The corrected comparison selects the single unfiltered success by
scope and checks every credited run against its actual filters. The
two-test run contributes no results to the total.
