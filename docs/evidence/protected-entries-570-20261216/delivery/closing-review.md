# Independent closing review of protected entries

2026-12-16 · [PR #576](https://github.com/berkeleynerd/silver/pull/576) · [#419](https://github.com/berkeleynerd/silver/issues/419) · Linux x86-64

**I found no merge blocker in the bounded delivery.** I reviewed
[4897922e31](https://github.com/berkeleynerd/silver/tree/4897922e31cf20fa892dd0304c182844611daf7a)
against `9dfe91205c1a3ceb4521c5891562d009d2c5e8f4`. The implementation is
`6318cbf5af2a55f43e4c69158c95f31846c9aa85`. The owner retains the merge
decision. Keep #419 open through integration on main.

**L1 · [#583](https://github.com/berkeleynerd/silver/issues/583) · Correction verified.**
The reviewed [run summary](runs.json) split the complete Lean scope
into letters. The journal and receipt both say `complete`. I checked
the proposed replacement, SHA-256
`84579294b9db57237f2d607159400d7ad1a349f6556b1ad728455bc2d349c8d5`.
Only that field changed. I matched all 85 outcomes, scopes, intervals
and allocations to the journals, allowing relative project paths.
Concurrent reservations were disjoint and peaked at eight CPUs.
The correction affects no proof input or result.

## Applicability of the evidence

- The native build and full proof `20261216T033516-864e3dfe0e15` at
  `25de3694f3` shared 2,734 inputs. I rehashed both installations'
  build inputs and tools. Only checkout paths and the Alire update
  timestamp differ. The [input comparison](input-comparison.json) holds
  for all 3,406 tracked files. Only `StaticTaskProjection.lean` changed
  before the implementation commit. Lean and the affected tests captured
  its final bytes.
- I checked the [warm proof](native-full-inventory.json), donor receipts,
  solver manifest digest, matching lock, tools and policy, 305 regenerated
  and 48 new Why3 sessions, and all 87 live and retained reports.
  All 37,377 goal nodes were marked proved. The 16 [focused selections](focused.md)
  preceded the full run and matched its owners and check sites. All 85
  units retained full implementation coverage. The 80 specification-only
  entities matched the prior approved import and vendor declarations.
- All 2,447 flow checks, 21,416 proof checks and 6,842 diagnostics matched
  SARIF by location, owner where present, rule, message and disposition.
  External markers appeared only on the four documented advisory classes.
  Every one of the 67,764 solver groups had a valid answer, including
  groups with one of the 19 timeout or memory results. The configured
  60 seconds and 4,000 MiB do not give a wall-time bound.
- The [complete Lean run](lean-complete-verified.json) and focused run
  had identical sources, workspace inputs and tools. The focused imports
  covered all 62 changed Lean files. I rehashed all 18,160 final artifacts
  and compared the fresh audit log with the 3,028 project modules. The
  291,943 declarations used only `propext`, `Classical.choice` and
  `Quot.sound`. This was an incremental build without independent replay.
- I accept the [regression review](regression-review.md). I matched both
  test logs, receipts, input maps, binaries and final method sets. The
  1,023 retained and 79 fresh passes cover 1,102 distinct methods and
  all 103 samples. The later documentation and evidence diff preserves
  both extracted tutorial lessons and all manifest references. I checked
  new local links, fragments and whitespace.

## Scope and limitations

I checked #570–574 and #577 against the [implementation review](implementation-review.md),
[language](../../../../language.md#protected-entry-barriers), catalogue,
sample and [finding dispositions](../../../protected-entries.md#review-and-tests).
The finite route rejects either entry header (#578). The Python repairs
for #579–581 have passing rejection controls. For #582 the
[combined theorem](../../../../proof/Silver/StaticTaskProjection.lean#L155)
obtains uniqueness from admission. With a null Main, two direct loops,
both operations covered and no nested calls, exactly one worker can
reach the entry. Waiting disables another submission. Service uses the
updated state under exclusion and may precede the caller's resumption.

I matched all 13 [producer controls](../README.md) and 131 blobs,
including the mailbox originals, paired ALI files, runtime and binder
digests, and both event object layouts. The accepted mailbox and failed
two-caller control both contain queue operand zero. The caller rows
differ. Bounded observation establishes persistence and external stop.
No fairness, transfer deadline or eventual opening follows.

The [tool and runtime assumptions](../../../trusted-boundary.md#static-task-boundary)
and [#542 qualification](../../../assurance.md#static-tasks-and-persistent-loops)
remain. The physical comparison takes worker interpretations and storage
as parameters. Delivery reaches the publication request. Clock support,
integrated assurance and the Jorvik reassessment remain with #420–422.
The [Rosetta assessment](../../../../rosetta/assessment-protected-entries-20261216.md)
and 17 stage records add only `protected-entry-barriers`. Events still
needs a timed signal. No native macOS validation is claimed.

## Review accounting

The lead selected GPT-6.3 Astra at Max effort. Runtime model, effort,
attributable token usage and cost were unavailable for independent
confirmation. This read-only review used guest CPUs 0–7. I ran no
builds, tests or proofs. From 13:53:08 to 14:01:31 UTC, 503 seconds elapsed.
