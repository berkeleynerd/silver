# Independent implementation review of periodic workers

## Scope and disposition

I reviewed draft #593 for #420 and #586–590 on Linux x86-64 at
`83dd73d4c2c796979713ede2c07409022ba52fe7` against
`41843ea1b70f489bac6294a0186ce6b3fb9e9937`. This includes the mixed
reference repair, both report checker repairs and the latest reader and
physical-source changes on that branch. I used the Oracle, the current
language and capability records, the issue criteria, the planning rules,
the earlier timing and policy reviews and the static task review precedent.

**One open proof finding, #597.** I found no additional implementation
blocker. The proposed scope text addresses a separate documentation item
once incorporated. This round covers the implementation and retained
sample evidence. A disposition on merge readiness still depends on review
of the repair and validation on applicable inputs. Keep #420 open through
integration. No merge, Oracle change or successor implementation is
included in this review.

## Findings

1. **Prove the seven worker witness scans over one list.** In
   `src/silver_library_reports.adb` lines 2107–2138 and 2349–2371, the
   periodic package case combines row validation with seven exact
   witness scans of the same worker proof array. A declaration check
   matches by worker and rule. A time witness must belong to worker one,
   have neither declaration rule and map to the requested body slot.
   `StaticTaskPolicy.lean` lines 40–76 proves the declaration scans.
   `PeriodicPolicy.lean` lines 121–153 requires a permutation of slots
   three through seven. `StaticTaskProjection.lean` lines 33–45 and
   86–93 supplies these checks with separate row fields.
   `StaticTaskPolicySource.lean` lines 25–59 and 281–293 accounts for
   the concrete branch in the source rendering. I found no corresponding
   equivalence between the newly admitted scans of the original decoded
   list and the two projected checks. This is a gap in the argument for
   #589, with no observed discrepancy on genuine reports. The distinction
   also matters in the earlier #418 review in
   `docs/evidence/static-tasks-547-20261215/delivery/policy-review6544.md`.

   The repair should derive the equivalence in both directions for
   arbitrary decoded worker lists, including interleaving, missing rows,
   duplicates and bad slots. Preserve the common validity conditions,
   show why each class cannot satisfy the other class's scans and use
   the result on the same observed package report at delivery. Keep
   ordinary workers and Main separate. The lead recorded this as #597.

2. **Explain the deferred forms at closure.** The final section of
   `docs/periodic-workers.md` at the review pin describes Events and
   points to #421. The planning rules also request dispositions for the
   other identified limits. I checked the proposed replacement
   `limits.md` with SHA-256
   `e60f1c646890deca88157f2fe3b61b79db19e7e6358fcde8e53d84c6f9b4e1b8`.
   It gives reasons for fixed periods, placement, excluded operations,
   one-shot waits, callers, entries, output, priorities and scheduling
   limits. It distinguishes #421 composition from #422 assessment. This
   resolves the concern on inclusion. The Rosetta reassessment counts
   eleven tasks and zero stage advances. Events still lacks a waiting
   peer and manual reset in the same program.

## Source and delivery

Lean file names below refer to `proof/Silver/`. I compared the changes
in `src/silver_output_profile.adb`, `src/silver_static_tasks.adb` and
the catalogue with the language, sample, source shapes, worker reader,
accepted inventory and delivery theorems.

* `Inspect_Tasks` charges the three original units separately. The two
  subtractions and addition contribute to the existing operator budget.
  `Task_Context` selects only the exact time context on the package body.
  A malformed context cannot pass the following mandatory header.
  Declaration count, protected target, context, hiding and end-name
  checks restrict the timed branch to one worker, one singleton procedure,
  no entries and a null Main. The positive decimal millisecond literal
  fits Integer. The reserve, update, delay, call and loop are fixed.
* `PeriodicReader`, `PeriodicSourcePositions`, `PeriodicSource` and
  `PeriodicSourceBounds` connect the scans, positions and physical bounds
  to the selected worker. The five distinct body sites are the selector
  dot before Milliseconds, the first minus, the dot before Seconds, the
  second minus and the plus. I checked the changed
  `ReviewedOutputShape` together with the rendered commands,
  `InspectNative.correspondence` and the physical header and
  worker equalities in `StaticTaskPhysical`. The context flag comes from
  the body prefix and original start position.
* `PeriodicAccepted` distinguishes the original untimed source and the
  timed source. The ordinary delivery theorems now require zero period.
  In `PeriodicDelivery`, `clock_delivered` and `physical_clock_delivered`
  require the active form and the periodic tool contract. The periodic
  pipeline relates the source, generated obligations, tool results, build
  and compiled traces. It retains the existing physical interpretation,
  storage and external tool assumptions. The inherited #542 limitation
  on a closed physical witness remains material. An accepted publication
  request alone does not establish that installation succeeded.

## Arithmetic and execution

I checked the time, prefix, history, runtime, safety, obligations,
pipeline and accepted-source arguments against the selected GNAT sources,
the driver language and the documented trusted boundary.

* In nanoseconds let U be the largest signed 64-bit value, D be
  15,811,200 seconds and H be U minus D. Every accepted span p is
  positive and smaller than D. The signed conversion and subtraction
  bounds cover the admitted domains. The last permissible start H minus
  p reaches H exactly. One nanosecond later the guard already fails and
  leaves the deadline unchanged forever. This separates the usable
  bound from the larger representation bound U minus p.
* For an internal sample c at least the prior deadline, a future
  request t satisfies c < t ≤ H and t ≤ c + D. The runtime cap then
  fits and cannot shorten the wait. For c above H the request is due.
  In the reviewed Linux binary the unchecked cap addition and signed
  minimum still leave a due request in that case. This relies on this
  implementation and the documented clock and service assumptions.
  `Partition.linux_wait` restricts physical clock samples to the
  nonnegative part of the abstract signed domain.
* The history accounts for expiration, catch-up, the one outstanding
  release and exhaustion. The worker waits outside the protected action.
  Erasure preserves the protected safety argument. The contract does
  not guarantee progress, fairness, a deadline or physical realization
  of every abstract schedule.

## Reports, regressions and retained evidence

* The changed ALI logic compares both phases and checks the worker,
  lock, timing dependencies and exact action before projection.
  I compared the 39-field worker effect record and the saturating
  tail scan with the Lean groups and native scan. The periodic branch
  has eleven additional timing slots in the package and only unit
  evidence in Main. The report estimate of 87,746,735 bytes fits the
  268,435,456-byte ceiling under the stated producer assumptions.
* For #594, the mixed Effects and AoRTE lists now keep target identity
  and claim identity. The allowed targets are the action and the five
  selected external operations. The split, scan equivalence and driver
  result in `PeriodicReferences` and `StaticTaskProjection` connect
  the projections to the original reference lists. This agrees with
  the separate mixed-reference review. #597 concerns a different array.
* For #595, the independent checker now rejects noncanonical numeric
  goal suffixes, including the leading-zero mutation. For #596, a task
  owner or task-kind global record in Main fails, and the package
  removes only its direct worker row. The test changes cover both ALI
  phases and both auditors. I also inspected the static task inventory,
  execution, evidence, reports and periodic audit test changes.
* I recomputed all 98 decompressed blob identities under
  `docs/evidence/periodic-workers-586-20261217/`. I matched all 26
  SHA-256 entries of `product.json` against the sample and retained
  `program-2gznuI` workspace and matched the separate compiler digest.
  I compared the retained linked instructions for the worker and cap
  calculation with the account of the binary. The unmodified observation
  records twelve Boolean changes in 600 samples and external termination.
  The twelve controlled traces use synthetic service returns. The probe
  named `guarded-late` checks multiline trivia. None of these establishes
  schedulability or validates the kernel implementation.

## Review status

No builds, proofs, test runs or worker interventions were made in this
review. The pending checks are the proof repair and final applicability
of the managed native proof, current profile certificates, joined Lean
results, regression coverage and integrated audits. The retained sample
and focused results cannot substitute for those checks.

The selected reviewer was GPT-6.3 Astra at Max effort. Independent
runtime confirmation of model and effort, token counts and cost were
unavailable. The implementation review spanned 8 minutes 40 seconds
between 02:06:48 and 02:15:28 UTC on 2026-12-17.
No native execution time was incurred by this reviewer. The live harness
goal was unset.

## 2026-12-17 · Review of the #597 repair

I reviewed the exact delta from
`83dd73d4c2c796979713ede2c07409022ba52fe7` to
`e29c5d2de1b771ab5671bfe09534f360dcd67260`, including
`bdf6c785b0`. **Both implementation review findings are addressed.**
I found no further blocker in the delta. The change affects three Lean
files and the two explanatory documents. It leaves the Ada verifier
and its admission rules unchanged.

* I compared the decoded logic with `src/silver_library_reports.adb`
  lines 1068–1079, 2107–2138, 2349–2371, 2425–2433, 2587–2595,
  2935–2949, 3403–3408 and the raw branch at 4014–4022. In
  `PeriodicWitness.lean` lines 15–83, one list retains the worker's
  decoded declaration and range rows, including failed checks. The
  active case requires a package, one worker and a positive period.
  The owner, rule exclusions, site selector and opening and closing
  states of the scan agree with the native choices. A second hit fails
  and a closing bracket without a hit fails.
* Lines 85–157 preserve multiplicities through projection and compare
  declaration scans with the existing exact predicate. Range rows
  cannot match a declaration rule. With timing disabled the original
  checks suffice exactly when there are no worker range rows, over the
  admitted bound of two workers. For Main, `main_empty` also excludes
  the declaration rows.
* Lines 159–236 exclude both declaration rules from each time pass.
  Validity supplies the owner and excludes slot zero. The proof counts
  every slot, including the absence of keys outside three through seven.
  `run_iff` and `decoded_iff` give both directions for arbitrary ordered
  lists. A missing slot cannot be replaced by a duplicate, and a
  declaration at the same numeric offset cannot count as a range.
  The validity conditions are part of the equivalence. They are used
  locally to justify the time counts.
* In `StaticTaskProjection.lean` both columns are now functions of
  `proofRows`. The proof of `assessed_witnesses` uses the successful
  declaration and timed checks from the same package flags.
  `PeriodicDelivery.lean` includes the resulting seven scans in the
  invocation for the same job, worker, path and observation as the
  generated range checks. The physical theorem carries that result
  through. Decoding, entity resolution, unsupported rules and unrelated
  rows remain within the stated common SPARK policy boundary.
* The scope section in `docs/periodic-workers.md` matches the reviewed
  replacement byte for byte. Its links and reasons cover the scope
  item above. The two documents accurately describe the decoded scan.

The focused witness log records a failed first build and a successful
second build and axiom audit. The lead identified the latter as
`20261217T022254-6bd0b9405719`. I also read the successful provisional
`api6` log. The three repaired files in that checkout and the standalone
witness in its own checkout match the reviewed bytes when inspected.
The provisional integration used an earlier output dependency. Final
evidence applicability, including integrated validation and regression,
remains open. I ran no build, proof or test and changed no running job.

This follow-up used the same selected GPT-6.3 Astra Max role.
Runtime confirmation of model and effort, token counts and cost were
unavailable. Review clock readings spanned 92 seconds from 02:25:57
to 02:27:29 UTC. This reviewer incurred no native execution time.
