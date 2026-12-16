# Independent closing review of #584

2026-12-16 · Linux x86-64 · [PR #576](https://github.com/berkeleynerd/silver/pull/576) · [#419](https://github.com/berkeleynerd/silver/issues/419)

**I accept the repair for the qualified Linux runtime. I found no remaining merge blocker.**
I reviewed `48cf406cc95a682da96736171ec77c7608c27d23` against the
published `8ef607ef83ca21f29d977a660ff6bac1a76be192`, based on
`9dfe91205c1a3ceb4521c5891562d009d2c5e8f4`. I retained the
[prior review](../delivery/closing-review.md) for unchanged work.
The owner decides whether to merge. Keep #419 open through integration on main.

## Entry completion

I matched both external reviews to their [receipts](review-receipts.json)
and checked their [disposition](reviews.md). Fable U1 identified a real gap
in applying the queued-step rule. The original worker could leave a single
sleep without checking completion. I found no additional defect in the
remaining suggestions or in the corrected account of Carbon's claims.

At `d9a37489c5` the driver and Lean rendering agree on all 426 configuration
bytes. The project selects them for proof and build. The original snapshots,
runtime files and configuration comparisons remain in place. Jorvik with
seven explicit restrictions retains the Ada 2022 D.13 Ravenscar requirements
for this fragment. Sequential elaboration remains explicit. The partition
limit still rejects the two-caller control. Source topology establishes the
sole caller even with a zero ALI queue operand. The Oracle and admission
rules are unchanged.

I verified the [four production cases](controls.json) against their
author units, six runtime files, reports, both ALI phases, compiled
restrictions, binders and linked instructions. Each uses the general entry
call. A pending caller rechecks state under the task lock after each wake.
Service executes the action on the updated state under exclusion. Completion
can wake the caller before unlock, but record reuse requires a new acquisition.
This preserves the one-place queue even with permanent closure. I checked
the separate test link and log for four simulated early returns followed by
a fifth wait attempt by the same worker at the same site. This gives no
evidence of fairness, eventual transfer or a deadline.

The environment task still sleeps once after Main. I checked the activation
count and final signal, the master path, the installed libc digest and its
wait branches against the [runtime review](runtime-review.md). The conclusion
depends on the pinned glibc 2.41 behavior, fresh condition, functioning
primitives and absence of cancellation, interposition or other notifications.
The worker control does not validate this separate wait. Requalify a changed
runtime or libc. The [external premises](../../../trusted-boundary.md#static-task-boundary)
for resources, producer fidelity, bounded proof completion and compilation
correspondence still apply, as do the [#542 qualifications](../../../assurance.md#static-tasks-and-persistent-loops).
This review supplies no macOS evidence or expansion into #420–422.

## Validation and reuse

- I matched both focused native site and owner inventories to the
  [forced full run](native-full-inventory.json), both builds to their
  receipts, and all 87 live and retained reports to provenance. The 85
  units covered 1,563 entities, 2,447 flow and 21,416 proof checks.
  I counted a valid result in each of 67,764 attempt groups. I accept
  the [warm-cache reconciliation](cache-review.md). The failed supplemental
  inventory assertion confused new work orders with changed session files.
  It left no proof obligation unresolved.
- The initial and final focused and complete Lean journals, logs and
  manifests agree. At `71762c795d` the [complete incremental audit](lean-complete-verified.json)
  covered 3,028 modules and 291,943 declarations with only `propext`,
  `Classical.choice` and `Quot.sound`. I matched every audited module name,
  3,144 shared inputs, 3,030 workspace inputs and the 159 common native
  inputs. I rehashed 442 selected Lean artifacts and both tool binaries.
  The only change between complete audits was the selection comment.
  No independent kernel replay is claimed.
- I reconstructed all [1,104 methods](regression-final.json) in 104 classes
  across 77 modules, including 43 inherited methods. The full run at
  `9ac6baf936` and the 45 reruns at `97ac907392` each have a successful
  terminal event, zero test exit and an individual pass for every selected
  method. Neither run skipped or failed a method. The new barrier, shadowing,
  binder and paired ALI controls passed. The 103 samples include six protected
  cases, three of them persistent.
- Both test runs used CPUs 6–7, a 65,536 KiB stack, private test storage
  and identical compiler and adapter hashes. I checked both sets of 3,414
  inputs against their revisions. Only the Lean comment and Rosetta refresh
  wording changed there. The separate assessor prompt has no test consumer.
  The reruns cover all 17 Lean source, 16 platform and 12 Rosetta methods.
  Other Lean fixtures use synthetic or unchanged files. The later prose
  and evidence preserve all [626 supplemental files](fixtures.json),
  435 decompressed blob digests and 22 referenced language headings.
  **I credit 1,059 retained passes and 45 fresh passes**, covering the
  complete final inventory once.

The lead selected GPT-6.3 Astra at Max effort. Live model, effort,
attributable token use and cost were unavailable for confirmation. This
read-only inspection used CPUs 0–5 and ran no builds, tests or proofs.
Elapsed from 23:09:38 to 23:15:21 UTC was 343 seconds.
