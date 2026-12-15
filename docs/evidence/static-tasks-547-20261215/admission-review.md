# Independent review of static task admission and safety

The review covers #548 and #549 in draft PR #553 at
`6e7b4512df3d2621570aa5b508d4322ddec6cfda`. The local `origin/main` and merge base
were both `c5536ea9c63586da8d8230780a6c1944ecbb69ab`. I read the target Git objects
in `tmp/static-tasks-418` because that worktree's files were at a different revision.

**Disposition.** I found no blocking admission, safety, progress or #543 F3
counterexample in the reviewed scope. I found one correction to the description of
Ada initialization and identified a limit on what the intermediate reader lemmas
establish. The conclusions apply to this draft's bounded grammar.

## Findings

1. **Correct the initialization wording.** `docs/static-tasks.md`
   at line 105 describes initial values as elaborated in source order.
   Ada RM 9.4(13) orders the declarations. RM 3.3.1(20) permits different
   orders for evaluations and assignments within initialization, subject to
   its dependencies. The model uses declaration order for its fold.
   Every permitted default is an independent literal, each component has a distinct
   cell, and workers start after initialization. Other permitted orders produce
   the same cell values. See `docs/protected-objects.md:66–79`,
   `PackageState.lean:93–138` and `StaticTaskSourceSafety.lean:246–273`.
   I notified the lead. This is a documentation issue with no demonstrated
   difference in accepted code or behavior.
2. **Keep the complete suffix in the proof claim.** `StaticTaskReader.lean:106–201`
   permits an intermediate `readBody` result of `some (worker, 0)` when the
   semicolon after the closing task identifier is missing. The next iteration or
   the package footer then rejects, since zero propagates through the lexical
   functions and cannot form a valid name. The Ada code does the same at
   `silver_static_tasks.adb:153–159`. The binding theorem alone establishes
   neither successful final punctuation nor acceptance. The nonempty result from
   `completions` requires the entire `bodies` traversal. I recommended making
   that traversal explicit at the accepted endpoint. The lead reports a separate
   staged theorem, outside this review. No parser change is indicated.

## Reasoning and scope

* **Original units and bindings.** I compared `silver_static_tasks.ads/.adb`,
  `silver_output_profile.adb:11704–11802` and the specification with
  `StaticTaskReader`, `StaticTaskInventory`, `StaticTaskNative` and
  `StaticTaskNativeSource`. The three unit boundaries are independent for
  scanning, including comments at EOF. The protected readers supply the
  declaration and completion cursors before task scanning. The spelling,
  forbidden names, one- or two-slot bounds, duplicate check, matching body
  order, selected receiver, operation kind, arity, delimiters and footer
  checks agree on the reached native domains. Coverage of every operation
  follows from the final target test. The null Main and singleton import are
  checked against the same package. The finite specification reader rejects
  the task keyword after the singleton at `silver_output_profile.adb:10670–10686`.
* **Source correspondence.** The task spec and body have authoritative
  `include_str` bindings and source dependencies. `specification_checked`
  and `implementation_checked` compare their complete token sequences.
  `declared_eq`, `lookup_eval`, `loop_eval` and `run_eq` relate the fixed
  operands and loop interpretation to the reader. Fixed lexical helper bodies,
  guards and early returns still need their reviewed Ada meanings. I checked
  those pairings, including the reader's pure computations past guards and
  the effect of inactive array slots. The control relation is the semantics
  assigned to the one admitted loop form. It has no task-end alternative.
  The inventory supplies the actual targets and count. A generic
  `OriginalPrefix.safety` result by itself would not identify the suffix or
  establish a null Main.
* **Shared state and persistence.** The new `ActionSeeds.direct` case uses
  a fresh package header and the actual protected declaration. The ordinary
  route retains `ActionSeeds.package`. `StaticTaskSourceSafety` uses the
  resulting schema, ordered component readings, all completion rows, original
  signatures, effects and installed protected procedures. The proofs cover
  every fitting incoming frame. `StaticTaskPrefix` permits a worker to run
  before another has completed activation and permits Main to return only
  after all are active. Waiting cannot conceal a failed dispatch. A release
  uses the selected procedure on the current frame. Other choices preserve the
  held frame, and `StaticTaskHistory` chains successive results. For each safe
  state a worker can advance, even after Main returns. Arbitrary blocked
  selections may stutter. This gives no fairness, bounded wait or deadline.
  The Linux priority calculation uses the stated 48 and 97 defaults and
  assumes the documented runtime resources and exclusion. It does not
  demonstrate privileged scheduling on the host.
* **#543 F3.** The concurrent grammar has no ordinary wrapper or getter,
  Main interaction, actual parameters or result copy-back. Every operation
  must be targeted and every selected slot is a zero-formal procedure.
  Protected bodies cannot call out. The history and release results retain
  empty outputs and external events. No sequential getter snapshot is reused
  across worker calls. I inspected the finite and concurrent two-read
  controls in `tests/test_static_task_inventory.py:117–131,232–240`, the
  finite route control at lines 320–324, and malformed-body and target
  controls in `tests/test_static_task_reader.py`. I did not run them.
* **Separate driver check.** I read the local `tmp/static-ali-418/src/silver.adb`
  blob `3e5011883b2dcd0228210f10b620840a543216a8` against the draft.
  The finite branch has precedence. Its failure invokes `Inspect_Tasks`
  on the same packed sources and a positive count routes the inventory
  unchanged into compilation, retaining the protected configuration.
  I found no independent admission blocker in that branch. This file was
  uncommitted in that worktree at review time.

The assignment excluded the ongoing `StaticTaskInspectNative` and
`StaticTaskInspectSource` bridge, downstream evidence and tool pipeline,
and later revisions. This was a read-only source review on guest CPU 5.
I ran no build, proof, test or evidence audit. Complete assurance and delivery
remain separate decisions.

The lead selected GPT-6.3 Astra at Max effort for this review. Runtime
confirmation of model and effort, tokens and cost were unavailable.
The measured review interval on 2026-12-15 was 02:31:08 to 02:35:50 UTC
(282 seconds from the first workspace read to report creation).
