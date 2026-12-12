# Public protected declarations and actions

This focused Linux checkpoint for #509 and #510 uses base
`906096141fb53a428cbd61ce70b88ed4340cb601` and the proof sources in the
[verified input inventory](protected-public-safety-509-510-20261212/inputs.json).
It adds proof composition without changing the application grammar, compiler,
runtime, admitted domains, source selections or tool contract.

## What the public endpoint establishes

[CurrentSource.packed_safety](../../proof/Silver/ProtectedCurrentSourceSafety.lean)
takes the same physical workers, native contracts, source inputs and tool
contract as the [packed endpoint](../../proof/Silver/ScalarExpressionCurrentSourceEndpoints.lean).
Acceptance supplies the same reading for checked execution, the original
specification result, the post-Main metadata and the safety witness.
`CurrentTools.Reading.protected_safety` applies to every reading independently
of the tool contract.

- [Actual.CheckedSource](../../proof/Silver/ApplicationPackageSourceActual.lean)
  includes the exact `Protected_Spec_At` header and body from the certified
  Output_Profile token stream. `Actual.original_package_command` exposes the
  enclosing command and the in-out callback. `packed_declaration` relates
  both original procedures to the actual specification callback on the
  physical prefix of every valid bundle, including rejecting specifications
  and arbitrary incoming metadata.
- [Installation.Original.nonblocking](../../proof/Silver/ProtectedActionNonblocking.lean)
  derives `actionCode` at the source-selected protected role. The proof follows
  each local initializer after hiding, all ordered output initializers, the
  recursive statement block including unselected arms, and the return.
- The [installation inventory](../../proof/Silver/ProtectedActionAssociation.lean)
  and [source ordinals](../../proof/Silver/ProtectedActionRowAssociation.lean)
  link the declaration owner and each physical completion to its installed
  adapter. [Reading.action_table](../../proof/Silver/ProtectedCurrentActions.lean)
  covers every ordinal, including unused operations. Its check groups flatten
  to the actual action inventory. Ordinary state declarations and both forms
  of ordinary routine completion preserve the earlier slots. A package with
  no protected declaration has zero action slots.
- [ActionTable](../../proof/Silver/ProtectedCurrentSafety.lean) relates each
  signature and read/write summary to the final package metadata. The
  procedure entry and Main's scalar getter use the same installed body.
  `histories` covers all fitting stores of the declared components and all
  finite lists of typed requests. `package_histories` establishes identical
  observations and final store with the ordinary state suffix. The existing
  write-frame, read-only function, result typing and silent trace properties
  apply at each action. `initialized_histories` also starts from the reading's
  ordered component and ordinary initializer evaluations.
- `metadata_source` uses the direct-callee union from Main's declarations and
  scanned body. The final native admission guard supplies complete metadata.
  The [lock graph](../../proof/Silver/ProtectedLockGraph.lean) marks exactly the
  action slots. Each graph path holds at most one application lock. At each
  acquiring edge the caller meets the ceiling, and the callee has no outgoing
  edge. The generic inequality specializes to 48 ≤ 97 on the pinned Linux
  target.

These are static and semantic results about the source-selected reading.
GNATprove report ownership, ALI and Why evidence, evidence scanner behavior,
runtime locking and scheduling are separate concerns. No timing or fairness
claim follows. The [trusted boundary](../trusted-boundary.md) and the
[protected-object design](../protected-objects.md) describe those distinctions.

## Validation and scope

Managed run `20261212T223500-8f129dafc01e` passed all twelve targets in the
[focused receipt](protected-public-safety-509-510-20261212/lean-focused-evidence.json).
The receipt and input inventory record Lean 4.34.1 on Linux x86-64 with CPU 4,
one worker, one thread and 16,384 MiB per process. The
[build and audit log](protected-public-safety-509-510-20261212/lean-focused.log)
records 37.707 seconds for the cached build and 21.882 seconds for the fresh
audit. It audited 245,173 declarations across 2,516 modules
with only `propext`, `Classical.choice` and `Quot.sound`. All 2,965 captured
source and configuration hashes and both tool hashes matched the validator
after completion. The receipt and log matched the managed run copies.

The public bridge, its changed helpers and the existing packed caller are in
the audited closure. The root import in `proof/Silver.lean` is a captured input.
The complete project build and coverage audit, native verification, regressions
and independent review remain part of integration. This focus used matching
cached dependencies without independent kernel replay. Changes to embedded
compiler sources or the protected literal reader require validation on the
integrated inputs.

## Focused proof iterations

Earlier results remain in the managed #510 ledger. The first seven-target
success was `20261212T221937-21bbc0a7f7b1` after resolving the missing namespace
from `20261212T221517-c884ccff8f4e` and the ambiguous body type and existential
binder from `20261212T221718-9fcecb5e1d33`. Run
`20261212T222236-e5d7c3225d21` exposed a completion projection mismatch and
excessive reduction of the complete physical callback record. Making the
projection explicit and proving suffix preservation over arbitrary completion
calls resolved both at the unchanged proof budget in
`20261212T222351-cb55a0b3c0e1`. Run `20261212T222553-b727c680301e` then passed
the row association and metadata result after projecting Main's result
equality to its package metadata.

The remaining failed attempts identified a reversed list-prefix equality
(`20261212T222733-e3a57935e9bb`), a let-bound reader introduced in place of a
metadata argument (`20261212T223131-a79081504bdf`), and ambiguous getter
index and value types (`20261212T223345-608f798859bc`). The final run checks
the corrected orientation, reduction of local let bindings and explicit types
together with the signature, effect and getter proofs.

The proof assignment follows the Astra Max policy. Independent runtime model,
effort, token and cost telemetry was unavailable. The final check's elapsed
runner time is in the receipt. This record covers the bounded implementation
and its focused validation only.
