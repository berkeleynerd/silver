# Current Main source correspondence repair (#510)

The exact Current `Package_Main_At` source, full result model, affected reading
consumers and original package-unit source record now pass focused Lean checks.
Implementation commits are `e0db297907` (Main) and `d7914a8bdb` (unit source).
The previously checked complete callee-bound record remains `0433a259f3` and
was rechecked in the final affected-reading batch.

## Change and scope

The actual source declares a `Name_Span`, obtains its first position with
`Skip_At`, reads its end with `Take_Token`, and returns the conditional Main
name, protected acquisition flag and union of Main direct callees. The earlier
candidate omitted those operations and returned the incoming metadata.

`ApplicationPackageMain.mainDeclaration` now retains the exact span.
`mainStart` consumes its end. Current `acceptedResult`, `finish`, and
`Completed` carry the same explicit span and preserve complete result equality.
The typed native declaration, assignments, renderer and evaluator were changed
together. Rejection checks, optional argument binding, full body invocation,
exact EOF and usage fields remain in the same tree. Universal evaluation still
covers arbitrary call dictionaries, bundle/metadata inputs and initial locals.
No new agreement premise, projected result or fallback scanner was introduced.

`ApplicationScan.directCallees` is the existing flattened representation of
Ada `Result.Scan.Reads.Direct_Callees`. The footer uses that complete set in
`PackageBindings.unionCallees`, together with the declaration frame's set.

`Reading.OriginalUnitIOLoaded` retains the exact Current package-unit source
selection, complete native evaluation, this reading's package result and the
I/O flag from that unit's own context clauses. The native unit scratch store
is `ctx.unitAmbient`. `original_main_call` now exposes the repaired complete
Main source meaning to the public integration.

The parent owns physical-read assembly, final public endpoint/source joining,
full assurance, publication and issue closure. This work makes none of those
completion claims. No native Ada bytes changed in this bounded repair.

## Verification

All checks ran on native Linux (`linux-x86_64`) with one managed worker, one
Lean thread and an 8192 MiB process limit. OS affinity covered descendants:
CPU2 for model/helpers/readings, CPU4 for actual source. Every fresh audit used
only `propext`, `Classical.choice`, and `Quot.sound`.

| Complete focused scope | Managed run | Declarations / modules |
| --- | --- | --- |
| Main model, result and typed candidate | `20261212T010159-c3a71c503705` | 34594 / 296 |
| Exact certified Main source | `20261212T010355-1d9ee1f1f7e1` | 119322 / 308 |
| Shared header, packed invocation and Main completion helpers | `20261212T010707-b57383660f1b` | 102303 / 1283 |
| Current/original readings, Current unit source and callee bounds | `20261212T010835-cf5455de65fb` | 216500 / 2016 |

The source, header and final reading runs respectively match all 452, 1424 and
2146 captured inputs relevant to their audited modules, native sources and
tooling. No relevant input is missing or changed. Two explanatory comments
were added after the first model run; subsequent source/helper/readings checks
cover those final bytes. See the [source receipt](protected-current-main-source-510-20261212/source-receipt.json),
[header receipt](protected-current-main-source-510-20261212/header-receipt.json),
and [reading receipt with captured input hashes](protected-current-main-source-510-20261212/readings-receipt.json).
Full logs remain in the corresponding immutable managed run directories.
These are focused checks, not complete repository/source assurance.

The unchanged native `src/silver_output_profile.adb` SHA-256 is
`72927fee283d829a7305e075618e139ac45e6e39848954aaed70a8aa375f2969`.
No independent macOS or native prover run is claimed.

## Retained diagnostics and handoff

- `20261212T001025-f8d70ae43d4a` built the base Main model/tree/equations,
  then found the draft's incorrect `.scan.reads` field projection. It was
  repaired to the existing `ApplicationScan.directCallees` representation.
- The first shared-header attempt reached the existing 200000-heartbeat
  ceiling in `Libraries.start`. Keeping lexical computation locally opaque
  while applying its universal equations reduced the helper to a successful
  1.5-second build. No heartbeat, memory or semantic/domain limit changed.
- The next attempt exposed a missing explicit import/namespace for
  `Predicate.fixedAfter_skipped`; the complete helper batch then passed.
- The transferred CPU4 validator's 17 prior changed/untracked files, Git patch,
  logs and 2954-input SHA-256 inventory were preserved before synchronization
  in `tmp/protected-main-before-repair-20261212/`. Its overlapping Main consumer
  files differed from the editor only by this repair's explicit span parameter.

CPU2 is quiescent at handoff. CPU4 was returned to the parent after source
success. The parent-owned PhysicalReads draft was excluded from both commits.
Selected role: Astra Max; live model/effort telemetry was not verified.
This is implementation evidence, not independent review. The live harness goal
was `null`; CLI memory was unavailable and was not updated. No Oracle amendment,
publication, issue closure or new owner authorization was inferred.
