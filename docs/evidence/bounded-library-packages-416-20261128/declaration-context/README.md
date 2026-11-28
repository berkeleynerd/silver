# Callable declaration context correspondence repair

Both native declaration readers preserve `Context_First`, `Package_First` and
`Package_After` when constructing their closed frames. The Lean function and
procedure declaration models instead reset those fields. A default-context
validity witness proves validity of that different frame; it does not repair
source correspondence.

The repair carries the incoming fields through both admission models, header
readings, typed selector/update interpretations, rendered declaration trees and
outer equations. The initial-frame validity arguments use the incoming
`ValidState.unit`. Both declaration validity proofs also generalize the corrected
record. Caller premises and declared domains are unchanged. Native Ada,
`ReviewedOutputShape.lean` and `ReviewedSourceShape.lean` are unchanged.

This work continues the owner's supplied declaration-mismatch diagnosis within
#416. It was isolated in `tmp/declaration-context-416` on
`fix/declaration-context-416`, based on `a74d5e6d0d`, while the earlier source batch
`20261128T053127-9c8c703174a1` continued with its captured inputs untouched.

## Validation

All checks below used the managed runner on Linux x86-64, with automatic four
Lake workers and four threads per Lean process, an 8192 MiB per-process threshold,
and enforced affinity to CPUs 2, 3, 6 and 7. The existing source batch used the
other four CPUs. Results are focused validation, with fresh imported-declaration
audits and cached dependencies; no independent kernel replay was requested.

| Run | Result | Scope | Wall time |
| --- | --- | --- | --- |
| `20261128T062707-270cbde71ec8` | Failed | Initial domain/header batch exposed two stale generalized records in the function/procedure validity proofs. Native outer equations and initial-domain modules built. | 369.804 s |
| `20261128T063341-ec9615bd15ef` | Passed; 34,448 declarations audited | Both complete initial-domain contracts, outer model equations, declaration validity and header-meaning dependencies after repairing those records. | 158.007 s |
| `20261128T063716-814ba6d42afb` | Passed; 150,063 declarations audited | Both declaration meaning and caller library modules, the exact function and procedure declaration source-body parts, and `OutputSourceBridge`. | 403.448 s |

[runs.json](runs.json) lists exact targets. Retained event streams, logs and
successful runner evidence accompany this record. [source-recheck.json](source-recheck.json)
records fresh verification of all 1,763 captured inputs and tool identities for
both successful runs, plus the thirteen source/workspace/object hashes.

The source check includes `FunctionSourceParts.DeclarationOrdinaryFunctionDeclarationAt`
and `ProcedureDeclarationHighSourceParts.Outer`, with the unchanged certified
`OutputSourceBridge` relating the reviewed token shape to actual source. It does
not substitute for the remaining complete application source-assurance check.

Cache reuse was guarded by source, tool and artifact equality, with original
Lake traces preserved and ordinary `--rehash` validation. The initial model cache
retained 494 unchanged module families. The source step reused 48 unchanged
modules and 768 artifacts in the output-source binding's import closure; all
native source bytes also matched. The compressed cache-transfer manifests retain
the exact comparisons. No tool installation, workspace or artifact in another
worktree was modified.

## Review and remaining work

The [independent critical static review](review.md) found the two stale validity
records, then confirmed their correction and no remaining blocker in the final
thirteen-file diff. Its [input manifest](reviewed-inputs.sha256) includes the
unchanged Ada body and source pins. The successful focused checks above followed
that final source review.

The repository-selected implementation/review category was Astra Max; the
reviewer explicitly selected GPT-6 Astra / Max. Effective lead/runtime settings,
agent elapsed time, token usage and cost were not exposed. The wall times above
measure managed validation only. No performance improvement is claimed.

This closes the declaration-context mismatch at the recorded scope. The earlier
complete source batch has separate stale rendering/normalization witnesses and
memory-limit failures; complete native assurance also remains outstanding. This
record does not claim #416 delivery, close its issue, authorize a merge, or
supersede those retained failures. CLI memory was not updated; the live harness
goal was absent.
