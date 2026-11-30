# Original authoritative-source batch: retained failure

Managed run `20261128T053127-9c8c703174a1` finished with **failure**, exit 1, at
2026-11-28 07:42:29 UTC after 7,859.577 seconds. It selected
`ApplicationPackageOriginalSourceAssurance` and `PredicateCorrespondence` on
Linux x86-64, with four automatic Lake workers/four threads per process,
8192 MiB per process, and enforced CPU affinity 0, 1, 4, 5.

[terminal-recheck.json](terminal-recheck.json) verifies all **1,765 captured
source inputs and both tools** unchanged after termination and before any
original-workspace mutation. The retained compressed log is byte-identical to
the runner's terminal report. The event stream preserves the complete input
capture, settings, phase outcome, diagnostics and failure identities.

There are 31 failed modules, of which 23 hit the kernel memory limit. The
[failure inventory](failures.json) retains every exact diagnostic block and
location; memory and semantic failures are separate categories, with a mixed
normalization/memory failure in `ComposeDeclarationSourceCandidate`.

The non-memory defects have these dispositions:

| Defect | Disposition |
| --- | --- |
| Callable initial frames reset inherited context | Reviewed repair `f18f6015b4`; focused model/caller and exact source checks passed. |
| Dotted scalar type rendering, parser-state normalization/literal, Context_Of literal | Reviewed repair `3fbb034d1a`; primitive and exact source-part checks passed. Complete wrappers remain pending. |
| Two stale Expression_At header prefixes | Reviewed repair `07761f2f72`; exact source-part check passed. Complete wrapper remains pending. |
| Missing Hidden_Word qualifier guards | Reviewed repair `74f73768f5`; full-domain model/caller and exact source checks passed. |
| Missing Actual_Name_Step qualified-reference branch and affected trace reasoning | Independent diagnosis complete; separate bounded scanner/caller repair is active. Full native domains must be retained. |

The four commits and their evidence are on `fix/declaration-context-416`; the
original batch ran on its unchanged earlier snapshot. Its failure is not
retroactively converted to success by those repairs. The final source endpoint
was not validated, and **no fresh aggregate axiom audit completed**. The run's
`previous-evidence` directory holds an earlier successful tool-assurance record,
which is not evidence of success for this attempt.

A [single 16 GiB Boolean-array trial](../dense-source-trial/README.md) succeeded
on its explicitly retained intermediate snapshot. Later semantic edits invalidate
claims of exact reuse for its broad dependencies and the older support cache's
three package candidates. Preserve successful objects as candidate caches, but
recheck final sources, dependencies and tools before reuse. Further dense retries
wait for semantic repairs to stabilize; first check one isolated failed header
at 16 GiB, then reassess before larger retries. Complete source/native assurance
and #416 delivery remain pending.

The selected source-correspondence/diagnosis category was Astra Max. Independent
reviewer and scanner implementation threads selected GPT-6 Astra / Max; effective
lead/runtime settings, aggregate agent time, tokens and cost were not exposed.
The duration above is managed validation time. CLI memory was not updated and
the live harness goal was absent. No publication, merge or issue closure occurred.
