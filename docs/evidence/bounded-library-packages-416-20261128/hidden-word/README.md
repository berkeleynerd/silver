# Qualified names and Hidden_Word

The authoritative-source batch exposed a semantic correspondence gap in
`Hidden_Word`. Ada excludes qualified scalar, Boolean and subtype entries from
the test for hiding predefined names. The Lean model and typed evaluator/render
omitted all three guards, so a qualified name could incorrectly affect
`hiddenOuter` and fresh callable declaration frames.

The model now tests `qualifierFirst = 0` for precisely those three tables. The
typed evaluator filters those tables, the renderer emits the native guards, and
`List.any_filter` establishes model equivalence. The validity proof recovers
original membership through `List.mem_filter`. All native input domains and
semantic theorem conclusions are retained; no assumption restricts the incoming
state to unqualified bindings. Native Ada and both reviewed source pins are
unchanged.

The [independent Astra Max review](review.md) found no blocker. It checked the
three-file patch and the native/pin token agreement, including all 378 tokens of
the corrected `Hidden_Word` body. The retained [patch](reviewed.patch) and
[manifest](reviewed-manifest.json) identify the exact review inputs; the checked
source files match their reviewed candidate hashes.

| Managed run | Scope and result | Recorded duration |
| --- | --- | --- |
| `20261128T072126-dff59669ac02` | `ProcedureDeclarationModelSource` passed, freshly auditing 68,807 declarations. Its import closure includes the visibility semantics, both declaration libraries, both declaration source bridges and their model witnesses. | 768.430 s |
| `20261128T073439-ba3e0612dafa` | The exact `VisibilityHiddenWord` source fact and certified `OutputSourceBridge` passed, freshly auditing 94,688 declarations. | 78.125 s |

Both checks passed on the first attempt. They used Linux x86-64, automatic four
Lake workers and four threads per process, 8192 MiB per process, and CPU affinity
2, 3, 6, 7 while the original batch retained the other four CPUs. Matching
dependencies and source certificates were reused under normal Lake checks;
changed model dependencies were rebuilt. No independent kernel replay was
requested. [runs.json](runs.json), the logs/events, and runner evidence retain
the precise scopes and settings. [source-recheck.json](source-recheck.json)
verifies all 1,767 captured inputs and both tools for each run against the final
reviewed source snapshot.

These focused checks establish this repair's model/caller and exact source
facts. Complete authoritative aggregates remain pending. In particular, the
original batch also exposed an independent missing qualified-reference branch
in `Actual_Name_Step`; that scanner and its nonaliasing proof repair are a
separate active stream. Native assurance still has unresolved checks. No #416
completion, publication or merge is claimed.

The selected proof/review category was Astra Max, with GPT-6 Astra / Max selected
for the independent reviewer. Effective lead/runtime settings, agent elapsed
time, tokens and cost were not exposed. Recorded durations above are validation
time only. The harness goal was absent; CLI memory was not updated.
