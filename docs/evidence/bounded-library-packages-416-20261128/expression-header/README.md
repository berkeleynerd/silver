# Expression header source correspondence

The original authoritative-source batch rejected `adapter_fact_05` in
`ComposeContractSourceCandidate`: both that fact and `AdapterTranslationFor`
still omitted the existing `Context_First : Cursor := 1` parameter and its
`Context_First <= Text'Last + 1` precondition. Each prefix lacked 15 tokens.
The literal catalogue fact in the same file was already current.

Both prefixes now match the native header. The corrected exact source equation
is checked in `ComposeExpressionHeaderSourcePart`; the complete candidate keeps
the same corrected statement and references that fact. Every other candidate
statement and the aggregate obligation list are unchanged. The
[static check](static-check.json) verifies this by reversing only the two prefix
corrections, added import and proof substitution against `3fbb034d1a`.

Independent diagnosis found no context propagation gap in
`Expression_At -> Expression_Tail -> Expression_Step -> Value_At`. Native Ada,
source pins, models, evaluators and declared domains are unchanged. The
[independent review](review.md) confirmed the complete candidate still connects
this obligation to `ComposeSourceChecks.actual_adapters`.

Managed run `20261128T070733-0772947128ff` passed both the new source part and
the unchanged certified `OutputSourceBridge`, with a fresh audit of **96,864
declarations**. The source part built in 52 seconds. The managed run recorded
73.449 seconds; the runner's wider elapsed measurement is 76.546 seconds. These
are validation durations, not agent time. Linux x86-64 used automatic four Lake
workers, four threads per process, 8192 MiB per process and CPU affinity
2, 3, 6, 7. The original batch retained the other four CPUs.

[run.json](run.json), [evidence.json](evidence.json), and the compressed log and
events retain the exact scope and settings. [source-recheck.json](source-recheck.json)
confirms all **1,767 captured inputs** and both tools still match. Dependencies
and matching output certificates were reused under normal Lake checks. No
independent kernel replay was requested.

The complete `ComposeContractSourceCandidate` wrapper was **not rebuilt** here;
its proof substitution and aggregate use were independently reviewed. The
original batch's failed outcome, other dense candidate memory failures, complete
source and native assurance, and #416 delivery remain separate and pending.

The selected proof/review category was Astra Max; GPT-6 Astra / Max was selected
for the independent reviewer. Effective lead/runtime settings, agent elapsed
time, token usage and cost were not exposed. CLI memory was not updated; the
live harness goal was absent. This local repair does not authorize publication
or merge.
