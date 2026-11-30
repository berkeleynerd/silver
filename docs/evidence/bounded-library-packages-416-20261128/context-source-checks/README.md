# Corrected context source checks

The ongoing authoritative-source batch exposed three additional source-check
defects after the [callable declaration repair](../declaration-context/README.md):

- `Scalar_Type_At` already had the correct typed tree and model, but a local
  `Scalar_Expressions.Name_Reference` type rendered as one token containing dots.
  The renderer now emits the three Ada tokens.
- The `parser_state` candidate's theorem statement already included the context
  fields. Its string/character normalization witnesses and explicit kernel token
  literal still omitted their declarations. They now match all 93 record tokens.
- The `Context_Of` adapter already preserved the three fields in its model,
  evaluator and renderer. Its candidate literal omitted their 24 leading tokens;
  it now matches the complete 166-token native expression.

Native Ada, both reviewed source pins, admitted domains, evaluators and semantic
contracts are unchanged. The [independent diagnosis and review](review.md)
confirmed these specific differences against the actual source.

## Focused checks and aggregate preservation

The three affected source facts now live in
`ComposeScalarTypeSourcePart`, `ComposeParserStateSourcePart` and
`PredicateContextSourcePart`. Each keeps its original exact theorem statement.
The original complete source candidates import these modules and retain their
private facts as direct references; their complete obligation lists are unchanged.
This makes the already-required facts independently checkable after the original
large candidates failed. It does not remove other obligations or replace complete
source assurance.

| Managed run | Result and scope | Wall time |
| --- | --- | --- |
| `20261128T064856-50a3b8db2b51` | Primitive renderer, normalization and adapter candidate checks passed; fresh audit of 26,548 declarations. | 170.384 s |
| `20261128T065159-898a44a49ce5` | All three exact source parts and the unchanged certified `OutputSourceBridge` passed on the first attempt; fresh audit of 108,485 declarations. | 76.932 s |

Both runs used Linux x86-64, automatic four Lake workers/four threads per
process, 8192 MiB per process and enforced CPU affinity 2, 3, 6, 7. The earlier
source batch retained the other four CPUs. Dependencies and the matching output
source certificates were reused under normal Lake checks; no independent kernel
replay was requested. The three source parts each completed in approximately
53–54 seconds. These different focused scopes are not a controlled performance
comparison with the earlier large candidate runs.

[runs.json](runs.json) and the retained logs, events and runner evidence record
the exact targets and settings. [source-recheck.json](source-recheck.json) verifies
all 1,766 captured inputs and tools against the final source-part run. The earlier
primitive run's only subsequent captured-input changes are the three complete
candidate wrappers; they are outside that primitive import scope. The final run
also imports and audits the three primitive modules on the final inputs.

The complete monolithic candidate files were **not rebuilt in this increment**.
Their exact wrapper substitutions were independently reviewed, and the evidence
explicitly omits object-validation claims for those three files. Their other
obligations, original memory-limit failures, the full application endpoint and
complete native assurance remain pending. All earlier failed evidence remains
failed. This record does not claim #416 delivery or authorize publication/merge.

The selected proof/review category was Astra Max, with GPT-6 Astra / Max explicitly
selected for the independent reviewer. Effective lead/runtime settings, agent
elapsed time, token usage and cost were not exposed. Managed run times above are
validation time only. CLI memory was not updated; the harness goal was absent.
