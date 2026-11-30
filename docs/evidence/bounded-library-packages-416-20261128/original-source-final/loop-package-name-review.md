# Loop package-name correspondence review

Independent critical static review against `bfac4699ccfde40c3d357e181cbcd3b3b026e433`,
2026-11-28. Reviewer: existing `review_declaration_context` thread, selected Astra
Max, previously confirmed runtime `gpt-6-astra` / Max. This continuation did not
independently expose new runtime metadata or agent elapsed time, tokens or cost.
The reviewer made no edits and ran no proof jobs.

No blocking findings in the eleven-file repair. The independently extracted
candidate matches all 1,300 tokens of both Ada's `Loop_Body` and the reviewed
source shape. Both evaluators and the abstract scanner retain the exact
active-package collision rejection. The two explicit qualifier zeros match the
existing binding defaults. Native Ada and whole-source pins are unchanged.

`packageName_domain` establishes the comparison's legal native domain without a
noncollision premise. The five consumers of the former `forHeader_name_allowed`
use binder and capacity facts from their existing header guards. The fresh
binding retains inferred bounds and environment validity. No stale references
remain. `DefinitionEquations.loop`, `Equations.loop` and `loop_unique` keep their
full domains; obligation inventories are unchanged.

This clears static review of the following bytes. Managed core, caller and
actual-source validation remain separate requirements.

Eleven-file semantic proof diff SHA256:
`fbd9b85016dd8a06775c6ae91c715be7ea11c6fcd27b4234aa6727a92b2efc77`.

All filenames below are under `proof/Silver/`.

| File | SHA256 |
| --- | --- |
| ApplicationPackageArrayChecking.lean | `da7039c9b3168d5b23a1fae74f090986b4039705d2aa9d893b8a8af1215750a6` |
| ApplicationPackageCountedChecking.lean | `1fb210f44e7b036f73f9e326afa341eb2fad5fe2f4aacb64fb6749034ab04914` |
| ApplicationPackageLoopFlow.lean | `2da051de587bc7701d6d27be01866f3b1ac9b735e97c4dfb8e68b4646150f16d` |
| ApplicationPackageMainLoopReading.lean | `087cd17343e45c29bbc105ac4584b7a518fa3bb7373291e1732846fb7a666c34` |
| ApplicationPackageRecursiveDomain.lean | `cb5988e8fef537aefaa259b6ae0cdccaabe0ec8b2bdffda75434b341977a36c5` |
| ApplicationPackageRecursiveScope.lean | `6d9baf6c81cdfc5301e10ec66a3c079fc98c5e7af5ab6c0a0b66bdd7425f49a2` |
| PredicateBodyScanner.lean | `129736f627e69789e450ee2ef8f74752d1c9dc1767287363ba90831786d7a1b6` |
| PredicateLoopCandidate.lean | `32f6e970eff31b998ca5b675934163796e0c9730da96fa7983e3456f7917a655` |
| PredicateLoopImports.lean | `7f287ba64f22de56ea8994ad34ed870fd67867a9a53ed2510c40762dd907c735` |
| PredicateLoopNative.lean | `9d598ae8b60b60b757e4d157cbf919e6702983f8cc8734b6a597ec281ef95bd3` |
| PredicateLoopProperties.lean | `10060c30215806953acbbbf173f27c24b186b1c07341b1419227589bc54912a6` |

## Complete source-equality extraction

The same independent reviewer subsequently cleared the two-file source-equality
extraction. `PredicateLoopSourcePart.loop_body` preserves the exact former
proposition and proof; `PredicateBodySourceCandidate` consumes it. All 108
candidate fields and the final aggregate assembly are unchanged. The
`candidate_checked` → `SourceChecks.actualSource` chain still uses
`Output.SourceBridge.actual_complete_shape` and reaches `SourceBridge.checked_source`.
No assumptions, domains or source checks were removed. This static finding does
not replace the focused source-leaf or complete aggregate checks.

| Additional file | SHA256 |
| --- | --- |
| PredicateLoopSourcePart.lean | `2e861478652773b20e1dcb67248934e0132b0775416241ec515eadf34704c55a` |
| PredicateBodySourceCandidate.lean | `f13bb9cf4359d8b28c1df51f42ee8e4ede51c0265b9f871d9e8338241c6d506e` |

## Import repair after the first focused check

The first managed source-leaf attempt failed before reduction because the new
module lacked the import defining `ordinaryFunction`. The failed input hash
above remains historical. The leaf now imports `PredicateSourceRequirements`
in place of `PredicateLoopCandidate`. The independent reviewer confirmed this
is the only change, supplies the existing extractor and candidate, introduces
no dependency cycle, and preserves the proposition and proof. The body candidate
and all eleven semantic files are unchanged. Final source-leaf SHA256:
`98ee35c8ba8a26f58211edc21e0df4b016b2b169422ec0010c06b09cab894906`.
