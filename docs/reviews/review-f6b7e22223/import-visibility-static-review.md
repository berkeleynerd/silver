# Static review of import-witness visibility

I found no actionable discrepancy in `2148308535f3c15d977a5f533961c045f6a4e4a8..4832249801dbc960ce4a5c427246fcbca91541d6`. Removing the eight-byte prefix `private ` from the 15 affected data declarations in the parent blobs reproduced both new blobs byte for byte.

- `ApplicationPackageModelImports.lean` exposes eight definitions, `seedBasic`, `projectedValidContext`, `seed`, `installedReaders`, `modelCompletion`, `modelMain`, `mainOther` and `admissionOther`. They supply the shared reader family and the concrete records assembled by `modelImports`. The nonemptiness theorem still gives this explicit witness.
- `ApplicationPackageModelImportsLibraries.lean` exposes seven definitions, `shared`, `names`, `inherited`, `effects`, `actual`, `returnCalls` and `validity`. The exported object, routine, declaration, leaf and recursive libraries consume those values. The proof-only `helpers` and `lexical` remain private. Every definition body, import, proof term, theorem statement, bound and option compares identically.

The earlier wrapper build diagnosed private data references from exposed definitions. That diagnostic concerned the wrapper callees. Neither import module appears in focused run `20261130T011059-38ac26b6aba2`. Elaboration of these two modules and the authoritative-source integration remain pending.

The selected review setting was GPT-6.2 Astra / Max. Runtime model and effort, token counts and cost were unavailable. Read-only comparison took approximately one minute starting at 01:18:35 UTC on 2026-11-30.

## Integration note

The reviewed validator commit `4832249801` is integrated in this PR as `17fe3c90a9`. The reviewed source bytes are identical. This remains a static review; the source-dependent module checks are pending.
