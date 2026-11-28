# Declaration context repair: independent critical review

Reviewed on Linux, 2026-11-28, against base
`a74d5e6d0d9da840163d9d48528b83350a87e22a` on
`fix/declaration-context-416`. The exact final thirteen proof files, unchanged
Ada body and unchanged source-shape pins are listed in
[reviewed-inputs.sha256](reviewed-inputs.sha256). The manifest SHA-256 is
`38b6aae354b41e920ca70bbad8288035b71c210a517e3698ce0e49d1b580e65c`;
the binary Git diff SHA-256 is
`9aa91f4af503f3d37142d131614bccc0015064b9b04bebfcb5224f98d770fb1a`.

The independent reviewer selected GPT-6 Astra / Max. Effective runtime settings,
elapsed agent time, token usage and cost were not exposed to that subthread.
The reviewer made no edits and started no proof jobs. This is a static review;
the lead retains validation evidence separately.

The reviewer found two stale generalized initial records in
`FunctionDeclarationValidity.lean` and `ProcedureDeclarationValidity.lean`.
Both omitted the incoming `contextFirst`, `packageFirst` and `packageAfter`.
The first focused check independently failed at those records. The final
reviewed diff repairs both; no additional stale declaration initial frames were
found.

No remaining static-review blocker was found. Both declaration readers preserve
the three fields consistently in admission models, typed selectors and updates,
source rendering, outer equations and header readings. The nested update order
matches the Ada delta aggregate. The validity arguments use the caller's
existing `ValidState.unit`; caller premises and declared domains are unchanged.
Native Ada and both source-shape pins are unchanged, and `git diff --check`
passes. This review does not establish complete #416 assurance.
